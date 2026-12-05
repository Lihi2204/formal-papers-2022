module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shu Liu, Liming Ma, Ting-Yi Wu, Chaoping
   Xing, "A New Construction of Nonlinear Codes via Algebraic Function Fields",
   arXiv:2208.14569, https://arxiv.org/abs/2208.14569, DOI:
   https://doi.org/10.1109/tit.2023.3280345. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2208_14569.CodePreliminaries
public import Papers.arxiv_2208_14569.Shells

/-!
# Nonlinear Code Construction via Riemann--Roch Shells (`arXiv:2208.14569`)

Formalization of the second half of Section 3 (`A new construction of nonlinear codes`, compiled
lines 469--521) of Shu Liu, Liming Ma, Ting-Yi Wu, and Chaoping Xing, *A new construction of
nonlinear codes via algebraic function fields* (`arXiv:2208.14569v1`).

This module constructs the $(q + 1)$-ary nonlinear codes over $\mathbb{F}_q \cup \{\infty\}$
(`Option k`) inside `namespace Papers.arxiv_2208_14569` under standard Lean axioms:

1. **Auxiliary divisor, shell union, evaluation map, and nonlinear code**:
   `exists_constructionDivisor` ($D = m(R_1 - R_2)$ avoiding rational places for $r \ge 4g + 3$),
   `constructionShellUnion`, `constructionEvalMap`, and `constructionCode`.
2. **Main construction theorem (`\label{thm:3.3}`) and boundary counterexample**:
   `constructionCode_card_and_hammingMinDist` and `exists_code_construction` under the sharp guard
   $0 \le m + s$ and $0 < n - m - 2s$, paired with `thm3_3_counterexample_ratFunc_zmod_two` showing
   that at $g = 0, n = 3, m = -1, s = 0$ on `RatFunc (ZMod 2)`, $d(C) = 3 < 4 = n - m - 2s$.
3. **Exact-distance nonlinear reduction (`\label{cor:3.4}`)**:
   `exists_code_construction_exact_dist` yielding exact minimum Hamming distance $d$ and the
   maximum cardinality bound across $m' \in [2g - 1, n - d]$.

## Source correspondence

* `\bf Construction:` (lines 469--481): `exists_constructionDivisor`, `constructionShellUnion`,
  `constructionEvalMap`, `constructionCode`, `allNone_mem_constructionCode`.
* `\label{thm:3.3}` (lines 483--508): `constructionCode_card_and_hammingMinDist`,
  `exists_code_construction`, `thm3_3_counterexample_ratFunc_zmod_two`.
* `\label{cor:3.4}` (lines 511--520): `exists_code_construction_exact_dist`.
-/

public section

namespace Papers.arxiv_2208_14569

open scoped BigOperators WithZero
open TauCeti Coding FunctionField
open TauCeti.AlgebraicGeometry

/-! ### 1. Auxiliary divisor and union of Riemann--Roch shells -/

section ConstructionDefs

variable {k F : Type*} [Field k] [Field F] [Algebra k F]

/-- Existence of the auxiliary divisor $D = m (R_1 - R_2)$ of degree $m$ avoiding every rational
place: for any $r \ge 4g + 3$ over a finite exact constant field $k$, there exist places
$R_1, R_2$ of degrees $r + 1$ and $r$ such that $D = m(R_1 - R_2)$ has degree $m$ and vanishes at
every place of degree $1$. -/
theorem exists_constructionDivisor [Finite k] (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) {r : ℕ} (hr : 4 * genus k F + 3 ≤ r) (m : ℤ) :
    ∃ R₁ R₂ : Place k F,
      R₁.degree = r + 1 ∧ R₂.degree = r ∧
      let D : Divisor k F := m • (WeilDivisor.ofPoint R₁ - WeilDivisor.ofPoint R₂)
      Divisor.degree D = m ∧ ∀ P : Place k F, P.degree = 1 → D.coeff P = 0 := by
  obtain ⟨R₁, hR₁⟩ := exists_place_degree_eq_of_four_mul_genus_add_three_le hF hex
    (by omega : 4 * genus k F + 3 ≤ r + 1)
  obtain ⟨R₂, hR₂⟩ := exists_place_degree_eq_of_four_mul_genus_add_three_le hF hex hr
  refine ⟨R₁, R₂, hR₁, hR₂, ?_, ?_⟩
  · simp [hR₁, hR₂]
  · intro P hP
    have hPR₁ : P ≠ R₁ := fun h ↦ by rw [h, hR₁] at hP; omega
    have hPR₂ : P ≠ R₂ := fun h ↦ by rw [h, hR₂] at hP; omega
    simp [WeilDivisor.coeff_ofPoint_of_ne hPR₁, WeilDivisor.coeff_ofPoint_of_ne hPR₂]

/-- The union of Riemann--Roch shells $\mathcal{L}_s(D) = \bigcup_{G \ge 0, \deg G \le s}
\mathcal{L}_D(G)$. -/
noncomputable def constructionShellUnion (D : Divisor k F) (s : ℕ) : Set F :=
  ⋃ (G : Divisor k F) (_ : 0 ≤ G ∧ Divisor.degree G ≤ (s : ℤ)), riemannRochShell D G

/-- Definitional expansion of `constructionShellUnion`. -/
theorem constructionShellUnion_def (D : Divisor k F) (s : ℕ) :
    constructionShellUnion D s =
      ⋃ (G : Divisor k F) (_ : 0 ≤ G ∧ Divisor.degree G ≤ (s : ℤ)), riemannRochShell D G := by
  rfl

/-- Membership characterization for `constructionShellUnion`. -/
@[simp, grind =]
theorem mem_constructionShellUnion_iff {D : Divisor k F} {s : ℕ} {f : F} :
    f ∈ constructionShellUnion D s ↔
      ∃ G : Divisor k F, 0 ≤ G ∧ Divisor.degree G ≤ (s : ℤ) ∧ f ∈ riemannRochShell D G := by
  simp only [constructionShellUnion_def, Set.mem_iUnion, exists_prop, and_assoc]

/-- Over a finite constant field `k`, `constructionShellUnion D s` is finite. -/
theorem finite_constructionShellUnion [Finite k] (hF : IsFunctionField k F) (D : Divisor k F)
    (s : ℕ) : (constructionShellUnion D s).Finite := by
  have hsub : constructionShellUnion D s ⊆
      ⋃ i ∈ Finset.range (s + 1),
        ⋃ G ∈ Divisor.effectiveDivisorsOfDegree k F i, riemannRochShell D G := by
    intro f hf
    obtain ⟨G, hG0, hGdeg, hfG⟩ := mem_constructionShellUnion_iff.mp hf
    have hG_nonneg : 0 ≤ Divisor.degree G := Divisor.degree_nonneg hG0
    refine Set.mem_biUnion (Finset.mem_range.mpr (by omega : (Divisor.degree G).toNat < s + 1)) ?_
    refine Set.mem_biUnion (Divisor.mem_effectiveDivisorsOfDegree_iff.mpr ⟨hG0, by omega⟩) hfG
  refine Set.Finite.subset ?_ hsub
  refine (Finset.finite_toSet _).biUnion fun i _ ↦ ?_
  exact (Divisor.finite_effectiveDivisorsOfDegree hF i).biUnion fun G _ ↦
    finite_riemannRochShell hF D G

/-- `.toNat`-free natural-number cardinality lower bound for `constructionShellUnion D s`: when
`2g - 1 ≤ deg D` and `(m₀ : ℤ) = deg D - g + 1`,
`∑ i ∈ Finset.range (s + 1), (|k| - 1)^i * |k|^m₀ * A_i ≤ (constructionShellUnion D s).ncard`. -/
theorem ncard_constructionShellUnion_ge [Finite k] (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) {D : Divisor k F}
    (hm : 2 * (genus k F : ℤ) - 1 ≤ Divisor.degree D) (s : ℕ)
    {m₀ : ℕ} (hm₀ : (m₀ : ℤ) = Divisor.degree D - (genus k F : ℤ) + 1) :
    ∑ i ∈ Finset.range (s + 1),
        (Nat.card k - 1) ^ i * Nat.card k ^ m₀ * Divisor.effectiveDivisorCount k F i ≤
      (constructionShellUnion D s).ncard := by
  classical
  let F_deg : ℕ → Finset (Divisor k F) := fun i ↦
    (Divisor.finite_effectiveDivisorsOfDegree hF i).toFinset
  let T : Divisor k F → Finset F := fun G ↦ (finite_riemannRochShell hF D G).toFinset
  have hF_disj : Set.PairwiseDisjoint (Finset.range (s + 1) : Set ℕ) F_deg := by
    intro i _ j _ hij
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro G hGi hGj
    have hi : Divisor.degree G = (i : ℤ) :=
      (Divisor.mem_effectiveDivisorsOfDegree_iff.mp
        ((Divisor.finite_effectiveDivisorsOfDegree hF i).mem_toFinset.mp hGi)).2
    have hj : Divisor.degree G = (j : ℤ) :=
      (Divisor.mem_effectiveDivisorsOfDegree_iff.mp
        ((Divisor.finite_effectiveDivisorsOfDegree hF j).mem_toFinset.mp hGj)).2
    exact hij (by omega)
  let F_all : Finset (Divisor k F) := (Finset.range (s + 1)).biUnion F_deg
  have hT_disj : Set.PairwiseDisjoint (F_all : Set (Divisor k F)) T := by
    intro G₁ hG₁ G₂ hG₂ hne
    rw [Finset.mem_coe, Finset.mem_biUnion] at hG₁ hG₂
    obtain ⟨i₁, _, hG₁_mem⟩ := hG₁
    obtain ⟨i₂, _, hG₂_mem⟩ := hG₂
    have h1 : 0 ≤ G₁ := (Divisor.mem_effectiveDivisorsOfDegree_iff.mp
      ((Divisor.finite_effectiveDivisorsOfDegree hF i₁).mem_toFinset.mp hG₁_mem)).1
    have h2 : 0 ≤ G₂ := (Divisor.mem_effectiveDivisorsOfDegree_iff.mp
      ((Divisor.finite_effectiveDivisorsOfDegree hF i₂).mem_toFinset.mp hG₂_mem)).1
    have hdisj := disjoint_riemannRochShell_of_ne D h1 h2 hne
    rw [← (finite_riemannRochShell hF D G₁).coe_toFinset,
      ← (finite_riemannRochShell hF D G₂).coe_toFinset] at hdisj
    exact Finset.disjoint_coe.mp hdisj
  have hbiUnion_sub : F_all.biUnion T ⊆ (finite_constructionShellUnion hF D s).toFinset := by
    intro f hf
    rw [Finset.mem_biUnion] at hf
    obtain ⟨G, hGF, hfT⟩ := hf
    rw [Finset.mem_biUnion] at hGF
    obtain ⟨i, hi, hGi⟩ := hGF
    have hG_eff := (Divisor.finite_effectiveDivisorsOfDegree hF i).mem_toFinset.mp hGi
    have hfG := (finite_riemannRochShell hF D G).mem_toFinset.mp hfT
    have his : i ≤ s := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    refine (finite_constructionShellUnion hF D s).mem_toFinset.mpr ?_
    exact mem_constructionShellUnion_iff.mpr ⟨G, hG_eff.1, by rw [hG_eff.2]; omega, hfG⟩
  have hstep1 : ∑ i ∈ Finset.range (s + 1), ∑ G ∈ F_deg i, (T G).card ≤
      (constructionShellUnion D s).ncard := by
    rw [← Finset.sum_biUnion hF_disj, ← Finset.card_biUnion hT_disj,
      Set.ncard_eq_toFinset_card _ (finite_constructionShellUnion hF D s)]
    exact Finset.card_le_card hbiUnion_sub
  have hstep2 : ∑ i ∈ Finset.range (s + 1),
        (Nat.card k - 1) ^ i * Nat.card k ^ m₀ * Divisor.effectiveDivisorCount k F i ≤
      ∑ i ∈ Finset.range (s + 1), ∑ G ∈ F_deg i, (T G).card := by
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hterm : ∀ G ∈ F_deg i, (Nat.card k - 1) ^ i * Nat.card k ^ m₀ ≤ (T G).card := by
      intro G hG
      have hG_eff := (Divisor.finite_effectiveDivisorsOfDegree hF i).mem_toFinset.mp hG
      rw [← Set.ncard_eq_toFinset_card _ (finite_riemannRochShell hF D G), mul_comm]
      exact ncard_riemannRochShell_ge hF hex hm hG_eff.1 hm₀ hG_eff.2.symm
    have hsum_const := Finset.sum_le_sum hterm
    rw [Finset.sum_const, smul_eq_mul, mul_comm (F_deg i).card] at hsum_const
    have hcard_Ai : (F_deg i).card = Divisor.effectiveDivisorCount k F i := by
      rw [Divisor.effectiveDivisorCount_def, Nat.card_coe_set_eq,
        Set.ncard_eq_toFinset_card _ (Divisor.finite_effectiveDivisorsOfDegree hF i)]
    rwa [hcard_Ai] at hsum_const
  exact hstep2.trans hstep1

/-- Real cardinality lower bound for `constructionShellUnion D s`: when `2g - 1 ≤ deg D`,
`∑ i ∈ Finset.range (s + 1), (|k| - 1)^i * |k|^(deg D - g + 1) * A_i ≤
(constructionShellUnion D s).ncard`. -/
theorem le_real_ncard_constructionShellUnion [Finite k] (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) {D : Divisor k F}
    (hm : 2 * (genus k F : ℤ) - 1 ≤ Divisor.degree D) (s : ℕ) :
    ∑ i ∈ Finset.range (s + 1),
        ((Nat.card k : ℝ) - 1) ^ i * (Nat.card k : ℝ) ^ (Divisor.degree D - (genus k F : ℤ) + 1) *
          (Divisor.effectiveDivisorCount k F i : ℝ) ≤
      ((constructionShellUnion D s).ncard : ℝ) := by
  have hm_nonneg : 0 ≤ Divisor.degree D - (genus k F : ℤ) + 1 := by omega
  let m₀ : ℕ := (Divisor.degree D - (genus k F : ℤ) + 1).toNat
  have hm₀ : (m₀ : ℤ) = Divisor.degree D - (genus k F : ℤ) + 1 := Int.toNat_of_nonneg hm_nonneg
  have hnat := ncard_constructionShellUnion_ge hF hex hm s hm₀
  have hq1 : 1 ≤ Nat.card k := Nat.one_le_iff_ne_zero.mpr Finite.card_pos.ne'
  have hcast :
      ((∑ i ∈ Finset.range (s + 1),
          (Nat.card k - 1) ^ i * Nat.card k ^ m₀ * Divisor.effectiveDivisorCount k F i : ℕ) : ℝ) ≤
        ((constructionShellUnion D s).ncard : ℝ) := by
    exact_mod_cast hnat
  push_cast [Nat.cast_sub hq1] at hcast
  simpa only [← hm₀, zpow_natCast] using hcast

end ConstructionDefs

/-! ### 2. Evaluation map, nonlinear code, and Hamming distance bounds -/

section EvalAndCode

variable {k F ι : Type*} [Field k] [Field F] [Algebra k F]

/-- Evaluation map $\phi : F \to (\iota \to \mathrm{Option}\; k)$ sending $f$ to
$(f(P_i))_{i \in \iota}$ in $\mathbb{F}_q \cup \{\infty\}$. -/
noncomputable def constructionEvalMap (P : ι → Place k F) (hP : ∀ i, (P i).degree = 1)
    (f : F) : ι → Option k :=
  fun i ↦ evalOption (hP i) f

/-- Definitional expansion of `constructionEvalMap`. -/
theorem constructionEvalMap_def (P : ι → Place k F) (hP : ∀ i, (P i).degree = 1) (f : F) :
    constructionEvalMap P hP f = fun i ↦ evalOption (hP i) f := by
  rfl

/-- Coordinatewise evaluation formula for `constructionEvalMap`. -/
@[simp, grind =]
theorem constructionEvalMap_apply (P : ι → Place k F) (hP : ∀ i, (P i).degree = 1) (f : F)
    (i : ι) :
    constructionEvalMap P hP f i = evalOption (hP i) f := by
  rfl

/-- The nonlinear code $C = \phi(\mathcal{L}_s(D)) \cup \{(\infty, \dots, \infty)\}$ over
`Option k`, packaged as a `Finset (ι → Option k)`. -/
noncomputable def constructionCode [Finite k] [Finite ι]
    (P : ι → Place k F) (hP : ∀ i, (P i).degree = 1) (D : Divisor k F) (s : ℕ) :
    Finset (ι → Option k) :=
  (Set.toFinite (insert (fun _ : ι ↦ (none : Option k))
    (constructionEvalMap P hP '' constructionShellUnion D s))).toFinset

/-- Definitional expansion of `constructionCode`. -/
theorem constructionCode_def [Finite k] [Finite ι]
    (P : ι → Place k F) (hP : ∀ i, (P i).degree = 1) (D : Divisor k F) (s : ℕ) :
    constructionCode P hP D s =
      (Set.toFinite (insert (fun _ : ι ↦ (none : Option k))
        (constructionEvalMap P hP '' constructionShellUnion D s))).toFinset := by
  rfl

/-- Coercion of `constructionCode P hP D s` to a `Set`. -/
theorem coe_constructionCode [Finite k] [Finite ι]
    (P : ι → Place k F) (hP : ∀ i, (P i).degree = 1) (D : Divisor k F) (s : ℕ) :
    (constructionCode P hP D s : Set (ι → Option k)) =
      insert (fun _ : ι ↦ (none : Option k))
        (constructionEvalMap P hP '' constructionShellUnion D s) :=
  Set.Finite.coe_toFinset _

/-- Membership characterization for `constructionCode`. -/
@[simp, grind =]
theorem mem_constructionCode_iff [Finite k] [Finite ι]
    (P : ι → Place k F) (hP : ∀ i, (P i).degree = 1) (D : Divisor k F) (s : ℕ)
    (w : ι → Option k) :
    w ∈ constructionCode P hP D s ↔
      w = (fun _ : ι ↦ none) ∨
        ∃ f ∈ constructionShellUnion D s, constructionEvalMap P hP f = w := by
  rw [constructionCode_def, Set.Finite.mem_toFinset, Set.mem_insert_iff, Set.mem_image]

/-- The all-infinity codeword `(fun _ ↦ none)` always belongs to `constructionCode P hP D s`. -/
theorem allNone_mem_constructionCode [Finite k] [Finite ι]
    (P : ι → Place k F) (hP : ∀ i, (P i).degree = 1) (D : Divisor k F) (s : ℕ) :
    (fun _ : ι ↦ (none : Option k)) ∈ constructionCode P hP D s :=
  (mem_constructionCode_iff P hP D s _).mpr (Or.inl rfl)

private lemma card_filter_evalOption_eq_none_le [Fintype ι]
    {P : ι → Place k F} (hPinj : Function.Injective P) (hP : ∀ i, (P i).degree = 1)
    {D : Divisor k F} (hDP : ∀ i, D.coeff (P i) = 0) {s : ℕ}
    {f : F} (hf : f ∈ constructionShellUnion D s) :
    (Finset.univ.filter fun i : ι ↦ evalOption (hP i) f = none).card ≤ s := by
  classical
  obtain ⟨G, hG0, hGdeg, hfG⟩ := mem_constructionShellUnion_iff.mp hf
  let I : Finset ι := Finset.univ.filter fun i : ι ↦ evalOption (hP i) f = none
  have hI_coeff : ∀ i ∈ I, 1 ≤ G.coeff (P i) := by
    intro i hi
    have hnone : evalOption (hP i) f = none := (Finset.mem_filter.mp hi).2
    have hnmem : f ∉ (P i).integers := (evalOption_eq_none_iff (hP i)).mp hnone
    have hv1 : 1 < (P i).valuation f := lt_of_not_ge fun hle ↦
      hnmem ((P i).mem_integers_iff.mpr hle)
    have hbd : (P i).valuation f ≤ WithZero.exp ((D + G).coeff (P i)) :=
      mem_riemannRochSpace_iff.mp (mem_riemannRochShell_iff.mp hfG).1 (P i)
    have hlt : WithZero.exp (0 : ℤ) < WithZero.exp ((D + G).coeff (P i)) := by
      simpa only [WithZero.exp_zero] using hv1.trans_le hbd
    rw [WithZero.exp_lt_exp, WeilDivisor.coeff_add, hDP i, zero_add] at hlt
    exact hlt
  have hI_sub : I.image P ⊆ G.support := by
    intro Q hQ
    rw [Finset.mem_image] at hQ
    obtain ⟨i, hi, rfl⟩ := hQ
    have h1 := hI_coeff i hi
    exact WeilDivisor.mem_support_iff.mpr (by omega)
  have hsum_Z : (I.card : ℤ) ≤ Divisor.degree G := by
    calc (I.card : ℤ)
        = ∑ _i ∈ I, (1 : ℤ) := by simp
      _ ≤ ∑ i ∈ I, G.coeff (P i) * ((P i).degree : ℤ) := by
          refine Finset.sum_le_sum fun i hi ↦ ?_
          rw [hP i, Nat.cast_one, mul_one]
          exact hI_coeff i hi
      _ = ∑ Q ∈ I.image P, G.coeff Q * (Q.degree : ℤ) := by
          rw [Finset.sum_image fun i _ j _ hij ↦ hPinj hij]
      _ ≤ ∑ Q ∈ G.support, G.coeff Q * (Q.degree : ℤ) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg hI_sub fun Q _ _ ↦ ?_
          exact mul_nonneg (WeilDivisor.coeff_nonneg hG0 Q) (Int.natCast_nonneg _)
      _ = Divisor.degree G := (Divisor.degree_eq_sum_support G).symm
  have hle_nat : I.card ≤ s := by omega
  convert hle_nat

/-- Every evaluated function $f \in \mathcal{L}_s(D)$ has at most $s$ poles among the evaluation
places, so the Hamming distance from $\phi(f)$ to $(\infty, \dots, \infty)$ is at least
$|\iota| - s$. -/
theorem le_hammingDist_allNone_constructionEvalMap [Fintype ι] [DecidableEq k]
    {P : ι → Place k F} (hPinj : Function.Injective P) (hP : ∀ i, (P i).degree = 1)
    {D : Divisor k F} (hDP : ∀ i, D.coeff (P i) = 0) {s : ℕ}
    {f : F} (hf : f ∈ constructionShellUnion D s) :
    (Fintype.card ι : ℤ) - (s : ℤ) ≤
      (hammingDist (constructionEvalMap P hP f) (fun _ ↦ none) : ℤ) := by
  classical
  have hle := card_filter_evalOption_eq_none_le hPinj hP hDP hf
  have hpart := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset ι))
    fun i ↦ evalOption (hP i) f = none
  rw [Finset.card_univ] at hpart
  have hdist : hammingDist (constructionEvalMap P hP f) (fun _ ↦ none) =
      (Finset.univ.filter fun i : ι ↦ ¬ evalOption (hP i) f = none).card := by
    rw [hammingDist]
    rfl
  omega

/-- Under the guard $0 \le \deg D + s$, every $f \in \mathcal{L}_s(D)$ satisfies
$|\iota| - \deg D - 2s \le d(\phi(f), (\infty, \dots, \infty))$. -/
theorem sub_two_mul_le_hammingDist_allNone_constructionEvalMap [Fintype ι] [DecidableEq k]
    {P : ι → Place k F} (hPinj : Function.Injective P) (hP : ∀ i, (P i).degree = 1)
    {D : Divisor k F} (hDP : ∀ i, D.coeff (P i) = 0) {s : ℕ}
    (hms : 0 ≤ Divisor.degree D + (s : ℤ))
    {f : F} (hf : f ∈ constructionShellUnion D s) :
    (Fintype.card ι : ℤ) - Divisor.degree D - 2 * (s : ℤ) ≤
      (hammingDist (constructionEvalMap P hP f) (fun _ ↦ none) : ℤ) := by
  have hns := le_hammingDist_allNone_constructionEvalMap hPinj hP hDP hf
  omega

/-- When `s < Fintype.card ι`, the all-infinity codeword `(fun _ ↦ none)` does not lie in the
image `constructionEvalMap P hP '' constructionShellUnion D s`. -/
theorem allNone_notMem_image_constructionEvalMap [Fintype ι]
    {P : ι → Place k F} (hPinj : Function.Injective P) (hP : ∀ i, (P i).degree = 1)
    {D : Divisor k F} (hDP : ∀ i, D.coeff (P i) = 0) {s : ℕ} (hs : s < Fintype.card ι) :
    (fun _ : ι ↦ (none : Option k)) ∉ constructionEvalMap P hP '' constructionShellUnion D s := by
  classical
  rintro ⟨f, hf, heq⟩
  have hle := card_filter_evalOption_eq_none_le hPinj hP hDP hf
  have hall : (Finset.univ.filter fun i : ι ↦ evalOption (hP i) f = none) = Finset.univ := by
    rw [Finset.eq_univ_iff_forall]
    intro i
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ i, congrFun heq i⟩
  rw [hall, Finset.card_univ] at hle
  omega

/-- Pairwise Hamming distance lower bound on `constructionShellUnion D s`: for distinct
`f₁ ≠ f₂` in `constructionShellUnion D s`,
`|\iota| - \deg D - 2s \le d(\phi(f_1), \phi(f_2))`. -/
theorem le_hammingDist_constructionEvalMap [Fintype ι] [DecidableEq k]
    (hF : IsFunctionField k F) {P : ι → Place k F} (hPinj : Function.Injective P)
    (hP : ∀ i, (P i).degree = 1) {D : Divisor k F} (hDP : ∀ i, D.coeff (P i) = 0) {s : ℕ}
    {f₁ f₂ : F} (hf₁ : f₁ ∈ constructionShellUnion D s) (hf₂ : f₂ ∈ constructionShellUnion D s)
    (hne : f₁ ≠ f₂) :
    (Fintype.card ι : ℤ) - Divisor.degree D - 2 * (s : ℤ) ≤
      (hammingDist (constructionEvalMap P hP f₁) (constructionEvalMap P hP f₂) : ℤ) := by
  classical
  obtain ⟨G₁, hG₁0, hG₁deg, hf₁G⟩ := mem_constructionShellUnion_iff.mp hf₁
  obtain ⟨G₂, hG₂0, hG₂deg, hf₂G⟩ := mem_constructionShellUnion_iff.mp hf₂
  have hf₁L : f₁ ∈ riemannRochSpace (D + G₁) := (mem_riemannRochShell_iff.mp hf₁G).1
  have hf₂L : f₂ ∈ riemannRochSpace (D + G₂) := (mem_riemannRochShell_iff.mp hf₂G).1
  have hsub_mem : f₁ - f₂ ∈ riemannRochSpace (D + G₁ + G₂) := by
    have h1 : D + G₁ ≤ D + G₁ + G₂ := le_add_of_nonneg_right hG₂0
    have h2 : D + G₂ ≤ D + G₁ + G₂ := by
      have hle : D + G₂ ≤ D + (G₁ + G₂) :=
        add_le_add_right (le_add_of_nonneg_left hG₁0) D
      simpa only [add_assoc] using hle
    exact (riemannRochSpace (D + G₁ + G₂)).sub_mem
      (riemannRochSpace_mono h1 hf₁L) (riemannRochSpace_mono h2 hf₂L)
  let E_agree : Finset ι := Finset.univ.filter fun i : ι ↦
    constructionEvalMap P hP f₁ i = constructionEvalMap P hP f₂ i
  have hagree_mem : ∀ i ∈ E_agree,
      f₁ - f₂ ∈ riemannRochSpace (D + G₁ + G₂ - WeilDivisor.ofPoint (P i)) := by
    intro i hi
    have heval : evalOption (hP i) f₁ = evalOption (hP i) f₂ :=
      (Finset.mem_filter.mp hi).2
    have hDG₁ : 0 ≤ (D + G₁).coeff (P i) := by
      rw [WeilDivisor.coeff_add, hDP i, zero_add]
      exact WeilDivisor.coeff_nonneg hG₁0 (P i)
    have hDG₂ : 0 ≤ (D + G₂).coeff (P i) := by
      rw [WeilDivisor.coeff_add, hDP i, zero_add]
      exact WeilDivisor.coeff_nonneg hG₂0 (P i)
    exact sub_mem_riemannRochSpace_add_add_sub_ofPoint_of_evalOption_eq
      (hP i) hG₁0 hG₂0 (hDP i).le hDG₁ hDG₂ hf₁L hf₂L heval
  have hsum_mem : f₁ - f₂ ∈
      riemannRochSpace (D + G₁ + G₂ - ∑ Q ∈ E_agree.image P, WeilDivisor.ofPoint Q) := by
    refine (mem_riemannRochSpace_sub_sum_ofPoint_iff hsub_mem).mpr fun Q hQ ↦ ?_
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hQ
    exact hagree_mem i hi
  have hsum_eq : ∑ Q ∈ E_agree.image P, WeilDivisor.ofPoint Q =
      ∑ i ∈ E_agree, WeilDivisor.ofPoint (P i) :=
    Finset.sum_image fun i _ j _ hij ↦ hPinj hij
  rw [hsum_eq] at hsum_mem
  have hdeg_nonneg :
      0 ≤ Divisor.degree (D + G₁ + G₂ - ∑ i ∈ E_agree, WeilDivisor.ofPoint (P i)) := by
    by_contra hneg
    push Not at hneg
    have hbot := riemannRochSpace_eq_bot_of_degree_neg hF hneg
    rw [hbot, Submodule.mem_bot] at hsum_mem
    exact hne (sub_eq_zero.mp hsum_mem)
  have hdeg_eval :
      Divisor.degree (D + G₁ + G₂ - ∑ i ∈ E_agree, WeilDivisor.ofPoint (P i)) =
        Divisor.degree D + Divisor.degree G₁ + Divisor.degree G₂ - (E_agree.card : ℤ) := by
    rw [Divisor.degree_sub, Divisor.degree_add, Divisor.degree_add, map_sum]
    have hsum_deg : ∑ i ∈ E_agree, Divisor.degree (WeilDivisor.ofPoint (P i)) =
        (E_agree.card : ℤ) := by
      simp [hP]
    rw [hsum_deg]
  have hpart := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset ι))
    fun i ↦ constructionEvalMap P hP f₁ i = constructionEvalMap P hP f₂ i
  rw [Finset.card_univ] at hpart
  have hdist : E_agree.card +
      hammingDist (constructionEvalMap P hP f₁) (constructionEvalMap P hP f₂) =
      Fintype.card ι := by
    have hE_eq : E_agree.card = (Finset.univ.filter fun i : ι ↦
        constructionEvalMap P hP f₁ i = constructionEvalMap P hP f₂ i).card := by
      congr 1
    have hd_eq : hammingDist (constructionEvalMap P hP f₁) (constructionEvalMap P hP f₂) =
        (Finset.univ.filter fun i : ι ↦
          ¬ constructionEvalMap P hP f₁ i = constructionEvalMap P hP f₂ i).card := by
      rw [hammingDist]
    rw [hE_eq, hd_eq]
    exact hpart
  omega

/-- When $0 < |\iota| - \deg D - 2s$, `constructionEvalMap P hP` is injective on
`constructionShellUnion D s`. -/
theorem injOn_constructionEvalMap_constructionShellUnion [Fintype ι]
    (hF : IsFunctionField k F) {P : ι → Place k F} (hPinj : Function.Injective P)
    (hP : ∀ i, (P i).degree = 1) {D : Divisor k F} (hDP : ∀ i, D.coeff (P i) = 0) {s : ℕ}
    (hpos : 0 < (Fintype.card ι : ℤ) - Divisor.degree D - 2 * (s : ℤ)) :
    Set.InjOn (constructionEvalMap P hP) (constructionShellUnion D s) := by
  classical
  intro f₁ hf₁ f₂ hf₂ heq
  by_contra hne
  have hdist := le_hammingDist_constructionEvalMap hF hPinj hP hDP hf₁ hf₂ hne
  rw [heq, hammingDist_self, Nat.cast_zero] at hdist
  omega

end EvalAndCode

/-! ### 3. Theorem 3.3 (`\label{thm:3.3}`), counterexample, and Corollary 3.4 (`\label{cor:3.4}`) -/

section MainTheorems

/-- Exact cardinality formula
`(constructionCode P hP D s).card = 1 + (constructionShellUnion D s).ncard`
when `s < n` and `0 < (n : ℤ) - Divisor.degree D - 2 * (s : ℤ)`. -/
theorem card_constructionCode_eq {k F : Type*} [Field k] [Finite k] [Field F] [Algebra k F]
    (hF : IsFunctionField k F) {n : ℕ} (P : Fin n → Place k F)
    (hPinj : Function.Injective P) (hP : ∀ i, (P i).degree = 1)
    {D : Divisor k F} (hDP : ∀ i, D.coeff (P i) = 0) {s : ℕ}
    (hs : s < n) (hpos : 0 < (n : ℤ) - Divisor.degree D - 2 * (s : ℤ)) :
    (constructionCode P hP D s).card = 1 + (constructionShellUnion D s).ncard := by
  classical
  let S : Finset F := (finite_constructionShellUnion hF D s).toFinset
  have hcode_eq : constructionCode P hP D s =
      insert (fun _ : Fin n ↦ (none : Option k)) (S.image (constructionEvalMap P hP)) := by
    ext w
    simp [S, mem_constructionCode_iff, (finite_constructionShellUnion hF D s).mem_toFinset]
  have hnotMem : (fun _ : Fin n ↦ (none : Option k)) ∉ S.image (constructionEvalMap P hP) := by
    intro hmem
    rw [Finset.mem_image] at hmem
    obtain ⟨f, hfS, hfeq⟩ := hmem
    have hfU : f ∈ constructionShellUnion D s :=
      (finite_constructionShellUnion hF D s).mem_toFinset.mp hfS
    exact allNone_notMem_image_constructionEvalMap hPinj hP hDP
      (by simpa [Fintype.card_fin] using hs) ⟨f, hfU, hfeq⟩
  have hinj : Set.InjOn (constructionEvalMap P hP) (S : Set F) := by
    rw [(finite_constructionShellUnion hF D s).coe_toFinset]
    exact injOn_constructionEvalMap_constructionShellUnion hF hPinj hP hDP
      (by simpa [Fintype.card_fin] using hpos)
  rw [hcode_eq, Finset.card_insert_of_notMem hnotMem, Finset.card_image_of_injOn hinj,
    ← Set.ncard_eq_toFinset_card _ (finite_constructionShellUnion hF D s), add_comm]

/-- **Theorem 3.3 (`\label{thm:3.3}`, explicit-code form)** on rational places
`P : Fin n → Place k F` and divisor `D` avoiding `P`: under `2g - 1 ≤ m = deg D`, `0 ≤ m + s`, and
`0 < n - m - 2s`, `constructionCode P hP D s` has size at least `2` (satisfying both the `ℕ` and
`ℝ` shell-sum lower bounds) and minimum Hamming distance at least `n - m - 2s`. -/
theorem constructionCode_card_and_hammingMinDist
    {k F : Type*} [Field k] [Finite k] [DecidableEq k] [Field F] [Algebra k F]
    (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    {n : ℕ} (P : Fin n → Place k F) (hPinj : Function.Injective P) (hP : ∀ i, (P i).degree = 1)
    {D : Divisor k F} {m : ℤ} (hDdeg : Divisor.degree D = m) (hDP : ∀ i, D.coeff (P i) = 0)
    (hm : 2 * (genus k F : ℤ) - 1 ≤ m) {s : ℕ} (hms : 0 ≤ m + (s : ℤ))
    (hdist_pos : 0 < (n : ℤ) - m - 2 * (s : ℤ)) :
    2 ≤ (constructionCode P hP D s).card ∧
      (∀ {m₀ : ℕ}, (m₀ : ℤ) = m - (genus k F : ℤ) + 1 →
        1 + ∑ i ∈ Finset.range (s + 1),
          (Nat.card k - 1) ^ i * Nat.card k ^ m₀ * Divisor.effectiveDivisorCount k F i ≤
          (constructionCode P hP D s).card) ∧
      (1 : ℝ) + ∑ i ∈ Finset.range (s + 1),
          ((Nat.card k : ℝ) - 1) ^ i * (Nat.card k : ℝ) ^ (m - (genus k F : ℤ) + 1) *
            (Divisor.effectiveDivisorCount k F i : ℝ) ≤
        ((constructionCode P hP D s).card : ℝ) ∧
      (n : ℤ) - m - 2 * (s : ℤ) ≤
        ((constructionCode P hP D s : Set (Fin n → Option k)).hammingMinDist : ℤ) := by
  have hs_lt : s < n := by omega
  have hpos' : 0 < (n : ℤ) - Divisor.degree D - 2 * (s : ℤ) := hDdeg.symm ▸ hdist_pos
  have hcard_eq : (constructionCode P hP D s).card = 1 + (constructionShellUnion D s).ncard :=
    card_constructionCode_eq hF P hPinj hP hDP hs_lt hpos'
  have hm' : 2 * (genus k F : ℤ) - 1 ≤ Divisor.degree D := hDdeg.symm ▸ hm
  have hnat_bound : ∀ {m₀ : ℕ}, (m₀ : ℤ) = m - (genus k F : ℤ) + 1 →
      1 + ∑ i ∈ Finset.range (s + 1),
        (Nat.card k - 1) ^ i * Nat.card k ^ m₀ * Divisor.effectiveDivisorCount k F i ≤
        (constructionCode P hP D s).card := by
    intro m₀ hm₀
    rw [hcard_eq]
    have hm₀' : (m₀ : ℤ) = Divisor.degree D - (genus k F : ℤ) + 1 := hDdeg.symm ▸ hm₀
    exact Nat.add_le_add_left (ncard_constructionShellUnion_ge hF hex hm' s hm₀') 1
  have htwo : 2 ≤ (constructionCode P hP D s).card := by
    have hm_nonneg : 0 ≤ m - (genus k F : ℤ) + 1 := by omega
    let m₀ : ℕ := (m - (genus k F : ℤ) + 1).toNat
    have hm₀ : (m₀ : ℤ) = m - (genus k F : ℤ) + 1 := Int.toNat_of_nonneg hm_nonneg
    have hbd := hnat_bound hm₀
    have h0_mem : 0 ∈ Finset.range (s + 1) := Finset.mem_range.mpr (Nat.succ_pos s)
    have hsingle : (Nat.card k - 1) ^ 0 * Nat.card k ^ m₀ * Divisor.effectiveDivisorCount k F 0 ≤
        ∑ i ∈ Finset.range (s + 1),
          (Nat.card k - 1) ^ i * Nat.card k ^ m₀ * Divisor.effectiveDivisorCount k F i :=
      Finset.single_le_sum (f := fun i ↦
          (Nat.card k - 1) ^ i * Nat.card k ^ m₀ * Divisor.effectiveDivisorCount k F i)
        (fun _ _ ↦ Nat.zero_le _) h0_mem
    have hA0 : Divisor.effectiveDivisorCount k F 0 = 1 := Divisor.effectiveDivisorCount_zero hF
    have hpow_pos : 1 ≤ Nat.card k ^ m₀ := Nat.one_le_pow m₀ _ Finite.card_pos
    rw [pow_zero, one_mul, hA0, mul_one] at hsingle
    omega
  have hreal_bound : (1 : ℝ) + ∑ i ∈ Finset.range (s + 1),
      ((Nat.card k : ℝ) - 1) ^ i * (Nat.card k : ℝ) ^ (m - (genus k F : ℤ) + 1) *
        (Divisor.effectiveDivisorCount k F i : ℝ) ≤
      ((constructionCode P hP D s).card : ℝ) := by
    rw [hcard_eq]
    have hR := le_real_ncard_constructionShellUnion hF hex hm' s
    push_cast
    rw [← hDdeg]
    linarith
  have hdist_bound : (n : ℤ) - m - 2 * (s : ℤ) ≤
       ((constructionCode P hP D s : Set (Fin n → Option k)).hammingMinDist : ℤ) := by
    have hnt : (constructionCode P hP D s : Set (Fin n → Option k)).Nontrivial :=
      Finset.one_lt_card_iff_nontrivial.mp (by omega)
    let d₀ : ℕ := ((n : ℤ) - m - 2 * (s : ℤ)).toNat
    have hd₀ : (d₀ : ℤ) = (n : ℤ) - m - 2 * (s : ℤ) := Int.toNat_of_nonneg hdist_pos.le
    rw [← hd₀]
    norm_cast
    refine (Set.le_hammingMinDist_iff hnt).mpr fun x hx y hy hxy ↦ ?_
    have hd₀_Z : (d₀ : ℤ) ≤ (hammingDist x y : ℤ) := by
      rw [hd₀]
      rw [Finset.mem_coe, mem_constructionCode_iff] at hx hy
      rcases hx with rfl | ⟨f₁, hf₁, rfl⟩
      · rcases hy with rfl | ⟨f₂, hf₂, rfl⟩
        · exact absurd rfl hxy
        · rw [hammingDist_comm, ← hDdeg]
          simpa only [Fintype.card_fin] using
            sub_two_mul_le_hammingDist_allNone_constructionEvalMap hPinj hP hDP
              (by simpa [hDdeg] using hms) hf₂
      · rcases hy with rfl | ⟨f₂, hf₂, rfl⟩
        · rw [← hDdeg]
          simpa only [Fintype.card_fin] using
            sub_two_mul_le_hammingDist_allNone_constructionEvalMap hPinj hP hDP
              (by simpa [hDdeg] using hms) hf₁
        · have hfne : f₁ ≠ f₂ := fun h ↦ hxy (congrArg (constructionEvalMap P hP) h)
          have hd := le_hammingDist_constructionEvalMap hF hPinj hP hDP hf₁ hf₂ hfne
          simpa only [Fintype.card_fin, hDdeg] using hd
    exact_mod_cast hd₀_Z
  exact ⟨htwo, hnat_bound, hreal_bound, hdist_bound⟩

/-- Existence of `n` distinct rational places when `n ≤ closedPointCount k F 1`. -/
theorem exists_rationalPlaces_embedding {k F : Type*} [Field k] [Finite k] [Field F]
    [Algebra k F] (hF : IsFunctionField k F) {n : ℕ} (hn : n ≤ closedPointCount k F 1) :
    ∃ P : Fin n → Place k F, Function.Injective P ∧ ∀ i, (P i).degree = 1 := by
  let S := {P : Place k F // P.degree = 1}
  have hSfin : Finite S := (finite_setOf_place_degree_eq hF 1).to_subtype
  let _ : Fintype S := Fintype.ofFinite S
  have hcard : n ≤ Fintype.card S := by
    rwa [Fintype.card_eq_nat_card, ← closedPointCount_def]
  let f : Fin n → S := (Fintype.equivFin S).symm ∘ Fin.castLE hcard
  have hf : Function.Injective f :=
    (Fintype.equivFin S).symm.injective.comp (Fin.castLE_injective hcard)
  refine ⟨fun i ↦ (f i).1, Subtype.val_injective.comp hf, fun i ↦ (f i).2⟩

/-- **Theorem 3.3 (`\label{thm:3.3}`)**: for any algebraic function field $F / k$ of genus $g$ over
an exact finite constant field $k$ of cardinality $q$ with at least $n$ rational places, and
integers $m \ge 2g - 1$, $s \ge 0$ satisfying $0 \le m + s$ and $n - m - 2s > 0$, there exists a
$(q + 1)$-ary code $C \subseteq (\mathrm{Option}\; k)^n$ of size $|C| \ge 2$ satisfying
$|C| \ge 1 + \sum_{i=0}^s (q - 1)^i q^{m - g + 1} A_i$ and $d(C) \ge n - m - 2s$. -/
theorem exists_code_construction
    {k F : Type*} [Field k] [Finite k] [DecidableEq k] [Field F] [Algebra k F]
    (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    {n : ℕ} (hn : n ≤ closedPointCount k F 1) {m : ℤ} (hm : 2 * (genus k F : ℤ) - 1 ≤ m)
    {s : ℕ} (hms : 0 ≤ m + (s : ℤ)) (hdist_pos : 0 < (n : ℤ) - m - 2 * (s : ℤ)) :
    ∃ C : Finset (Fin n → Option k),
      2 ≤ C.card ∧
      (∀ {m₀ : ℕ}, (m₀ : ℤ) = m - (genus k F : ℤ) + 1 →
        1 + ∑ i ∈ Finset.range (s + 1),
          (Nat.card k - 1) ^ i * Nat.card k ^ m₀ * Divisor.effectiveDivisorCount k F i ≤ C.card) ∧
      (1 : ℝ) + ∑ i ∈ Finset.range (s + 1),
          ((Nat.card k : ℝ) - 1) ^ i * (Nat.card k : ℝ) ^ (m - (genus k F : ℤ) + 1) *
            (Divisor.effectiveDivisorCount k F i : ℝ) ≤ (C.card : ℝ) ∧
      (n : ℤ) - m - 2 * (s : ℤ) ≤ ((C : Set (Fin n → Option k)).hammingMinDist : ℤ) := by
  obtain ⟨P, hPinj, hP⟩ := exists_rationalPlaces_embedding hF hn
  obtain ⟨R₁, R₂, _, _, hDdeg, hDcoeff⟩ :=
    exists_constructionDivisor hF hex (le_refl (4 * genus k F + 3)) m
  let D : Divisor k F := m • (WeilDivisor.ofPoint R₁ - WeilDivisor.ofPoint R₂)
  refine ⟨constructionCode P hP D s, ?_⟩
  exact constructionCode_card_and_hammingMinDist hF hex P hPinj hP hDdeg
    (fun i ↦ hDcoeff (P i) (hP i)) hm hms hdist_pos

/-- **Counterexample for the unguarded boundary $g = 0, m = -1, s = 0$ in `\label{thm:3.3}`**: on
$\mathbb{F}_2(X) / \mathbb{F}_2$ ($g = 0$, $n = 3$, $m = -1$, $s = 0$), the unguarded hypotheses
hold ($3 \le N_1(\mathbb{F}_2(X)) = 3$, $m = -1 \ge 2g - 1 = -1$, $s = 0 \ge 0$,
$n - m - 2s = 4 > 0$, and $D = -(R_1 - R_2)$ avoids all rational places), yet the constructed code
has cardinality $2$ and minimum distance $3 < 4 = n - m - 2s$, and in fact no nontrivial code of
length $3$ over `Option (ZMod 2)` has minimum distance at least $4$. -/
theorem thm3_3_counterexample_ratFunc_zmod_two :
    let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    ∃ (P : Fin 3 → Place (ZMod 2) (RatFunc (ZMod 2)))
      (hP : ∀ i, (P i).degree = 1)
      (R₁ R₂ : Place (ZMod 2) (RatFunc (ZMod 2))),
      Function.Injective P ∧ R₁.degree = 4 ∧ R₂.degree = 3 ∧
      let D : Divisor (ZMod 2) (RatFunc (ZMod 2)) :=
        (-1 : ℤ) • (WeilDivisor.ofPoint R₁ - WeilDivisor.ofPoint R₂)
      3 ≤ closedPointCount (ZMod 2) (RatFunc (ZMod 2)) 1 ∧
      genus (ZMod 2) (RatFunc (ZMod 2)) = 0 ∧
      Divisor.degree D = -1 ∧
      (∀ Q : Place (ZMod 2) (RatFunc (ZMod 2)), Q.degree = 1 → D.coeff Q = 0) ∧
      2 * (genus (ZMod 2) (RatFunc (ZMod 2)) : ℤ) - 1 ≤ Divisor.degree D ∧
      0 < (3 : ℤ) - Divisor.degree D - 2 * (0 : ℤ) ∧
      (constructionCode P hP D 0).card = 2 ∧
      ((constructionCode P hP D 0 : Set (Fin 3 → Option (ZMod 2))).hammingMinDist : ℤ) = 3 ∧
      ((constructionCode P hP D 0 : Set (Fin 3 → Option (ZMod 2))).hammingMinDist : ℤ) <
        (3 : ℤ) - Divisor.degree D - 2 * (0 : ℤ) ∧
      ∀ C : Finset (Fin 3 → Option (ZMod 2)), 2 ≤ C.card →
        ((C : Set (Fin 3 → Option (ZMod 2))).hammingMinDist : ℤ) <
          (3 : ℤ) - Divisor.degree D - 2 * (0 : ℤ) := by
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hF := IsFunctionField.ratFunc (ZMod 2)
  have hex : IsIntegrallyClosedIn (ZMod 2) (RatFunc (ZMod 2)) := isIntegrallyClosedIn_ratFunc
  have hg : genus (ZMod 2) (RatFunc (ZMod 2)) = 0 := genus_ratFunc (ZMod 2)
  have hcnt : closedPointCount (ZMod 2) (RatFunc (ZMod 2)) 1 = 3 :=
    closedPointCount_ratFunc_zmod_two_one
  obtain ⟨P, hPinj, hP⟩ := exists_rationalPlaces_embedding hF (by rw [hcnt])
  obtain ⟨R₁, R₂, hR₁, hR₂, hDdeg, hDcoeff⟩ :=
    exists_constructionDivisor hF hex (by rw [hg] : 4 * genus (ZMod 2) (RatFunc (ZMod 2)) + 3 ≤ 3)
      (-1)
  let D : Divisor (ZMod 2) (RatFunc (ZMod 2)) :=
    (-1 : ℤ) • (WeilDivisor.ofPoint R₁ - WeilDivisor.ofPoint R₂)
  have hU : constructionShellUnion D 0 = {0} := by
    ext f; rw [mem_constructionShellUnion_iff, Set.mem_singleton_iff]
    refine ⟨?_, fun h ↦ h ▸ ⟨0, le_rfl, by simp, by rw [riemannRochShell_zero]; exact zero_mem _⟩⟩
    rintro ⟨G, hG0, hGdeg, hfG⟩
    have hG_nonneg : 0 ≤ Divisor.degree G := Divisor.degree_nonneg hG0
    obtain rfl : G = 0 := (Divisor.degree_eq_zero_iff hF hG0).mp (by omega)
    rwa [riemannRochShell_zero, riemannRochSpace_eq_bot_of_degree_neg hF (by rw [hDdeg]; omega),
      Submodule.bot_coe, Set.mem_singleton_iff] at hfG
  let wNone : Fin 3 → Option (ZMod 2) := fun _ ↦ none
  let wZero : Fin 3 → Option (ZMod 2) := fun _ ↦ some 0
  have heval0 : constructionEvalMap P hP 0 = wZero := by
    ext i; rw [constructionEvalMap_apply, evalOption_zero]
  have hcode_eq : constructionCode P hP D 0 = {wNone, wZero} := by
    ext w; rw [mem_constructionCode_iff, Finset.mem_insert, Finset.mem_singleton, hU]
    simp [wNone, wZero, heval0, eq_comm]
  have hne : wNone ≠ wZero := fun h ↦ by have h0 := congrFun h 0; simp [wNone, wZero] at h0
  have hmin_eq : ((constructionCode P hP D 0 : Set (Fin 3 → Option (ZMod 2))).hammingMinDist : ℤ) =
      3 := by
    have hset : (constructionCode P hP D 0 : Set (Fin 3 → Option (ZMod 2))) = {wNone, wZero} := by
      rw [hcode_eq, Finset.coe_insert, Finset.coe_singleton]
    rw [hset, Set.hammingMinDist_pair, hammingDist]
    have hfilt : (Finset.univ.filter fun i : Fin 3 ↦ wNone i ≠ wZero i) = Finset.univ := by
      ext i; simp [wNone, wZero]
    rw [hfilt, Finset.card_univ, Fintype.card_fin]; norm_num
  refine ⟨P, hP, R₁, R₂, hPinj, hR₁, hR₂, by rw [hcnt], hg, hDdeg, hDcoeff,
    by rw [hg, hDdeg]; omega, by rw [hDdeg]; omega, ?_, hmin_eq, ?_, fun C hC2 ↦ ?_⟩
  · rw [hcode_eq, Finset.card_pair hne]
  · rw [hmin_eq, hDdeg]; norm_num
  · have hnt : (C : Set (Fin 3 → Option (ZMod 2))).Nontrivial :=
      Finset.one_lt_card_iff_nontrivial.mp (by omega)
    have ⟨x, hx, y, hy, hxy⟩ := hnt
    have h1 : (C : Set (Fin 3 → Option (ZMod 2))).hammingMinDist ≤ hammingDist x y :=
      (Set.le_hammingMinDist_iff hnt).mp le_rfl x hx y hy hxy
    have h2 : hammingDist x y ≤ Fintype.card (Fin 3) := hammingDist_le_card_fintype
    rw [Fintype.card_fin] at h2
    rw [hDdeg]; omega

/-- **Corollary 3.4 (`\label{cor:3.4}`, exact-distance nonlinear code construction)**: for an
algebraic function field $F / k$ of genus $g$ over an exact finite constant field $k$ of order $q$
with $n \le N_1(F / k)$, $1 \le m$, $2g - 1 \le m$, and $2 \le d \le n - m$, there exists a
$(q + 1)$-ary code $C$ of length $n$, cardinality $|C| \ge 2$, and exact minimum Hamming distance
$d(C) = d$, satisfying
$$|C| \ge 1 + \max_{2g - 1 \le m' \le n - d} \sum_{i = 0}^{\lfloor(n - d - m') / 2\rfloor}
(q - 1)^i q^{m' - g + 1} A_i$$
(in both `∀ m'` and `Finset.sup'` forms over `ℕ` and `ℝ`). -/
theorem exists_code_construction_exact_dist
    {k F : Type*} [Field k] [Finite k] [DecidableEq k] [Field F] [Algebra k F]
    (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    {n d : ℕ} (hn : n ≤ closedPointCount k F 1) {m : ℤ} (hm_pos : 1 ≤ m)
    (hm_low : 2 * (genus k F : ℤ) - 1 ≤ m) (hd_low : 2 ≤ d)
    (hd_high : (d : ℤ) ≤ (n : ℤ) - m) :
    ∃ C : Finset (Fin n → Option k),
      2 ≤ C.card ∧
      (C : Set (Fin n → Option k)).hammingMinDist = d ∧
      (∀ m' ∈ Finset.Icc (2 * (genus k F : ℤ) - 1) ((n : ℤ) - d), ∀ {m₀ s₀ : ℕ},
        (m₀ : ℤ) = m' - (genus k F : ℤ) + 1 → (2 * s₀ : ℤ) ≤ (n : ℤ) - d - m' →
        1 + ∑ i ∈ Finset.range (s₀ + 1),
          (Nat.card k - 1) ^ i * Nat.card k ^ m₀ * Divisor.effectiveDivisorCount k F i ≤ C.card) ∧
      (Finset.Icc (2 * (genus k F : ℤ) - 1) ((n : ℤ) - d)).sup'
        ⟨m, Finset.mem_Icc.mpr ⟨hm_low, by omega⟩⟩
        (fun m' ↦ 1 + ∑ i ∈ Finset.range (((n : ℤ) - (d : ℤ) - m').toNat / 2 + 1),
          (Nat.card k - 1) ^ i * Nat.card k ^ (m' - (genus k F : ℤ) + 1).toNat *
            Divisor.effectiveDivisorCount k F i) ≤ C.card ∧
      (∀ m' ∈ Finset.Icc (2 * (genus k F : ℤ) - 1) ((n : ℤ) - d),
        (1 : ℝ) + ∑ i ∈ Finset.range (((n : ℤ) - (d : ℤ) - m').toNat / 2 + 1),
          ((Nat.card k : ℝ) - 1) ^ i * (Nat.card k : ℝ) ^ (m' - (genus k F : ℤ) + 1) *
            (Divisor.effectiveDivisorCount k F i : ℝ) ≤ (C.card : ℝ)) ∧
      (Finset.Icc (2 * (genus k F : ℤ) - 1) ((n : ℤ) - d)).sup'
        ⟨m, Finset.mem_Icc.mpr ⟨hm_low, by omega⟩⟩
        (fun m' ↦ (1 : ℝ) + ∑ i ∈ Finset.range (((n : ℤ) - (d : ℤ) - m').toNat / 2 + 1),
          ((Nat.card k : ℝ) - 1) ^ i * (Nat.card k : ℝ) ^ (m' - (genus k F : ℤ) + 1) *
            (Divisor.effectiveDivisorCount k F i : ℝ)) ≤ (C.card : ℝ) := by
  let S_m : Finset ℤ := Finset.Icc (2 * (genus k F : ℤ) - 1) ((n : ℤ) - d)
  have hS_ne : S_m.Nonempty := ⟨m, Finset.mem_Icc.mpr ⟨hm_low, by omega⟩⟩
  let boundNat : ℤ → ℕ := fun m' ↦
    1 + ∑ i ∈ Finset.range (((n : ℤ) - (d : ℤ) - m').toNat / 2 + 1),
      (Nat.card k - 1) ^ i * Nat.card k ^ (m' - (genus k F : ℤ) + 1).toNat *
        Divisor.effectiveDivisorCount k F i
  obtain ⟨m_opt, hm_opt_mem, hm_opt_max⟩ := Finset.exists_mem_eq_sup' hS_ne boundNat
  have hm_opt_bounds : 2 * (genus k F : ℤ) - 1 ≤ m_opt ∧ m_opt ≤ (n : ℤ) - d :=
    Finset.mem_Icc.mp hm_opt_mem
  let s_opt : ℕ := ((n : ℤ) - (d : ℤ) - m_opt).toNat / 2
  have hms_opt : 0 ≤ m_opt + (s_opt : ℤ) := by
    rcases le_or_gt 0 m_opt with hm0 | hm_neg
    · omega
    · have : 2 ≤ ((n : ℤ) - (d : ℤ) - m_opt).toNat := by omega
      omega
  have hdist_pos : 0 < (n : ℤ) - m_opt - 2 * (s_opt : ℤ) := by omega
  obtain ⟨C₀, hC₀_card, hC₀_nat, _, hC₀_dist⟩ :=
    exists_code_construction hF hex hn hm_opt_bounds.1 hms_opt hdist_pos
  obtain ⟨C, hC_card_eq, hC_dist⟩ := exists_code_card_eq_hammingMinDist_eq_of_le
    hC₀_card (by omega : 1 ≤ d) (by omega : d ≤ (C₀ : Set (Fin n → Option k)).hammingMinDist)
  have hsup_nat_le : S_m.sup' hS_ne boundNat ≤ C.card := by
    rw [hm_opt_max, hC_card_eq]
    exact hC₀_nat (Int.toNat_of_nonneg (by omega))
  have hforall_nat : ∀ m' ∈ S_m, ∀ {m₀ s₀ : ℕ},
      (m₀ : ℤ) = m' - (genus k F : ℤ) + 1 → (2 * s₀ : ℤ) ≤ (n : ℤ) - d - m' →
      1 + ∑ i ∈ Finset.range (s₀ + 1),
        (Nat.card k - 1) ^ i * Nat.card k ^ m₀ * Divisor.effectiveDivisorCount k F i ≤ C.card := by
    intro m' hm' m₀ s₀ hm₀ hs₀
    have hm'_bounds : 2 * (genus k F : ℤ) - 1 ≤ m' ∧ m' ≤ (n : ℤ) - d := Finset.mem_Icc.mp hm'
    have hm₀_toNat : m₀ = (m' - (genus k F : ℤ) + 1).toNat := by omega
    have hs₀_le : s₀ ≤ ((n : ℤ) - (d : ℤ) - m').toNat / 2 := by omega
    refine (Nat.add_le_add_left ?_ 1).trans ((Finset.le_sup' boundNat hm').trans hsup_nat_le)
    rw [hm₀_toNat]
    exact Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.succ_le_succ hs₀_le))
  have hforall_real : ∀ m' ∈ S_m,
      (1 : ℝ) + ∑ i ∈ Finset.range (((n : ℤ) - (d : ℤ) - m').toNat / 2 + 1),
        ((Nat.card k : ℝ) - 1) ^ i * (Nat.card k : ℝ) ^ (m' - (genus k F : ℤ) + 1) *
          (Divisor.effectiveDivisorCount k F i : ℝ) ≤ (C.card : ℝ) := by
    intro m' hm'
    have hm'_bounds : 2 * (genus k F : ℤ) - 1 ≤ m' ∧ m' ≤ (n : ℤ) - d := Finset.mem_Icc.mp hm'
    have hm₀_eq : ((m' - (genus k F : ℤ) + 1).toNat : ℤ) = m' - (genus k F : ℤ) + 1 :=
      Int.toNat_of_nonneg (by omega)
    have hq1 : 1 ≤ Nat.card k := Nat.one_le_iff_ne_zero.mpr Finite.card_pos.ne'
    have hcast : ((boundNat m' : ℕ) : ℝ) ≤ (C.card : ℝ) :=
      by exact_mod_cast (Finset.le_sup' boundNat hm').trans hsup_nat_le
    dsimp only [boundNat] at hcast
    push_cast [Nat.cast_sub hq1] at hcast
    simpa only [← zpow_natCast, hm₀_eq] using hcast
  exact ⟨C, hC_card_eq ▸ hC₀_card, hC_dist, hforall_nat, hsup_nat_le, hforall_real,
    Finset.sup'_le hS_ne _ hforall_real⟩

end MainTheorems

end Papers.arxiv_2208_14569
