module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergiy Borodachov, "Absolute Minima of
   Potentials of a Certain Class of Spherical Designs", arXiv:2212.04594,
   https://arxiv.org/abs/2212.04594. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_04594.MainTheorems

/-!
# Configurations on $S^5$: Schläfli $\overline{\omega}_{27}$, $\overline{\omega}_{54}$, and $E_6$

Definitions and foundational properties of the three $S^5$ configurations studied in Table 4,
Row 7 and Section 9 of Sergiy Borodachov, *Absolute Minima of Potentials of a
Certain Class of Spherical Designs* (`arXiv:2212.04594`):

1. **Sign-parity and $S^5$ coordinate helpers**: `signReal`, `minusCount`, `evenSign5`, `oddSign6`,
   and inner-product / extensionality identities on `EuclideanSphere 6`.
2. **Schläfli configuration $\overline{\omega}_{27}$ (Table 4, Row 7)**: explicit $27$-point
   configuration on $S^5 \subset \mathbb{R}^6$, exact dot-product set $\{1, 1/4, -1/2\}$, spherical
   $4$-design and strongly $2$-sharp properties, disjointness from $-\overline{\omega}_{27}$, and
   universal minimization on $-\overline{\omega}_{27}$ for potentials with (strictly) concave
   $f'''$ on $(0, 4)$.
3. **Symmetrized Schläfli $\overline{\omega}_{54}$**:
   $\overline{\omega}_{54} = \overline{\omega}_{27} \cup (-\overline{\omega}_{27})$, cardinality
   $54$, central symmetry, and spherical $5$-design property.
4. **Normalized $E_6$ root system $\overline{\omega}_{72}$**:
   explicit $72$-point configuration ($40$ pair-supported roots and $32$ half-integer roots),
   membership characterization, cardinality $72$, central symmetry, and inner-product formulas.

## Main declarations

* `Papers.arxiv_2212_04594.signReal`, `Papers.arxiv_2212_04594.minusCount`,
  `Papers.arxiv_2212_04594.evenSign5`, `Papers.arxiv_2212_04594.oddSign6`.
* `Papers.arxiv_2212_04594.schlafliPole`, `Papers.arxiv_2212_04594.schlafliMid`,
  `Papers.arxiv_2212_04594.schlafliHex`, `Papers.arxiv_2212_04594.schlafli27`,
  `Papers.arxiv_2212_04594.mem_schlafli27`, `Papers.arxiv_2212_04594.card_schlafli27`,
  `Papers.arxiv_2212_04594.dotProductSet_schlafli27`,
  `Papers.arxiv_2212_04594.offDiagDotProducts_schlafli27`,
  `Papers.arxiv_2212_04594.isSphericalDesignSet_schlafli27`,
  `Papers.arxiv_2212_04594.isStronglySharpConfig_schlafli27`,
  `Papers.arxiv_2212_04594.disjoint_schlafli27_antipodal`,
  `Papers.arxiv_2212_04594.sphericalPotential_le_schlafli27`,
  `Papers.arxiv_2212_04594.eq_minPotential_iff_mem_antipodal_schlafli27`,
  `Papers.arxiv_2212_04594.isUniversalMinimum_schlafli27`.
* `Papers.arxiv_2212_04594.symmSchlafli54`, `Papers.arxiv_2212_04594.card_symmSchlafli54`,
  `Papers.arxiv_2212_04594.antipodalConfig_symmSchlafli54`,
  `Papers.arxiv_2212_04594.isSphericalDesignSet_symmSchlafli54`.
* `Papers.arxiv_2212_04594.e6Pair`, `Papers.arxiv_2212_04594.e6Half`,
  `Papers.arxiv_2212_04594.e6Roots72`, `Papers.arxiv_2212_04594.mem_e6Roots72`,
  `Papers.arxiv_2212_04594.card_e6Roots72`,
  `Papers.arxiv_2212_04594.antipodalConfig_e6Roots72`.

## Source correspondence

* `main.tex` (`arXiv:2212.04594`):
  - Table 4, Row 7: `schlafli27`, `isStronglySharpConfig_schlafli27`,
    `sphericalPotential_le_schlafli27`, `eq_minPotential_iff_mem_antipodal_schlafli27`,
    `isUniversalMinimum_schlafli27`.
  - Section 9: `symmSchlafli54`, `card_symmSchlafli54`,
    `isSphericalDesignSet_symmSchlafli54`, `e6Roots72`, `card_e6Roots72`,
    `antipodalConfig_e6Roots72`.

## Formalization Notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2212_04594

open Finset Metric Polynomial Set
open scoped InnerProductSpace

/-! ### 1. Sign-Parity and $S^5$ Coordinate Helpers -/

/-- Sign factor $(-1)^b \in \{-1, 1\}$ (`true ↦ -1`, `false ↦ 1`). -/
def signReal (b : Bool) : ℝ := if b then -1 else 1

/-- Definitional unfolding of `signReal`. -/
theorem signReal_def (b : Bool) : signReal b = if b then -1 else 1 := by rfl

/-- Number of `true` (minus-sign) entries in a Boolean tuple. -/
def minusCount {n : ℕ} (ε : Fin n → Bool) : ℕ :=
  ∑ i : Fin n, if ε i then 1 else 0

/-- Definitional unfolding of `minusCount`. -/
theorem minusCount_def {n : ℕ} (ε : Fin n → Bool) :
    minusCount ε = ∑ i : Fin n, if ε i then 1 else 0 := by rfl

/-- Canonical extension of `b : Fin 4 → Bool` to an even-parity tuple in `Fin 5 → Bool`. -/
def evenSign5 (b : Fin 4 → Bool) : Fin 5 → Bool :=
  Fin.snoc b (decide (Odd (minusCount b)))

/-- Definitional unfolding of `evenSign5`. -/
theorem evenSign5_def (b : Fin 4 → Bool) :
    evenSign5 b = Fin.snoc b (decide (Odd (minusCount b))) := by rfl

/-- Canonical extension of `b : Fin 5 → Bool` to an odd-parity tuple in `Fin 6 → Bool`. -/
def oddSign6 (b : Fin 5 → Bool) : Fin 6 → Bool :=
  Fin.snoc b (decide (Even (minusCount b)))

/-- Definitional unfolding of `oddSign6`. -/
theorem oddSign6_def (b : Fin 5 → Bool) :
    oddSign6 b = Fin.snoc b (decide (Even (minusCount b))) := by rfl

/-- Every sign factor squares to $1$. -/
theorem signReal_sq (b : Bool) : (signReal b) ^ 2 = 1 := by
  cases b <;> simp [signReal_def]

/-- Negating a Boolean sign negates `signReal`. -/
theorem signReal_not (b : Bool) : signReal (!b) = -signReal b := by
  cases b <;> simp [signReal_def]

/-- Multiplication of sign factors corresponds to Boolean `xor`. -/
theorem signReal_mul (a b : Bool) : signReal a * signReal b = signReal (xor a b) := by
  cases a <;> cases b <;> simp [signReal_def]

private lemma signReal_ne_zero (b : Bool) : signReal b ≠ 0 := by
  cases b <;> norm_num [signReal_def]

/-- Polar decomposition of a real number into its sign factor and absolute value. -/
theorem eq_signReal_mul_abs (x : ℝ) : x = signReal (decide (x < 0)) * |x| := by
  by_cases h : x < 0
  · simp [signReal_def, h, abs_of_neg h]
  · simp [signReal_def, h, abs_of_nonneg (not_lt.mp h)]

/-- Multiplying a real number by its sign factor yields its absolute value. -/
theorem signReal_mul_eq_abs (x : ℝ) : signReal (decide (x < 0)) * x = |x| := by
  by_cases h : x < 0
  · simp [signReal_def, h, abs_of_neg h]
  · simp [signReal_def, h, abs_of_nonneg (not_lt.mp h)]

private lemma minusCount_le {n : ℕ} (ε : Fin n → Bool) : minusCount ε ≤ n := by
  rw [minusCount_def]
  calc ∑ i : Fin n, (if ε i then 1 else 0)
      ≤ ∑ _i : Fin n, 1 := Finset.sum_le_sum fun i _ ↦ by cases ε i <;> decide
    _ = n := by simp

private lemma sum_signReal_eq {n : ℕ} (ε : Fin n → Bool) :
    ∑ i : Fin n, signReal (ε i) = (n : ℝ) - 2 * (minusCount ε : ℝ) := by
  have hterm : ∀ i : Fin n, signReal (ε i) = 1 - 2 * ((if ε i then 1 else 0 : ℕ) : ℝ) := by
    intro i; cases ε i <;> norm_num [signReal_def]
  simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one, ← Finset.mul_sum, minusCount_def, Nat.cast_sum]

/-- Complementing all entries of a Boolean tuple replaces `minusCount ε` by `n - minusCount ε`. -/
theorem minusCount_not {n : ℕ} (ε : Fin n → Bool) :
    minusCount (fun i ↦ !(ε i)) + minusCount ε = n := by
  rw [minusCount_def, minusCount_def, ← Finset.sum_add_distrib]
  have h : ∀ i : Fin n, (if !(ε i) then 1 else 0) + (if ε i then 1 else 0) = 1 := fun i ↦ by
    cases ε i <;> rfl
  simp_rw [h]
  simp

/-- Pointwise `xor` adds `minusCount` modulo $2$. -/
theorem minusCount_xor_mod_two {n : ℕ} (ε δ : Fin n → Bool) :
    minusCount (fun i ↦ xor (ε i) (δ i)) % 2 = (minusCount ε + minusCount δ) % 2 := by
  have hsum : minusCount (fun i ↦ xor (ε i) (δ i)) +
      2 * (∑ i : Fin n, if ε i && δ i then 1 else 0) = minusCount ε + minusCount δ := by
    rw [minusCount_def, minusCount_def, minusCount_def, Finset.mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    cases ε i <;> cases δ i <;> rfl
  omega

/-- Appending one Boolean entry increases `minusCount` by $1$ if `true` and $0$ if `false`. -/
theorem minusCount_snoc {n : ℕ} (b : Fin n → Bool) (s : Bool) :
    minusCount (Fin.snoc b s) = minusCount b + if s then 1 else 0 := by
  rw [minusCount_def, Fin.sum_univ_castSucc, minusCount_def]
  simp [Fin.snoc_castSucc, Fin.snoc_last]

/-- Every `evenSign5 b` has an even number of `true` entries. -/
theorem even_minusCount_evenSign5 (b : Fin 4 → Bool) :
    Even (minusCount (evenSign5 b)) := by
  rw [evenSign5_def, minusCount_snoc]
  by_cases h : Odd (minusCount b)
  · rcases h with ⟨k, hk⟩; refine ⟨k + 1, ?_⟩; simp [hk]; omega
  · have he : Even (minusCount b) := Nat.not_odd_iff_even.mp h
    simpa [h] using he

private lemma evenSign5_injective : Function.Injective evenSign5 := fun a b hab ↦ by
  funext i
  have h := congrFun hab i.castSucc
  simpa [evenSign5_def] using h

private lemma evenSign5_xor (a b : Fin 4 → Bool) :
    evenSign5 (fun i ↦ xor (a i) (b i)) = fun j ↦ xor (evenSign5 a j) (evenSign5 b j) := by
  funext j
  refine Fin.lastCases ?_ (fun i ↦ ?_) j
  · simp only [evenSign5_def, Fin.snoc_last]
    have hmod := minusCount_xor_mod_two a b
    rcases Nat.mod_two_eq_zero_or_one (minusCount a) with ha | ha <;>
      rcases Nat.mod_two_eq_zero_or_one (minusCount b) with hb | hb <;>
      simp [Nat.odd_iff, hmod, Nat.add_mod, ha, hb]
  · simp [evenSign5_def]

/-- Every even-parity tuple in `Fin 5 → Bool` is determined by its first four entries via
`evenSign5`. -/
theorem eq_evenSign5_of_even {ε : Fin 5 → Bool} (hε : Even (minusCount ε)) :
    ε = evenSign5 (fun i : Fin 4 ↦ ε i.castSucc) := by
  have hsum : minusCount ε = minusCount (fun i : Fin 4 ↦ ε i.castSucc) +
      if ε (Fin.last 4) then 1 else 0 := by
    rw [minusCount_def, Fin.sum_univ_castSucc, minusCount_def]
  funext j
  refine Fin.lastCases ?_ (fun i ↦ by simp [evenSign5_def]) j
  simp only [evenSign5_def, Fin.snoc_last]
  rcases hε with ⟨k, hk⟩
  cases h4 : ε (Fin.last 4)
  · simp only [h4, Bool.false_eq_true, ↓reduceIte, add_zero] at hsum
    have hne : ¬ Odd (minusCount (fun i : Fin 4 ↦ ε i.castSucc)) := by
      rw [Nat.odd_iff]; omega
    simp [hne]
  · simp only [h4, ↓reduceIte] at hsum
    have hodd : Odd (minusCount (fun i : Fin 4 ↦ ε i.castSucc)) := by
      rw [Nat.odd_iff]; omega
    simp [hodd]

/-- Every `oddSign6 b` has an odd number of `true` entries. -/
theorem odd_minusCount_oddSign6 (b : Fin 5 → Bool) :
    Odd (minusCount (oddSign6 b)) := by
  rw [oddSign6_def, minusCount_snoc]
  by_cases h : Even (minusCount b)
  · rcases h with ⟨k, hk⟩; refine ⟨k, ?_⟩; simp [hk]; omega
  · have ho : Odd (minusCount b) := Nat.not_even_iff_odd.mp h
    simpa [h] using ho

private lemma oddSign6_injective : Function.Injective oddSign6 := fun a b hab ↦ by
  funext i
  have h := congrFun hab i.castSucc
  simpa [oddSign6_def] using h

/-- Every odd-parity tuple in `Fin 6 → Bool` is determined by its first five entries via
`oddSign6`. -/
theorem eq_oddSign6_of_odd {ε : Fin 6 → Bool} (hε : Odd (minusCount ε)) :
    ε = oddSign6 (fun i : Fin 5 ↦ ε i.castSucc) := by
  have hsum : minusCount ε = minusCount (fun i : Fin 5 ↦ ε i.castSucc) +
      if ε (Fin.last 5) then 1 else 0 := by
    rw [minusCount_def, Fin.sum_univ_castSucc, minusCount_def]
  funext j
  refine Fin.lastCases ?_ (fun i ↦ by simp [oddSign6_def]) j
  simp only [oddSign6_def, Fin.snoc_last]
  rcases hε with ⟨k, hk⟩
  cases h5 : ε (Fin.last 5)
  · simp only [h5, Bool.false_eq_true, ↓reduceIte, add_zero] at hsum
    have hne : ¬ Even (minusCount (fun i : Fin 5 ↦ ε i.castSucc)) := by
      rw [Nat.even_iff]; omega
    simp [hne]
  · simp only [h5, ↓reduceIte] at hsum
    have hev : Even (minusCount (fun i : Fin 5 ↦ ε i.castSucc)) := by
      rw [Nat.even_iff]; omega
    simp [hev]

/-- Decomposition of the inner product on $\mathbb{R}^6$ into the first five coordinates and the
sixth coordinate. -/
theorem inner_fin6 (x y : EuclideanSpace ℝ (Fin 6)) :
    ⟪x, y⟫_ℝ = (∑ i : Fin 5, x i.castSucc * y i.castSucc) + x 5 * y 5 := by
  rw [PiLp.inner_apply, Fin.sum_univ_castSucc]
  simp only [RCLike.inner_apply, conj_trivial, Fin.last]
  exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _) (mul_comm _ _)

/-- Unit-norm identity on $S^5 \subset \mathbb{R}^6$ split into the first five coordinates and the
sixth coordinate. -/
theorem sum_sq_fin6 (x : EuclideanSphere 6) :
    (∑ i : Fin 5, ((x : EuclideanSpace ℝ (Fin 6)) i.castSucc) ^ 2) +
      ((x : EuclideanSpace ℝ (Fin 6)) 5) ^ 2 = 1 := by
  have h1 : ⟪(x : EuclideanSpace ℝ (Fin 6)), (x : EuclideanSpace ℝ (Fin 6))⟫_ℝ = 1 :=
    (inner_eq_one_iff x x).mpr rfl
  rw [inner_fin6] at h1
  simpa only [sq] using h1

private lemma norm_toLp_eq_one_of_sum_sq (v : Fin 6 → ℝ)
    (hv : (∑ i : Fin 5, (v i.castSucc) ^ 2) + (v (Fin.last 5)) ^ 2 = 1) :
    ‖WithLp.toLp 2 v‖ = 1 := by
  have hsq : ‖WithLp.toLp 2 v‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, inner_fin6]
    simpa only [sq, show (5 : Fin 6) = Fin.last 5 from rfl] using hv
  nlinarith [norm_nonneg (WithLp.toLp 2 v)]

private def mkSphere6 (v : Fin 6 → ℝ)
    (hv : (∑ i : Fin 5, (v i.castSucc) ^ 2) + (v (Fin.last 5)) ^ 2 = 1) : EuclideanSphere 6 :=
  ⟨WithLp.toLp 2 v, mem_sphere_zero_iff_norm.mpr (norm_toLp_eq_one_of_sum_sq v hv)⟩

/-- Coordinatewise extensionality for points of $S^5 \subset \mathbb{R}^6$. -/
theorem ext_sphere6 {x y : EuclideanSphere 6}
    (h5 : ∀ i : Fin 5, (x : EuclideanSpace ℝ (Fin 6)) i.castSucc =
      (y : EuclideanSpace ℝ (Fin 6)) i.castSucc)
    (hlast : (x : EuclideanSpace ℝ (Fin 6)) 5 = (y : EuclideanSpace ℝ (Fin 6)) 5) : x = y := by
  ext j
  exact Fin.lastCases hlast h5 j

/-- Radical identity $\sqrt{3/8} = \sqrt{3} / (2\sqrt{2})$. -/
theorem sqrt_three_div_eight :
    Real.sqrt (3 / 8 : ℝ) = Real.sqrt 3 / (2 * Real.sqrt 2) := by
  have hnn1 : 0 ≤ Real.sqrt (3 / 8 : ℝ) := Real.sqrt_nonneg _
  have hnn2 : 0 ≤ Real.sqrt 3 / (2 * Real.sqrt 2) := by positivity
  refine (sq_eq_sq₀ hnn1 hnn2).mp ?_
  rw [Real.sq_sqrt (by norm_num), div_pow, mul_pow, Real.sq_sqrt (by norm_num),
    Real.sq_sqrt (by norm_num)]
  norm_num

/-- An odd-parity $6$-tuple of signs sums to $\pm 4$ or $0$, so after scaling by
$\sqrt{3}/(8\sqrt{2})$ it lies in $\{-\sqrt{3/8}, 0, \sqrt{3/8}\}$. -/
theorem sum_signReal_mul_mem_of_odd {ε : Fin 6 → Bool} (hodd : Odd (minusCount ε)) :
    (∑ j : Fin 6, signReal (ε j)) * (Real.sqrt 3 / (8 * Real.sqrt 2)) ∈
      ({-Real.sqrt (3 / 8), 0, Real.sqrt (3 / 8)} : Finset ℝ) := by
  rw [sum_signReal_eq, sqrt_three_div_eight]
  have hle := minusCount_le ε
  rcases hodd with ⟨m, hm⟩
  have hcases : minusCount ε = 1 ∨ minusCount ε = 3 ∨ minusCount ε = 5 := by omega
  simp only [Finset.mem_insert, Finset.mem_singleton]
  rcases hcases with h | h | h <;> rw [h] <;> push_cast
  · right; right; ring
  · right; left; ring
  · left; ring

/-- Converse parity criterion: if $(\sum_{j=0}^5 (-1)^{\varepsilon_j})\sqrt{3}/(8\sqrt{2})$ lies in
$\{-\sqrt{3/8}, 0, \sqrt{3/8}\}$, then $\varepsilon$ has an odd number of minus signs. -/
theorem odd_minusCount_of_sum_signReal_mul_mem {ε : Fin 6 → Bool}
    (hmem : (∑ j : Fin 6, signReal (ε j)) * (Real.sqrt 3 / (8 * Real.sqrt 2)) ∈
      ({-Real.sqrt (3 / 8), 0, Real.sqrt (3 / 8)} : Finset ℝ)) :
    Odd (minusCount ε) := by
  rw [sum_signReal_eq, sqrt_three_div_eight] at hmem
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
  have hc_pos : (0 : ℝ) < Real.sqrt 3 / (8 * Real.sqrt 2) := by positivity
  have hfactor : Real.sqrt 3 / (2 * Real.sqrt 2) = 4 * (Real.sqrt 3 / (8 * Real.sqrt 2)) := by
    ring
  rw [hfactor] at hmem
  have hval : (6 : ℝ) - 2 * (minusCount ε : ℝ) = -4 ∨
      (6 : ℝ) - 2 * (minusCount ε : ℝ) = 0 ∨ (6 : ℝ) - 2 * (minusCount ε : ℝ) = 4 := by
    rcases hmem with h | h | h
    · left; nlinarith
    · right; left; nlinarith
    · right; right; nlinarith
  have hnat : minusCount ε = 5 ∨ minusCount ε = 3 ∨ minusCount ε = 1 := by
    rcases hval with h | h | h
    · left; exact_mod_cast (by linarith : (minusCount ε : ℝ) = 5)
    · right; left; exact_mod_cast (by linarith : (minusCount ε : ℝ) = 3)
    · right; right; exact_mod_cast (by linarith : (minusCount ε : ℝ) = 1)
  rcases hnat with h | h | h <;> rw [h]
  · exact ⟨2, by omega⟩
  · exact ⟨1, by omega⟩
  · exact ⟨0, by omega⟩

/-! ### 2. Schläfli Configuration $\overline{\omega}_{27}$ and Table 4, Row 7 -/

/-- The north-pole vector $(0, 0, 0, 0, 0, 1) \in \overline{\omega}_{27} \subset S^5$. -/
def schlafliPole : EuclideanSphere 6 :=
  mkSphere6 (Fin.lastCases 1 fun _ : Fin 5 ↦ 0)
    (by simp only [Fin.lastCases_castSucc, Fin.lastCases_last]; norm_num)

/-- One of the $10$ middle-layer vectors in $\overline{\omega}_{27} \subset S^5$:
$\pm\sqrt{3}/2$ in coordinate $i \in \{0, \dots, 4\}$, $-1/2$ in the sixth coordinate, and $0$
elsewhere. -/
def schlafliMid (i : Fin 5) (s : Bool) : EuclideanSphere 6 :=
  mkSphere6 (Fin.lastCases (-(1 / 2)) fun k : Fin 5 ↦
      if k = i then signReal s * Real.sqrt 3 / 2 else 0) (by
    have hsum : ∑ k : Fin 5,
        (if k = i then signReal s * Real.sqrt 3 / 2 else 0) ^ 2 = 3 / 4 := by
      have hite : ∀ k : Fin 5, (if k = i then signReal s * Real.sqrt 3 / 2 else 0) ^ 2 =
          if k = i then 3 / 4 else 0 := fun k ↦ by
        split_ifs
        · rw [div_pow, mul_pow, signReal_sq, one_mul, Real.sq_sqrt (by norm_num)]; norm_num
        · norm_num
      simp [hite]
    simp only [Fin.lastCases_castSucc, Fin.lastCases_last]
    rw [hsum]; norm_num)

/-- One of the $16$ even-parity vectors in $\overline{\omega}_{27} \subset S^5$:
$(\pm\sqrt{3}/4, \dots, \pm\sqrt{3}/4, 1/4)$ with an even number of minus signs. -/
def schlafliHex (b : Fin 4 → Bool) : EuclideanSphere 6 :=
  mkSphere6 (Fin.lastCases (1 / 4) fun k : Fin 5 ↦
      signReal (evenSign5 b k) * Real.sqrt 3 / 4) (by
    have hterm : ∀ k : Fin 5, (signReal (evenSign5 b k) * Real.sqrt 3 / 4) ^ 2 = 3 / 16 :=
      fun k ↦ by
        rw [div_pow, mul_pow, signReal_sq, one_mul, Real.sq_sqrt (by norm_num)]; norm_num
    simp only [Fin.lastCases_castSucc, Fin.lastCases_last, hterm]
    simp; norm_num)

/-- The $27$-point Schläfli configuration $\overline{\omega}_{27} \subset S^5$. -/
def schlafli27 : Finset (EuclideanSphere 6) := by
  classical
  exact insert schlafliPole
    ((Finset.univ.image fun p : Fin 5 × Bool ↦ schlafliMid p.1 p.2) ∪
      (Finset.univ.image schlafliHex))

/-- Definitional unfolding of `schlafli27`. -/
theorem schlafli27_def :
    schlafli27 = by
      classical
      exact insert schlafliPole
        ((Finset.univ.image fun p : Fin 5 × Bool ↦ schlafliMid p.1 p.2) ∪
          (Finset.univ.image schlafliHex)) := by rfl

/-- Membership characterization for `schlafli27`. -/
theorem mem_schlafli27 {x : EuclideanSphere 6} :
    x ∈ schlafli27 ↔
      x = schlafliPole ∨ (∃ i : Fin 5, ∃ s : Bool, x = schlafliMid i s) ∨
        (∃ b : Fin 4 → Bool, x = schlafliHex b) := by
  classical
  rw [schlafli27_def, Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_image]
  constructor
  · rintro (rfl | ⟨⟨i, s⟩, _, rfl⟩ | ⟨b, _, rfl⟩)
    · exact Or.inl rfl
    · exact Or.inr (Or.inl ⟨i, s, rfl⟩)
    · exact Or.inr (Or.inr ⟨b, rfl⟩)
  · rintro (rfl | ⟨i, s, rfl⟩ | ⟨b, rfl⟩)
    · exact Or.inl rfl
    · exact Or.inr (Or.inl ⟨(i, s), Finset.mem_univ _, rfl⟩)
    · exact Or.inr (Or.inr ⟨b, Finset.mem_univ _, rfl⟩)

/-- Sixth coordinate of `schlafliPole`. -/
theorem schlafliPole_last : (schlafliPole : EuclideanSpace ℝ (Fin 6)) 5 = 1 := by rfl

/-- First five coordinates of `schlafliPole`. -/
theorem schlafliPole_castSucc (i : Fin 5) :
    (schlafliPole : EuclideanSpace ℝ (Fin 6)) i.castSucc = 0 := by
  simp [schlafliPole, mkSphere6]

/-- Sixth coordinate of `schlafliMid`. -/
theorem schlafliMid_last (i : Fin 5) (s : Bool) :
    (schlafliMid i s : EuclideanSpace ℝ (Fin 6)) 5 = -(1 / 2) := by rfl

/-- First five coordinates of `schlafliMid`. -/
theorem schlafliMid_castSucc (i k : Fin 5) (s : Bool) :
    (schlafliMid i s : EuclideanSpace ℝ (Fin 6)) k.castSucc =
      if k = i then signReal s * Real.sqrt 3 / 2 else 0 := by
  simp [schlafliMid, mkSphere6]

/-- Sixth coordinate of `schlafliHex`. -/
theorem schlafliHex_last (b : Fin 4 → Bool) :
    (schlafliHex b : EuclideanSpace ℝ (Fin 6)) 5 = 1 / 4 := by rfl

/-- First five coordinates of `schlafliHex`. -/
theorem schlafliHex_castSucc (b : Fin 4 → Bool) (k : Fin 5) :
    (schlafliHex b : EuclideanSpace ℝ (Fin 6)) k.castSucc =
      signReal (evenSign5 b k) * Real.sqrt 3 / 4 := by
  simp [schlafliHex, mkSphere6]

private lemma schlafliMid_injective :
    Function.Injective (fun p : Fin 5 × Bool ↦ schlafliMid p.1 p.2) := by
  rintro ⟨i₁, s₁⟩ ⟨i₂, s₂⟩ h
  have h1 := congrArg (fun z : EuclideanSphere 6 ↦ (z : EuclideanSpace ℝ (Fin 6)) i₁.castSucc) h
  simp only [schlafliMid_castSucc, ↓reduceIte] at h1
  have hi : i₁ = i₂ := by
    by_contra hne
    simp only [hne, ↓reduceIte] at h1
    have hpos : Real.sqrt 3 / 2 ≠ 0 := by positivity
    have hzero : signReal s₁ * (Real.sqrt 3 / 2) = 0 := by linarith
    exact (mul_ne_zero (signReal_ne_zero s₁) hpos) hzero
  subst hi
  simp only [↓reduceIte] at h1
  have hs : s₁ = s₂ := by
    cases s₁ <;> cases s₂ <;> simp [signReal_def] at h1 ⊢
    all_goals linarith [Real.sqrt_pos.mpr (show (0 : ℝ) < 3 by norm_num)]
  exact Prod.ext rfl hs

private lemma schlafliHex_injective : Function.Injective schlafliHex := by
  intro a b hab
  refine evenSign5_injective (funext fun k ↦ ?_)
  have hk := congrArg (fun z : EuclideanSphere 6 ↦ (z : EuclideanSpace ℝ (Fin 6)) k.castSucc) hab
  simp only [schlafliHex_castSucc] at hk
  cases ha : evenSign5 a k <;> cases hb : evenSign5 b k <;> simp [ha, hb, signReal_def] at hk ⊢
  all_goals linarith [Real.sqrt_pos.mpr (show (0 : ℝ) < 3 by norm_num)]

private lemma schlafli_blocks_disjoint :
    schlafliPole ∉ ((Finset.univ.image fun p : Fin 5 × Bool ↦ schlafliMid p.1 p.2) ∪
        (Finset.univ.image schlafliHex)) ∧
      Disjoint (Finset.univ.image fun p : Fin 5 × Bool ↦ schlafliMid p.1 p.2)
        (Finset.univ.image schlafliHex) := by
  classical
  refine ⟨fun h ↦ ?_, Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦ ?_⟩
  · rcases Finset.mem_union.mp h with hm | hh
    · obtain ⟨⟨i, s⟩, _, hEq⟩ := Finset.mem_image.mp hm
      have h5 := congrArg (fun z : EuclideanSphere 6 ↦ (z : EuclideanSpace ℝ (Fin 6)) 5) hEq
      simp only [schlafliMid_last, schlafliPole_last] at h5; norm_num at h5
    · obtain ⟨b, _, hEq⟩ := Finset.mem_image.mp hh
      have h5 := congrArg (fun z : EuclideanSphere 6 ↦ (z : EuclideanSpace ℝ (Fin 6)) 5) hEq
      simp only [schlafliHex_last, schlafliPole_last] at h5; norm_num at h5
  · obtain ⟨⟨i, s⟩, _, rfl⟩ := Finset.mem_image.mp hx₁
    obtain ⟨b, _, hEq⟩ := Finset.mem_image.mp hx₂
    have h5 := congrArg (fun z : EuclideanSphere 6 ↦ (z : EuclideanSpace ℝ (Fin 6)) 5) hEq
    simp only [schlafliHex_last, schlafliMid_last] at h5; norm_num at h5

/-- The Schläfli configuration $\overline{\omega}_{27}$ has cardinality $27$. -/
theorem card_schlafli27 : schlafli27.card = 27 := by
  classical
  obtain ⟨hnot, hdisj⟩ := schlafli_blocks_disjoint
  rw [schlafli27_def, Finset.card_insert_of_notMem hnot, Finset.card_union_of_disjoint hdisj,
    Finset.card_image_of_injective _ schlafliMid_injective,
    Finset.card_image_of_injective _ schlafliHex_injective]
  simp

private lemma sum_schlafli27 {β : Type*} [AddCommMonoid β] (g : EuclideanSphere 6 → β) :
    ∑ y ∈ schlafli27, g y =
      g schlafliPole + (∑ i : Fin 5, ∑ s : Bool, g (schlafliMid i s)) +
        ∑ b : Fin 4 → Bool, g (schlafliHex b) := by
  classical
  obtain ⟨hnot, hdisj⟩ := schlafli_blocks_disjoint
  rw [schlafli27_def, Finset.sum_insert hnot, Finset.sum_union hdisj,
    Finset.sum_image (fun _ _ _ _ h ↦ schlafliMid_injective h),
    Finset.sum_image (fun _ _ _ _ h ↦ schlafliHex_injective h),
    Fintype.sum_prod_type, add_assoc]

private lemma inner_schlafliPole_mid (i : Fin 5) (s : Bool) :
    ⟪(schlafliPole : EuclideanSpace ℝ (Fin 6)),
      (schlafliMid i s : EuclideanSpace ℝ (Fin 6))⟫_ℝ = -(1 / 2) := by
  rw [inner_fin6]; simp [schlafliPole_castSucc, schlafliPole_last, schlafliMid_last]

private lemma inner_schlafliPole_hex (b : Fin 4 → Bool) :
    ⟪(schlafliPole : EuclideanSpace ℝ (Fin 6)),
      (schlafliHex b : EuclideanSpace ℝ (Fin 6))⟫_ℝ = 1 / 4 := by
  rw [inner_fin6]; simp [schlafliPole_castSucc, schlafliPole_last, schlafliHex_last]

private lemma inner_schlafliMid_mid (i j : Fin 5) (s t : Bool) :
    ⟪(schlafliMid i s : EuclideanSpace ℝ (Fin 6)),
      (schlafliMid j t : EuclideanSpace ℝ (Fin 6))⟫_ℝ =
      if i = j then (if s = t then 1 else -(1 / 2)) else 1 / 4 := by
  rw [inner_fin6]
  have hsum : ∑ k : Fin 5, (schlafliMid i s : EuclideanSpace ℝ (Fin 6)) k.castSucc *
      (schlafliMid j t : EuclideanSpace ℝ (Fin 6)) k.castSucc =
      if i = j then signReal (xor s t) * (3 / 4) else 0 := by
    have hterm : ∀ k : Fin 5, (schlafliMid i s : EuclideanSpace ℝ (Fin 6)) k.castSucc *
        (schlafliMid j t : EuclideanSpace ℝ (Fin 6)) k.castSucc =
        if k = i then (if i = j then signReal (xor s t) * (3 / 4) else 0) else 0 := fun k ↦ by
      simp only [schlafliMid_castSucc]
      by_cases hki : k = i
      · subst hki; by_cases hij : k = j
        · subst hij
          simp only [↓reduceIte]
          calc (signReal s * Real.sqrt 3 / 2) * (signReal t * Real.sqrt 3 / 2)
              = (signReal s * signReal t) * (Real.sqrt 3 ^ 2 / 4) := by ring
            _ = signReal (xor s t) * (3 / 4) := by rw [signReal_mul, Real.sq_sqrt (by norm_num)]
        · simp [hij]
      · simp [hki]
    simp [hterm]
  rw [hsum, schlafliMid_last, schlafliMid_last]
  split_ifs with hij hst
  · subst hst; simp [signReal_def]; norm_num
  · cases s <;> cases t <;> simp_all [signReal_def] <;> norm_num
  · norm_num

private lemma inner_schlafliMid_hex (i : Fin 5) (s : Bool) (b : Fin 4 → Bool) :
    ⟪(schlafliMid i s : EuclideanSpace ℝ (Fin 6)),
      (schlafliHex b : EuclideanSpace ℝ (Fin 6))⟫_ℝ =
      if evenSign5 b i = s then 1 / 4 else -(1 / 2) := by
  rw [inner_fin6]
  have hsum : ∑ k : Fin 5, (schlafliMid i s : EuclideanSpace ℝ (Fin 6)) k.castSucc *
      (schlafliHex b : EuclideanSpace ℝ (Fin 6)) k.castSucc =
      signReal (xor s (evenSign5 b i)) * (3 / 8) := by
    have hterm : ∀ k : Fin 5, (schlafliMid i s : EuclideanSpace ℝ (Fin 6)) k.castSucc *
        (schlafliHex b : EuclideanSpace ℝ (Fin 6)) k.castSucc =
        if k = i then signReal (xor s (evenSign5 b i)) * (3 / 8) else 0 := fun k ↦ by
      simp only [schlafliMid_castSucc, schlafliHex_castSucc]
      by_cases hki : k = i
      · subst hki; simp only [↓reduceIte]
        calc (signReal s * Real.sqrt 3 / 2) * (signReal (evenSign5 b k) * Real.sqrt 3 / 4)
            = (signReal s * signReal (evenSign5 b k)) * (Real.sqrt 3 ^ 2 / 8) := by ring
          _ = signReal (xor s (evenSign5 b k)) * (3 / 8) := by
              rw [signReal_mul, Real.sq_sqrt (by norm_num)]
      · simp [hki]
    simp [hterm]
  rw [hsum, schlafliMid_last, schlafliHex_last]
  cases s <;> cases hbi : evenSign5 b i <;> simp [signReal_def] <;> norm_num

private lemma inner_schlafliHex_hex (a b : Fin 4 → Bool) :
    ⟪(schlafliHex a : EuclideanSpace ℝ (Fin 6)),
      (schlafliHex b : EuclideanSpace ℝ (Fin 6))⟫_ℝ =
      1 - 3 / 8 * (minusCount (evenSign5 (fun i ↦ xor (a i) (b i))) : ℝ) := by
  rw [inner_fin6, schlafliHex_last, schlafliHex_last]
  have hsum : ∑ k : Fin 5, (schlafliHex a : EuclideanSpace ℝ (Fin 6)) k.castSucc *
      (schlafliHex b : EuclideanSpace ℝ (Fin 6)) k.castSucc =
      (3 / 16 : ℝ) * ∑ k : Fin 5, signReal (evenSign5 (fun i ↦ xor (a i) (b i)) k) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [schlafliHex_castSucc, schlafliHex_castSucc, evenSign5_xor]
    calc (signReal (evenSign5 a k) * Real.sqrt 3 / 4) *
            (signReal (evenSign5 b k) * Real.sqrt 3 / 4)
        = (Real.sqrt 3 ^ 2 / 16) * (signReal (evenSign5 a k) * signReal (evenSign5 b k)) := by ring
      _ = 3 / 16 * signReal (xor (evenSign5 a k) (evenSign5 b k)) := by
          rw [Real.sq_sqrt (by norm_num), signReal_mul]
  rw [hsum, sum_signReal_eq]
  push_cast
  ring

private lemma card_filter_evenSign5_eq :
    ∀ (i : Fin 5) (s : Bool),
      (Finset.univ.filter fun b : Fin 4 → Bool ↦ evenSign5 b i = s).card = 8 := by
  decide

private lemma card_filter_minusCount_evenSign5 :
    (Finset.univ.filter fun c : Fin 4 → Bool ↦ minusCount (evenSign5 c) = 0).card = 1 ∧
      (Finset.univ.filter fun c : Fin 4 → Bool ↦ minusCount (evenSign5 c) = 2).card = 10 ∧
      (Finset.univ.filter fun c : Fin 4 → Bool ↦ minusCount (evenSign5 c) = 4).card = 5 := by
  decide

private lemma sum_schlafli27_inner {x : EuclideanSphere 6} (hx : x ∈ schlafli27) (φ : ℝ → ℝ) :
    ∑ y ∈ schlafli27, φ ⟪(x : EuclideanSpace ℝ (Fin 6)), (y : EuclideanSpace ℝ (Fin 6))⟫_ℝ =
      φ 1 + 16 * φ (1 / 4) + 10 * φ (-(1 / 2)) := by
  rw [sum_schlafli27]
  rcases mem_schlafli27.mp hx with rfl | ⟨i, s, rfl⟩ | ⟨a, rfl⟩
  · have h1 : ⟪(schlafliPole : EuclideanSpace ℝ (Fin 6)),
        (schlafliPole : EuclideanSpace ℝ (Fin 6))⟫_ℝ = 1 := (inner_eq_one_iff _ _).mpr rfl
    simp only [h1, inner_schlafliPole_mid, inner_schlafliPole_hex, Finset.sum_const,
      Finset.card_univ, Fintype.card_bool, Fintype.card_fin, Fintype.card_fun, nsmul_eq_mul]
    norm_num; ring
  · have hpole : ⟪(schlafliMid i s : EuclideanSpace ℝ (Fin 6)),
        (schlafliPole : EuclideanSpace ℝ (Fin 6))⟫_ℝ = -(1 / 2) := by
      rw [real_inner_comm]; exact inner_schlafliPole_mid i s
    have hmid : ∑ j : Fin 5, ∑ t : Bool, φ ⟪(schlafliMid i s : EuclideanSpace ℝ (Fin 6)),
        (schlafliMid j t : EuclideanSpace ℝ (Fin 6))⟫_ℝ =
        φ 1 + φ (-(1 / 2)) + 8 * φ (1 / 4) := by
      simp_rw [inner_schlafliMid_mid]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      have hdiag : (∑ t : Bool, φ (if i = i then if s = t then 1 else -(1 / 2) else 1 / 4)) =
          φ 1 + φ (-(1 / 2)) := by
        cases s <;> simp [add_comm]
      have hoff : ∑ j ∈ Finset.univ.erase i,
          ∑ t : Bool, φ (if i = j then if s = t then 1 else -(1 / 2) else 1 / 4) =
          8 * φ (1 / 4) := by
        have hcongr : ∀ j ∈ Finset.univ.erase i,
            (∑ t : Bool, φ (if i = j then if s = t then 1 else -(1 / 2) else 1 / 4)) =
              2 * φ (1 / 4) := fun j hj ↦ by
          have hne : i ≠ j := (Finset.ne_of_mem_erase hj).symm
          simp [hne, two_mul]
        rw [Finset.sum_congr rfl hcongr, Finset.sum_const,
          Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
        norm_num; ring
      rw [hdiag, hoff]
    have hhex : ∑ b : Fin 4 → Bool, φ ⟪(schlafliMid i s : EuclideanSpace ℝ (Fin 6)),
        (schlafliHex b : EuclideanSpace ℝ (Fin 6))⟫_ℝ =
        8 * φ (1 / 4) + 8 * φ (-(1 / 2)) := by
      simp_rw [inner_schlafliMid_hex]
      have hite : ∀ b : Fin 4 → Bool,
          φ (if evenSign5 b i = s then 1 / 4 else -(1 / 2)) =
            if evenSign5 b i = s then φ (1 / 4) else φ (-(1 / 2)) := fun b ↦ by
        split_ifs <;> rfl
      simp_rw [hite, Finset.sum_ite, Finset.sum_const, nsmul_eq_mul]
      have hcard1 := card_filter_evenSign5_eq i s
      have hcard2 : (Finset.univ.filter fun b : Fin 4 → Bool ↦ ¬ evenSign5 b i = s).card = 8 := by
        have h := Finset.card_filter_add_card_filter_not
          (s := (Finset.univ : Finset (Fin 4 → Bool))) (p := fun b ↦ evenSign5 b i = s)
        rw [hcard1, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at h
        omega
      rw [hcard1, hcard2]; norm_num
    rw [hpole, hmid, hhex]; ring
  · have hpole : ⟪(schlafliHex a : EuclideanSpace ℝ (Fin 6)),
        (schlafliPole : EuclideanSpace ℝ (Fin 6))⟫_ℝ = 1 / 4 := by
      rw [real_inner_comm]; exact inner_schlafliPole_hex a
    have hmid : ∑ i : Fin 5, ∑ s : Bool, φ ⟪(schlafliHex a : EuclideanSpace ℝ (Fin 6)),
        (schlafliMid i s : EuclideanSpace ℝ (Fin 6))⟫_ℝ =
        5 * φ (1 / 4) + 5 * φ (-(1 / 2)) := by
      have hinner : ∀ i : Fin 5, ∑ s : Bool, φ ⟪(schlafliHex a : EuclideanSpace ℝ (Fin 6)),
          (schlafliMid i s : EuclideanSpace ℝ (Fin 6))⟫_ℝ = φ (1 / 4) + φ (-(1 / 2)) := fun i ↦ by
        have hcomm : ∀ s : Bool, ⟪(schlafliHex a : EuclideanSpace ℝ (Fin 6)),
            (schlafliMid i s : EuclideanSpace ℝ (Fin 6))⟫_ℝ =
            if evenSign5 a i = s then 1 / 4 else -(1 / 2) := fun s ↦ by
          rw [real_inner_comm, inner_schlafliMid_hex]
        simp_rw [hcomm]
        cases evenSign5 a i <;> simp [add_comm]
      simp_rw [hinner]; simp
    have hhex : ∑ b : Fin 4 → Bool, φ ⟪(schlafliHex a : EuclideanSpace ℝ (Fin 6)),
        (schlafliHex b : EuclideanSpace ℝ (Fin 6))⟫_ℝ =
        φ 1 + 10 * φ (1 / 4) + 5 * φ (-(1 / 2)) := by
      simp_rw [inner_schlafliHex_hex]
      let σ : (Fin 4 → Bool) ≃ (Fin 4 → Bool) :=
        { toFun := fun b i ↦ xor (a i) (b i)
          invFun := fun b i ↦ xor (a i) (b i)
          left_inv := fun b ↦ funext fun i ↦ by dsimp only; cases a i <;> cases b i <;> rfl
          right_inv := fun b ↦ funext fun i ↦ by dsimp only; cases a i <;> cases b i <;> rfl }
      change ∑ b : Fin 4 → Bool, φ (1 - 3 / 8 * (minusCount (evenSign5 (σ b)) : ℝ)) = _
      rw [Equiv.sum_comp σ (fun c ↦ φ (1 - 3 / 8 * (minusCount (evenSign5 c) : ℝ)))]
      have hmaps : ∀ c ∈ (Finset.univ : Finset (Fin 4 → Bool)),
          minusCount (evenSign5 c) ∈ ({0, 2, 4} : Finset ℕ) := fun c _ ↦ by
        have hev := even_minusCount_evenSign5 c
        have hle := minusCount_le (evenSign5 c)
        rcases hev with ⟨m, hm⟩
        simp only [Finset.mem_insert, Finset.mem_singleton]; omega
      rw [← Finset.sum_fiberwise_of_maps_to hmaps]
      obtain ⟨hc0, hc2, hc4⟩ := card_filter_minusCount_evenSign5
      have hfib : ∀ k ∈ ({0, 2, 4} : Finset ℕ),
          ∑ c ∈ Finset.univ.filter (fun c : Fin 4 → Bool ↦ minusCount (evenSign5 c) = k),
            φ (1 - 3 / 8 * (minusCount (evenSign5 c) : ℝ)) =
            ((Finset.univ.filter fun c : Fin 4 → Bool ↦ minusCount (evenSign5 c) = k).card : ℝ) *
              φ (1 - 3 / 8 * (k : ℝ)) := fun k _ ↦ by
        rw [Finset.sum_congr rfl fun c hc ↦ by rw [(Finset.mem_filter.mp hc).2], Finset.sum_const,
          nsmul_eq_mul]
      rw [Finset.sum_congr rfl hfib]
      simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
        OfNat.zero_ne_ofNat, Nat.reduceEqDiff, or_self, not_false_eq_true, hc0, hc2, hc4]
      norm_num; ring
    rw [hpole, hmid, hhex]; ring

/-- Every point of $\overline{\omega}_{27}$ forms exact dot-product set $\{1, 1/4, -1/2\}$ with
$\overline{\omega}_{27}$. -/
theorem dotProductSet_schlafli27 {x : EuclideanSphere 6} (hx : x ∈ schlafli27) :
    dotProductSet x schlafli27 = {1, 1 / 4, -(1 / 2)} := by
  classical
  ext c
  rw [← dotProductFreq_pos_iff, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton]
  have hfreq : (dotProductFreq x schlafli27 c : ℝ) =
      (if (1 : ℝ) = c then 1 else 0) + 16 * (if (1 / 4 : ℝ) = c then 1 else 0) +
        10 * (if (-(1 / 2) : ℝ) = c then 1 else 0) := by
    have hsum := sum_schlafli27_inner hx (fun t ↦ if t = c then (1 : ℝ) else 0)
    rw [dotProductFreq_def]
    simpa [Finset.sum_boole] using hsum
  constructor
  · intro hpos
    have hposR : (0 : ℝ) < (dotProductFreq x schlafli27 c : ℝ) := Nat.cast_pos.mpr hpos
    rw [hfreq] at hposR
    by_contra hne
    push Not at hne
    rcases hne with ⟨h1, h2, h3⟩
    simp only [Ne.symm h1, Ne.symm h2, Ne.symm h3, ↓reduceIte, mul_zero, add_zero,
      lt_self_iff_false] at hposR
  · rintro (rfl | rfl | rfl) <;>
    · refine (Nat.cast_pos (α := ℝ)).mp ?_
      rw [hfreq]; norm_num

/-- The off-diagonal dot products of $\overline{\omega}_{27}$ are $\{1/4, -1/2\}$. -/
theorem offDiagDotProducts_schlafli27 :
    offDiagDotProducts schlafli27 = {1 / 4, -(1 / 2)} := by
  ext t
  rw [mem_offDiagDotProducts, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨x, hx, y, hy, hxy, rfl⟩
    have hmem : ⟪(x : EuclideanSpace ℝ (Fin 6)), (y : EuclideanSpace ℝ (Fin 6))⟫_ℝ ∈
        dotProductSet x schlafli27 := mem_dotProductSet.mpr ⟨y, hy, rfl⟩
    rw [dotProductSet_schlafli27 hx, Finset.mem_insert, Finset.mem_insert,
      Finset.mem_singleton] at hmem
    exact hmem.resolve_left fun h1 ↦ hxy ((inner_eq_one_iff x y).mp h1)
  · rintro (rfl | rfl)
    · refine ⟨schlafliPole, mem_schlafli27.mpr (Or.inl rfl),
        schlafliHex (fun _ ↦ false), mem_schlafli27.mpr (Or.inr (Or.inr ⟨_, rfl⟩)), ?_,
        inner_schlafliPole_hex _⟩
      intro hEq
      have h1 := (inner_eq_one_iff _ _).mpr hEq
      rw [inner_schlafliPole_hex] at h1; norm_num at h1
    · refine ⟨schlafliPole, mem_schlafli27.mpr (Or.inl rfl),
        schlafliMid 0 false, mem_schlafli27.mpr (Or.inr (Or.inl ⟨0, false, rfl⟩)), ?_,
        inner_schlafliPole_mid 0 false⟩
      intro hEq
      have h1 := (inner_eq_one_iff _ _).mpr hEq
      rw [inner_schlafliPole_mid] at h1; norm_num at h1

/-- The Schläfli configuration $\overline{\omega}_{27}$ is a spherical $4$-design on $S^5$. -/
theorem isSphericalDesignSet_schlafli27 : IsSphericalDesignSet 4 schlafli27 := by
  have hne : schlafli27.Nonempty := ⟨schlafliPole, mem_schlafli27.mpr (Or.inl rfl)⟩
  rw [isSphericalDesignSet_iff_sum_gegenbauer_eq_zero (d := 5) (by omega) hne]
  intro k hk1 hk4
  refine Finset.sum_eq_zero fun x hx ↦ ?_
  rw [sum_schlafli27_inner hx (fun t ↦ (sphericalGegenbauerPoly ℝ (5 + 1) k).eval t)]
  have hcases : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
  rcases hcases with rfl | rfl | rfl | rfl
  · simp [sphericalGegenbauerPoly_one]; norm_num
  · simp [eval_sphericalGegenbauerPoly_two (d := 5) (by omega)]; norm_num
  · simp [eval_sphericalGegenbauerPoly_three (d := 5) (by omega)]; norm_num
  · simp [eval_sphericalGegenbauerPoly_four (d := 5) (by omega)]; norm_num

/-- The Schläfli configuration $\overline{\omega}_{27}$ is strongly $2$-sharp on $S^5$. -/
theorem isStronglySharpConfig_schlafli27 : IsStronglySharpConfig 2 schlafli27 := by
  rw [isStronglySharpConfig_iff, isSharpConfig_iff]
  refine ⟨⟨by omega, isSphericalDesignSet_schlafli27.mono (by omega), ?_⟩,
    isSphericalDesignSet_schlafli27⟩
  rw [offDiagDotProducts_schlafli27, Finset.card_pair (by norm_num)]

/-- The Schläfli configuration $\overline{\omega}_{27}$ is disjoint from its antipodal
configuration $-\overline{\omega}_{27}$. -/
theorem disjoint_schlafli27_antipodal : Disjoint schlafli27 (antipodalConfig schlafli27) :=
  disjoint_antipodalConfig_of_isStronglySharpConfig (d := 5) (by omega)
    isStronglySharpConfig_schlafli27

/-- **Table 4, Row 7 (existence of minima on $-\overline{\omega}_{27}$)**: for every potential
function $f$ differentiable up to order $2$ on $(0, 4)$ with concave $f'''$ on $(0, 4)$,
$p_f(\cdot, \overline{\omega}_{27})$ attains its absolute minimum over $S^5$ at every point of
$-\overline{\omega}_{27}$. -/
theorem sphericalPotential_le_schlafli27 {f : ℝ → EReal} (hf : IsPotentialFunction f)
    (hf_diff : ∀ k < 3,
      DifferentiableOn ℝ (iteratedDeriv k (fun u ↦ (f u).toReal)) (Ioo (0 : ℝ) 4))
    (hf_conc : ConcaveOn ℝ (Ioo (0 : ℝ) 4) (iteratedDeriv 3 (fun u ↦ (f u).toReal)))
    {y : EuclideanSphere 6} (hy : y ∈ antipodalConfig schlafli27) (x : EuclideanSphere 6) :
    sphericalPotential f schlafli27 y ≤ sphericalPotential f schlafli27 x :=
  sphericalPotential_le_of_isStronglySharpConfig (d := 5) (m := 2) (by omega) hf hf_diff hf_conc
    isStronglySharpConfig_schlafli27 hy x

/-- **Table 4, Row 7 (strict uniqueness)**: when $f'''$ is strictly concave on $(0, 4)$, a point
$z \in S^5$ attains `minPotential f schlafli27` iff $z \in -\overline{\omega}_{27}$. -/
theorem eq_minPotential_iff_mem_antipodal_schlafli27 {f : ℝ → EReal} (hf : IsPotentialFunction f)
    (hf_diff : ∀ k < 3,
      DifferentiableOn ℝ (iteratedDeriv k (fun u ↦ (f u).toReal)) (Ioo (0 : ℝ) 4))
    (hf_sconc : StrictConcaveOn ℝ (Ioo (0 : ℝ) 4) (iteratedDeriv 3 (fun u ↦ (f u).toReal)))
    (z : EuclideanSphere 6) :
    sphericalPotential f schlafli27 z = minPotential f schlafli27 ↔
      z ∈ antipodalConfig schlafli27 :=
  eq_minPotential_iff_mem_antipodalConfig_of_isStronglySharpConfig (d := 5) (m := 2) (by omega) hf
    hf_diff hf_sconc isStronglySharpConfig_schlafli27 z

/-- **Table 4, Row 7 (universal minima)**: every point of $-\overline{\omega}_{27}$ is a universal
minimum of $\overline{\omega}_{27}$ on $S^5$. -/
theorem isUniversalMinimum_schlafli27 {y : EuclideanSphere 6}
    (hy : y ∈ antipodalConfig schlafli27) : IsUniversalMinimum schlafli27 y :=
  isUniversalMinimum_of_isStronglySharpConfig (d := 5) (m := 2) (by omega)
    isStronglySharpConfig_schlafli27 hy

/-! ### 3. Symmetrized Schläfli Configuration $\overline{\omega}_{54}$ -/

/-- The $54$-point symmetrized Schläfli configuration
$\overline{\omega}_{54} = \overline{\omega}_{27} \cup (-\overline{\omega}_{27}) \subset S^5$. -/
def symmSchlafli54 : Finset (EuclideanSphere 6) := by
  classical
  exact schlafli27 ∪ antipodalConfig schlafli27

/-- Definitional unfolding of `symmSchlafli54`. -/
theorem symmSchlafli54_def :
    symmSchlafli54 = by
      classical
      exact schlafli27 ∪ antipodalConfig schlafli27 := by rfl

/-- The symmetrized Schläfli configuration $\overline{\omega}_{54}$ has cardinality $54$. -/
theorem card_symmSchlafli54 : symmSchlafli54.card = 54 := by
  classical
  rw [symmSchlafli54_def, Finset.card_union_of_disjoint disjoint_schlafli27_antipodal,
    card_antipodalConfig, card_schlafli27]

/-- The symmetrized Schläfli configuration $\overline{\omega}_{54}$ is centrally symmetric. -/
theorem antipodalConfig_symmSchlafli54 : antipodalConfig symmSchlafli54 = symmSchlafli54 := by
  classical
  ext x
  simp [symmSchlafli54_def, or_comm]

/-- The symmetrized Schläfli configuration $\overline{\omega}_{54}$ is a spherical $5$-design on
$S^5$. -/
theorem isSphericalDesignSet_symmSchlafli54 : IsSphericalDesignSet 5 symmSchlafli54 := by
  classical
  rw [symmSchlafli54_def]
  exact isSphericalDesignSet_schlafli27.union_antipodalConfig (k := 2)
    disjoint_schlafli27_antipodal

/-! ### 4. The $E_6$ Root System Configuration $\overline{\omega}_{72}$ -/

/-- One of the $40$ pair-supported roots in $\overline{\omega}_{72} \subset S^5$:
$\pm 1/\sqrt{2}$ in coordinates $i < j$ among the first five, and $0$ in the remaining four. -/
def e6Pair (i j : Fin 5) (hij : i < j) (s₁ s₂ : Bool) : EuclideanSphere 6 :=
  mkSphere6 (Fin.lastCases 0 fun k : Fin 5 ↦
      if k = i then signReal s₁ / Real.sqrt 2
      else if k = j then signReal s₂ / Real.sqrt 2 else 0) (by
    have hsum : ∑ k : Fin 5, (if k = i then signReal s₁ / Real.sqrt 2
        else if k = j then signReal s₂ / Real.sqrt 2 else 0) ^ 2 = 1 := by
      have hterm : ∀ k : Fin 5, (if k = i then signReal s₁ / Real.sqrt 2
          else if k = j then signReal s₂ / Real.sqrt 2 else 0) ^ 2 =
          (if k = i then (1 / 2 : ℝ) else 0) + (if k = j then (1 / 2 : ℝ) else 0) := fun k ↦ by
        by_cases hki : k = i
        · subst hki
          simp only [↓reduceIte, hij.ne, add_zero]
          rw [div_pow, signReal_sq, Real.sq_sqrt (by norm_num)]
        · by_cases hkj : k = j
          · subst hkj
            simp only [hki, ↓reduceIte, zero_add]
            rw [div_pow, signReal_sq, Real.sq_sqrt (by norm_num)]
          · simp [hki, hkj]
      simp [hterm, Finset.sum_add_distrib]; norm_num
    simp only [Fin.lastCases_castSucc, Fin.lastCases_last]
    rw [hsum]; norm_num)

/-- One of the $32$ half-integer roots in $\overline{\omega}_{72} \subset S^5$:
$(\pm 1/(2\sqrt{2}), \dots, \pm 1/(2\sqrt{2}), \pm\sqrt{3}/(2\sqrt{2}))$ with an odd number of
minus signs. -/
def e6Half (b : Fin 5 → Bool) : EuclideanSphere 6 :=
  mkSphere6 (Fin.lastCases (signReal (oddSign6 b 5) * Real.sqrt 3 / (2 * Real.sqrt 2))
      fun k : Fin 5 ↦ signReal (b k) / (2 * Real.sqrt 2)) (by
    have hterm : ∀ k : Fin 5, (signReal (b k) / (2 * Real.sqrt 2)) ^ 2 = 1 / 8 := fun k ↦ by
      rw [div_pow, signReal_sq, mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
    have hlast : (signReal (oddSign6 b 5) * Real.sqrt 3 / (2 * Real.sqrt 2)) ^ 2 = 3 / 8 := by
      rw [div_pow, mul_pow, mul_pow, signReal_sq, one_mul, Real.sq_sqrt (by norm_num),
        Real.sq_sqrt (by norm_num)]
      norm_num
    simp only [Fin.lastCases_castSucc, Fin.lastCases_last, hterm]
    rw [hlast]; simp; norm_num)

/-- The $72$-point normalized $E_6$ root system $\overline{\omega}_{72} \subset S^5$. -/
def e6Roots72 : Finset (EuclideanSphere 6) := by
  classical
  exact (Finset.univ.image fun p : {q : Fin 5 × Fin 5 // q.1 < q.2} × Bool × Bool ↦
      e6Pair p.1.1.1 p.1.1.2 p.1.2 p.2.1 p.2.2) ∪
    (Finset.univ.image e6Half)

/-- Definitional unfolding of `e6Roots72`. -/
theorem e6Roots72_def :
    e6Roots72 = by
      classical
      exact (Finset.univ.image fun p : {q : Fin 5 × Fin 5 // q.1 < q.2} × Bool × Bool ↦
          e6Pair p.1.1.1 p.1.1.2 p.1.2 p.2.1 p.2.2) ∪
        (Finset.univ.image e6Half) := by rfl

/-- Membership characterization for `e6Roots72`. -/
theorem mem_e6Roots72 {x : EuclideanSphere 6} :
    x ∈ e6Roots72 ↔
      (∃ (i j : Fin 5) (hij : i < j) (s₁ s₂ : Bool), x = e6Pair i j hij s₁ s₂) ∨
        (∃ b : Fin 5 → Bool, x = e6Half b) := by
  classical
  rw [e6Roots72_def, Finset.mem_union, Finset.mem_image, Finset.mem_image]
  constructor
  · rintro (⟨⟨⟨⟨i, j⟩, hij⟩, s₁, s₂⟩, _, rfl⟩ | ⟨b, _, rfl⟩)
    · exact Or.inl ⟨i, j, hij, s₁, s₂, rfl⟩
    · exact Or.inr ⟨b, rfl⟩
  · rintro (⟨i, j, hij, s₁, s₂, rfl⟩ | ⟨b, rfl⟩)
    · exact Or.inl ⟨⟨⟨(i, j), hij⟩, s₁, s₂⟩, Finset.mem_univ _, rfl⟩
    · exact Or.inr ⟨b, Finset.mem_univ _, rfl⟩

/-- Sixth coordinate of `e6Pair`. -/
theorem e6Pair_last (i j : Fin 5) (hij : i < j) (s₁ s₂ : Bool) :
    (e6Pair i j hij s₁ s₂ : EuclideanSpace ℝ (Fin 6)) 5 = 0 := by rfl

/-- First five coordinates of `e6Pair`. -/
theorem e6Pair_castSucc (i j : Fin 5) (hij : i < j) (s₁ s₂ : Bool) (k : Fin 5) :
    (e6Pair i j hij s₁ s₂ : EuclideanSpace ℝ (Fin 6)) k.castSucc =
      if k = i then signReal s₁ / Real.sqrt 2
      else if k = j then signReal s₂ / Real.sqrt 2 else 0 := by
  simp [e6Pair, mkSphere6]

/-- Sixth coordinate of `e6Half`. -/
theorem e6Half_last (b : Fin 5 → Bool) :
    (e6Half b : EuclideanSpace ℝ (Fin 6)) 5 =
      signReal (oddSign6 b 5) * Real.sqrt 3 / (2 * Real.sqrt 2) := by rfl

/-- First five coordinates of `e6Half`. -/
theorem e6Half_castSucc (b : Fin 5 → Bool) (k : Fin 5) :
    (e6Half b : EuclideanSpace ℝ (Fin 6)) k.castSucc = signReal (b k) / (2 * Real.sqrt 2) := by
  simp [e6Half, mkSphere6]

private lemma e6Pair_injective :
    Function.Injective (fun p : {q : Fin 5 × Fin 5 // q.1 < q.2} × Bool × Bool ↦
      e6Pair p.1.1.1 p.1.1.2 p.1.2 p.2.1 p.2.2) := by
  rintro ⟨⟨⟨i₁, j₁⟩, hij₁⟩, s₁, t₁⟩ ⟨⟨⟨i₂, j₂⟩, hij₂⟩, s₂, t₂⟩ h
  have hsqrt2 : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hcoord : ∀ k : Fin 5,
      (if k = i₁ then signReal s₁ / Real.sqrt 2
        else if k = j₁ then signReal t₁ / Real.sqrt 2 else 0) =
      (if k = i₂ then signReal s₂ / Real.sqrt 2
        else if k = j₂ then signReal t₂ / Real.sqrt 2 else 0) := fun k ↦ by
    have hk := congrArg (fun z : EuclideanSphere 6 ↦ (z : EuclideanSpace ℝ (Fin 6)) k.castSucc) h
    simpa only [e6Pair_castSucc] using hk
  have hmem : ∀ k : Fin 5, (k = i₁ ∨ k = j₁) ↔ (k = i₂ ∨ k = j₂) := fun k ↦ by
    have hk := hcoord k
    constructor
    · rintro (rfl | rfl)
      · by_contra hne; push Not at hne
        simp only [↓reduceIte, hne.1, hne.2] at hk
        exact (div_ne_zero (signReal_ne_zero s₁) hsqrt2.ne') hk
      · by_contra hne; push Not at hne
        simp only [hij₁.ne', ↓reduceIte, hne.1, hne.2] at hk
        exact (div_ne_zero (signReal_ne_zero t₁) hsqrt2.ne') hk
    · rintro (rfl | rfl)
      · by_contra hne; push Not at hne
        simp only [hne.1, hne.2, ↓reduceIte] at hk
        exact (div_ne_zero (signReal_ne_zero s₂) hsqrt2.ne') hk.symm
      · by_contra hne; push Not at hne
        simp only [hne.1, hne.2, hij₂.ne', ↓reduceIte] at hk
        exact (div_ne_zero (signReal_ne_zero t₂) hsqrt2.ne') hk.symm
  have hi_eq : i₁ = i₂ := by
    rcases (hmem i₁).mp (Or.inl rfl) with h1 | h1
    · exact h1
    · rcases (hmem i₂).mpr (Or.inl rfl) with h2 | h2
      · exact h2.symm
      · exfalso; subst h1 h2; exact lt_asymm hij₁ hij₂
  subst hi_eq
  have hj_eq : j₁ = j₂ := ((hmem j₁).mp (Or.inr rfl)).resolve_left hij₁.ne'
  subst hj_eq
  have hs_eq : s₁ = s₂ := by
    have hi := hcoord i₁
    simp only [↓reduceIte] at hi
    cases s₁ <;> cases s₂ <;> first
      | rfl
      | (simp only [signReal_def, ↓reduceIte, Bool.false_eq_true] at hi
         field_simp [hsqrt2.ne'] at hi; norm_num at hi)
  have ht_eq : t₁ = t₂ := by
    have hj := hcoord j₁
    simp only [hij₁.ne', ↓reduceIte] at hj
    cases t₁ <;> cases t₂ <;> first
      | rfl
      | (simp only [signReal_def, ↓reduceIte, Bool.false_eq_true] at hj
         field_simp [hsqrt2.ne'] at hj; norm_num at hj)
  subst hs_eq ht_eq
  rfl

private lemma e6Half_injective : Function.Injective e6Half := by
  intro a b hab
  funext k
  have hk := congrArg (fun z : EuclideanSphere 6 ↦ (z : EuclideanSpace ℝ (Fin 6)) k.castSucc) hab
  simp only [e6Half_castSucc] at hk
  have hsqrt2 : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  cases ha : a k <;> cases hb : b k <;> first
    | rfl
    | (simp only [ha, hb, signReal_def, ↓reduceIte, Bool.false_eq_true] at hk
       field_simp [hsqrt2.ne'] at hk; norm_num at hk)

private lemma e6_blocks_disjoint :
    Disjoint (Finset.univ.image fun p : {q : Fin 5 × Fin 5 // q.1 < q.2} × Bool × Bool ↦
        e6Pair p.1.1.1 p.1.1.2 p.1.2 p.2.1 p.2.2)
      (Finset.univ.image e6Half) := by
  classical
  refine Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦ ?_
  obtain ⟨⟨⟨⟨i, j⟩, hij⟩, s₁, s₂⟩, _, rfl⟩ := Finset.mem_image.mp hx₁
  obtain ⟨b, _, hEq⟩ := Finset.mem_image.mp hx₂
  have h5 := congrArg (fun z : EuclideanSphere 6 ↦ (z : EuclideanSpace ℝ (Fin 6)) 5) hEq
  simp only [e6Half_last, e6Pair_last] at h5
  have hpos : Real.sqrt 3 / (2 * Real.sqrt 2) ≠ 0 := by positivity
  have hzero : signReal (oddSign6 b 5) * (Real.sqrt 3 / (2 * Real.sqrt 2)) = 0 := by
    rw [← mul_div_assoc]; exact h5
  exact mul_ne_zero (signReal_ne_zero _) hpos hzero

private lemma card_lt_fin5 : Fintype.card {q : Fin 5 × Fin 5 // q.1 < q.2} = 10 := by decide

/-- The normalized $E_6$ root system $\overline{\omega}_{72}$ has cardinality $72$. -/
theorem card_e6Roots72 : e6Roots72.card = 72 := by
  classical
  rw [e6Roots72_def, Finset.card_union_of_disjoint e6_blocks_disjoint,
    Finset.card_image_of_injective _ e6Pair_injective,
    Finset.card_image_of_injective _ e6Half_injective]
  simp [card_lt_fin5]

/-- The normalized $E_6$ root system $\overline{\omega}_{72}$ is centrally symmetric. -/
theorem antipodalConfig_e6Roots72 : antipodalConfig e6Roots72 = e6Roots72 := by
  have hneg_mem : ∀ x ∈ e6Roots72, antipodalPoint x ∈ e6Roots72 := by
    intro x hx
    rcases mem_e6Roots72.mp hx with ⟨i, j, hij, s₁, s₂, rfl⟩ | ⟨b, rfl⟩
    · refine mem_e6Roots72.mpr (Or.inl ⟨i, j, hij, !s₁, !s₂, ?_⟩)
      refine ext_sphere6 (fun k ↦ ?_) (by simp [e6Pair_last])
      simp only [coe_antipodalPoint, PiLp.neg_apply, e6Pair_castSucc, signReal_not]
      split_ifs <;> ring
    · refine mem_e6Roots72.mpr (Or.inr ⟨fun k ↦ !(b k), ?_⟩)
      have hlast_not : oddSign6 (fun k ↦ !(b k)) 5 = !(oddSign6 b 5) := by
        have hsum := minusCount_not b
        change decide (Even (minusCount fun k ↦ !(b k))) = !(decide (Even (minusCount b)))
        by_cases h : Even (minusCount b)
        · rcases h with ⟨m, hm⟩
          have hne : ¬ Even (minusCount fun k ↦ !(b k)) := by rw [Nat.even_iff]; omega
          simp [hne, Nat.even_iff, show minusCount b % 2 = 0 by omega]
        · rcases Nat.not_even_iff_odd.mp h with ⟨m, hm⟩
          have hev : Even (minusCount fun k ↦ !(b k)) := by rw [Nat.even_iff]; omega
          simp [h, hev]
      refine ext_sphere6 (fun k ↦ ?_) ?_
      · simp only [coe_antipodalPoint, PiLp.neg_apply, e6Half_castSucc, signReal_not]; ring
      · simp only [coe_antipodalPoint, PiLp.neg_apply, e6Half_last, hlast_not, signReal_not]; ring
  ext x
  rw [mem_antipodalConfig]
  exact ⟨fun hx ↦ by simpa using hneg_mem _ hx, fun hx ↦ hneg_mem _ hx⟩

/-- Inner product of a point on $S^5$ with a pair-supported $E_6$ root. -/
theorem inner_e6Pair (x : EuclideanSphere 6) (i j : Fin 5) (hij : i < j) (s₁ s₂ : Bool) :
    ⟪(x : EuclideanSpace ℝ (Fin 6)),
      (e6Pair i j hij s₁ s₂ : EuclideanSpace ℝ (Fin 6))⟫_ℝ =
      (signReal s₁ * (x : EuclideanSpace ℝ (Fin 6)) i.castSucc +
        signReal s₂ * (x : EuclideanSpace ℝ (Fin 6)) j.castSucc) / Real.sqrt 2 := by
  rw [inner_fin6, e6Pair_last, mul_zero, add_zero]
  have hterm : ∀ k : Fin 5, (x : EuclideanSpace ℝ (Fin 6)) k.castSucc *
      (e6Pair i j hij s₁ s₂ : EuclideanSpace ℝ (Fin 6)) k.castSucc =
      (if k = i then signReal s₁ * (x : EuclideanSpace ℝ (Fin 6)) i.castSucc / Real.sqrt 2
        else 0) +
      (if k = j then signReal s₂ * (x : EuclideanSpace ℝ (Fin 6)) j.castSucc / Real.sqrt 2
        else 0) := fun k ↦ by
    rw [e6Pair_castSucc]
    by_cases hki : k = i
    · subst hki; simp [hij.ne]; ring
    · by_cases hkj : k = j
      · subst hkj; simp [hki]; ring
      · simp [hki, hkj]
  simp_rw [hterm, Finset.sum_add_distrib]
  simp [add_div]

/-- Inner product of a point on $S^5$ with a half-integer $E_6$ root. -/
theorem inner_e6Half (x : EuclideanSphere 6) (b : Fin 5 → Bool) :
    ⟪(x : EuclideanSpace ℝ (Fin 6)), (e6Half b : EuclideanSpace ℝ (Fin 6))⟫_ℝ =
      (∑ i : Fin 5, signReal (b i) * ((x : EuclideanSpace ℝ (Fin 6)) i.castSucc /
          (2 * Real.sqrt 2))) +
        signReal (oddSign6 b 5) * (Real.sqrt 3 * (x : EuclideanSpace ℝ (Fin 6)) 5 /
          (2 * Real.sqrt 2)) := by
  rw [inner_fin6, e6Half_last]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ ↦ ?_) (by ring)
  rw [e6Half_castSucc]; ring

/-- Decomposition of a sum over $\overline{\omega}_{72}$ into its $40$ pair-supported roots and
$32$ half-integer roots. -/
theorem sum_e6Roots72 {β : Type*} [AddCommMonoid β] (g : EuclideanSphere 6 → β) :
    ∑ y ∈ e6Roots72, g y =
      (∑ p : {q : Fin 5 × Fin 5 // q.1 < q.2}, ∑ s₁ : Bool, ∑ s₂ : Bool,
          g (e6Pair p.1.1 p.1.2 p.2 s₁ s₂)) +
        ∑ b : Fin 5 → Bool, g (e6Half b) := by
  classical
  rw [e6Roots72_def, Finset.sum_union e6_blocks_disjoint,
    Finset.sum_image (fun _ _ _ _ h ↦ e6Pair_injective h),
    Finset.sum_image (fun _ _ _ _ h ↦ e6Half_injective h),
    Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]

end Papers.arxiv_2212_04594

end
