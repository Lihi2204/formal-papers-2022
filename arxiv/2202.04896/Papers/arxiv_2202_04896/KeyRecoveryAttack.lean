module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gora Adj, Jesús-Javier Chi-Domínguez,
   Víctor Mateu, Francisco Rodríguez-Henríquez, "Faulty isogenies: a new kind of leakage",
   arXiv:2202.04896, https://arxiv.org/abs/2202.04896. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fin.Basic
public import Mathlib.Data.Rat.Defs
public import Papers.arxiv_2202_04896.Backtracking
public import Papers.arxiv_2202_04896.Montgomery3Isogeny
public import Papers.arxiv_2202_04896.ProjectiveInvariant
public import Papers.arxiv_2202_04896.Table1Recovery
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Dual.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Key-Recovery Attack (Algorithm 2), Query Complexity, and Worked SIDH Instance

This module formalizes Section 3.4 (`subsec:attack3`, `alg:attack3`), wires the full geometric
pipeline from Lemma 1 (`ProjectiveInvariant`), Montgomery 3-isogenies and Table 1
(`Montgomery3Isogeny`, `Table1Recovery`), and dual-isogeny backtracking (`Backtracking`,
`Countermeasures`) into end-to-end key recovery (`attackFullKey_geometric_correct`,
`attackFullKey_sidh_prime`), and proves the naive-countermeasure backtracking attack
(`naiveCountermeasure_backtrack_correct`) and concrete `p = 11` witness
(`sidh_p11_concrete_instance`).

## Main declarations

* `radix3Prefix`: the $i$-trit radix-3 prefix $\sum_{j=0}^{i-1} s_j 3^j$ of a
  secret key `sk₃`.
* `radix3Trit`: the $i$-th radix-3 digit $s_i = (\mathrm{sk}_3 / 3^i) \bmod 3$
  in `Fin 3`.
* `radix3_split`: exact decomposition
  $\mathrm{sk}_3 = \mathrm{radix3Prefix}\;\mathrm{sk}_3\;i +
  s_i \cdot 3^i + 3^{i+1} \cdot (\mathrm{sk}_3 / 3^{i+1})$.
* `attackStep`, `attackLoop`, `attackLoop_correct`, `attackFinalBruteForce`,
  `attackFullKey`, `attackFullKey_correct`: Algorithm 2 (`alg:attack3`) iterative key recovery.
* `attackFullKey_geometric_correct`, `attackFullKey_sidh_prime`: end-to-end geometric wiring
  connecting dual-isogeny backtracking (`backtrack_quotient_isomorphic_to_start`), Equation (3)
  (`step_kernel_eq_first`/`second`), order-3 basis Table 1 classification
  (`existsUnique_table1Row_of_orderThreeBasis`), codomain base-field criterion
  (`isBaseField_xisog3Coeff_iff_of_A_eq_six`), and projective real-part zeroing preservation
  (`projCoeffToAffine_realPart_eq_iff`) directly to `attackFullKey = sk₃`.
* `attackLoopQueryCount_bounds`, `attackLoop_expected_queries`, `sike_expected_queries`:
  query complexity bounds $[k, 2k]$, expected $\frac{5}{3} k$ (SIDH), and $\frac{8}{3} k$ (SIKE).
* `naiveCountermeasureRecover`, `naiveCountermeasureRecover_correct`,
  `naiveCountermeasure_average_queries`, `naiveCountermeasure_backtrack_correct`:
  fault-free attack against the naive $\mathbb{F}_p$-rejection countermeasure connected to
  `isBaseField_xisog3Coeff_iff_of_A_eq_six`, `naiveCountermeasureRecover`, and Table 1 recovery.
* `sidh_p11_concrete_instance`: concrete worked instance on `E : y² = x³ + 6x² + x` over
  `𝔽₁₁² = QuadExt (ZMod 11)`.

## Source correspondence

* `analysis.tex` (`subsec:attack3`, `alg:attack3`): `attackLoop`, `attackLoop_correct`,
  `attackFullKey`, `attackFullKey_correct`, `attackFullKey_geometric_correct`,
  `attackFullKey_sidh_prime`, `attackLoopQueryCount_bounds`, `attackLoop_expected_queries`.
* `experiments.tex` (Section 4, Implications to SIKE): `sike_expected_queries`.
* `experiments.tex` (Section 4, Naive countermeasure attack):
  `naiveCountermeasureRecover`, `naiveCountermeasureRecover_correct`,
  `naiveCountermeasure_average_queries`, `naiveCountermeasure_backtrack_correct`.
-/

public section

namespace Papers.arxiv_2202_04896

open WeierstrassCurve TauCeti TauCeti.Isogeny TauCeti.Montgomery QuadraticAlgebra

/-! ### Radix-3 decomposition of Bob's secret key -/

section Radix3

/-- The `i`-th radix-3 digit (trit) of `sk : ℕ`, as an element of `Fin 3`. -/
def radix3Trit (sk i : ℕ) : Fin 3 :=
  ⟨(sk / 3 ^ i) % 3, Nat.mod_lt _ (by norm_num)⟩

/-- Unfolding lemma for `(radix3Trit sk i).val`. -/
@[simp, grind =]
theorem val_radix3Trit (sk i : ℕ) : (radix3Trit sk i).val = (sk / 3 ^ i) % 3 := by
  rfl

/-- The `i`-trit radix-3 prefix `∑_{j = 0}^{i - 1} s_j 3^j` of `sk`, equal to `sk % 3^i`. -/
def radix3Prefix (sk i : ℕ) : ℕ :=
  sk % 3 ^ i

/-- Unfolding lemma for `radix3Prefix`. -/
theorem radix3Prefix_def (sk i : ℕ) : radix3Prefix sk i = sk % 3 ^ i := by
  rfl

@[simp]
theorem radix3Prefix_zero (sk : ℕ) : radix3Prefix sk 0 = 0 := by
  rw [radix3Prefix_def, pow_zero, Nat.mod_one]

/-- Advancing the radix-3 prefix by one trit:
`radix3Prefix sk (i + 1) = radix3Prefix sk i + (radix3Trit sk i).val * 3^i`. -/
theorem radix3Prefix_succ (sk i : ℕ) :
    radix3Prefix sk (i + 1) = radix3Prefix sk i + (radix3Trit sk i).val * 3 ^ i := by
  rw [radix3Prefix_def, radix3Prefix_def, val_radix3Trit, pow_succ, mul_comm (3 ^ i) 3]
  have hdm : 3 ^ i * (sk % (3 * 3 ^ i) / 3 ^ i) + sk % (3 * 3 ^ i) % 3 ^ i =
      sk % (3 * 3 ^ i) := Nat.div_add_mod _ (3 ^ i)
  have hmod : sk % (3 * 3 ^ i) % 3 ^ i = sk % 3 ^ i :=
    Nat.mod_mod_of_dvd sk (dvd_mul_left (3 ^ i) 3)
  have hdiv : sk % (3 * 3 ^ i) / 3 ^ i = (sk / 3 ^ i) % 3 := by
    rw [mul_comm 3 (3 ^ i), Nat.mod_mul_right_div_self]
  rw [hmod, hdiv] at hdm
  linarith

/-- The radix-3 prefix equals the explicit finite sum `∑ j ∈ Finset.range i, s_j * 3^j`. -/
theorem radix3Prefix_eq_sum (sk i : ℕ) :
    radix3Prefix sk i = ∑ j ∈ Finset.range i, (radix3Trit sk j).val * 3 ^ j := by
  induction i with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ← ih, radix3Prefix_succ]

/-- **Exact radix-3 split at step `i`** (matching `analysis.tex`, line 344 and `main:lemma`):
`sk = radix3Prefix sk i + (radix3Trit sk i).val * 3^i + 3^(i + 1) * (sk / 3^(i + 1))`. -/
theorem radix3_split (sk i : ℕ) :
    sk = radix3Prefix sk i + (radix3Trit sk i).val * 3 ^ i +
      3 ^ (i + 1) * (sk / 3 ^ (i + 1)) := by
  rw [← radix3Prefix_succ, radix3Prefix_def, add_comm (sk % 3 ^ (i + 1))]
  exact (Nat.div_add_mod sk (3 ^ (i + 1))).symm

/-- For `sk < 3^{e_3}`, the full `e_3`-trit prefix equals `sk`. -/
theorem radix3Prefix_eq_self {sk e₃ : ℕ} (hsk : sk < 3 ^ e₃) :
    radix3Prefix sk e₃ = sk := by
  rw [radix3Prefix_def]
  exact Nat.mod_eq_of_lt hsk

end Radix3

/-! ### Algorithm 2 (`alg:attack3`): Iterative Key Recovery & Query Complexity -/

section Algorithm2

/-- One iteration of Algorithm 2 (`alg:attack3`, lines 3–22): given the current prefix `sk`,
step index `i`, the Table 1 configuration `row` of the backtracked order-3 basis
`(P_3, Q_3)` on `E : y² = x³ + 6x² + x`, and the fault-oracle responses `(b, b')` for the
first and (if needed) second forged public keys, returns the updated prefix `sk + s_i * 3^i`. -/
def attackStep (sk i : ℕ) (row : Table1Row) (b b' : Bool) : ℕ :=
  sk + (recoverTrit row b b').val * 3 ^ i

/-- Unfolding lemma for `attackStep`. -/
theorem attackStep_def (sk i : ℕ) (row : Table1Row) (b b' : Bool) :
    attackStep sk i row b b' = sk + (recoverTrit row b b').val * 3 ^ i := by
  rfl

/-- The `for`-loop of Algorithm 2 (`alg:attack3`, lines 1–23), running `k` iterations
`i = 0, ..., k - 1` given the Table 1 configurations `rows : ℕ → Table1Row` and the two
oracle response streams `oracle1 oracle2 : ℕ → ℕ → Bool` (taking `(current_sk, i)`). -/
def attackLoop (rows : ℕ → Table1Row) (oracle1 oracle2 : ℕ → ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | i + 1 =>
    let sk := attackLoop rows oracle1 oracle2 i
    attackStep sk i (rows i) (oracle1 sk i) (oracle2 sk i)

@[simp]
theorem attackLoop_zero (rows : ℕ → Table1Row) (oracle1 oracle2 : ℕ → ℕ → Bool) :
    attackLoop rows oracle1 oracle2 0 = 0 := by
  rfl

@[simp]
theorem attackLoop_succ (rows : ℕ → Table1Row) (oracle1 oracle2 : ℕ → ℕ → Bool) (i : ℕ) :
    attackLoop rows oracle1 oracle2 (i + 1) =
      attackStep (attackLoop rows oracle1 oracle2 i) i (rows i)
        (oracle1 (attackLoop rows oracle1 oracle2 i) i)
        (oracle2 (attackLoop rows oracle1 oracle2 i) i) := by
  rfl

/-- **Loop invariant and correctness of Algorithm 2 (`alg:attack3`, lines 1–23)**:
whenever the fault oracle on step `i` with the true prefix `radix3Prefix sk₃ i` matches
Table 1 (`rows i`) for the true `i`-th trit `radix3Trit sk₃ i` (which holds by Lemma 1,
Lemma 2, Equation (3), and `isBaseField_xisog3Coeff_iff_of_A_eq_six`), `attackLoop` recovers
`radix3Prefix sk₃ k = sk₃ % 3^k` after `k` iterations. -/
theorem attackLoop_correct (sk₃ : ℕ) (rows : ℕ → Table1Row)
    (oracle1 oracle2 : ℕ → ℕ → Bool) (k : ℕ)
    (hO1 : ∀ i < k, oracle1 (radix3Prefix sk₃ i) i = (rows i).firstQuery (radix3Trit sk₃ i))
    (hO2 : ∀ i < k, oracle2 (radix3Prefix sk₃ i) i = (rows i).secondQuery (radix3Trit sk₃ i)) :
    attackLoop rows oracle1 oracle2 k = radix3Prefix sk₃ k := by
  induction k with
  | zero => simp
  | succ m ih =>
    have hprev : attackLoop rows oracle1 oracle2 m = radix3Prefix sk₃ m :=
      ih (fun i hi ↦ hO1 i (Nat.lt_succ_of_lt hi)) (fun i hi ↦ hO2 i (Nat.lt_succ_of_lt hi))
    rw [attackLoop_succ, hprev, attackStep_def,
      hO1 m (Nat.lt_succ_self m), hO2 m (Nat.lt_succ_self m),
      recoverTrit_correct, radix3Prefix_succ]

/-- Final brute-force step of Algorithm 2 (`alg:attack3`, lines 24–25): given the recovered
`(e₃ - 1)`-trit prefix `sk` and a target-curve match predicate `matchesTarget : ℕ → Bool`
(testing whether `E / ⟨P + [cand] Q⟩ = Ẽ`), tests `s ∈ {0, 1, 2}` and returns
`sk + s * 3^{e₃ - 1}`. -/
def attackFinalBruteForce (sk e₃ : ℕ) (matchesTarget : ℕ → Bool) : ℕ :=
  if matchesTarget (sk + 0 * 3 ^ (e₃ - 1)) then
    sk + 0 * 3 ^ (e₃ - 1)
  else if matchesTarget (sk + 1 * 3 ^ (e₃ - 1)) then
    sk + 1 * 3 ^ (e₃ - 1)
  else
    sk + 2 * 3 ^ (e₃ - 1)

/-- Full Algorithm 2 (`alg:attack3`): executes `e₃ - 1` fault-injection iterations followed by
the 3-way brute-force search for the final trit `s_{e₃ - 1}`. -/
def attackFullKey (e₃ : ℕ) (rows : ℕ → Table1Row) (oracle1 oracle2 : ℕ → ℕ → Bool)
    (matchesTarget : ℕ → Bool) : ℕ :=
  attackFinalBruteForce (attackLoop rows oracle1 oracle2 (e₃ - 1)) e₃ matchesTarget

/-- **End-to-end correctness of Algorithm 2 (`alg:attack3`)**:
for any exponent `e₃ ≥ 1` and secret key `sk₃ < 3^{e₃}`, if the fault oracle answers
faithfully according to Table 1 on steps `0 ≤ i < e₃ - 1` and `matchesTarget` uniquely
identifies `sk₃` among the three candidates `{sk + t * 3^{e₃ - 1} | t ∈ {0, 1, 2}}`, then
`attackFullKey` recovers `sk₃` exactly. -/
theorem attackFullKey_correct {e₃ sk₃ : ℕ} (he : 1 ≤ e₃) (hsk : sk₃ < 3 ^ e₃)
    (rows : ℕ → Table1Row) (oracle1 oracle2 : ℕ → ℕ → Bool)
    (matchesTarget : ℕ → Bool)
    (hO1 : ∀ i < e₃ - 1, oracle1 (radix3Prefix sk₃ i) i = (rows i).firstQuery (radix3Trit sk₃ i))
    (hO2 : ∀ i < e₃ - 1, oracle2 (radix3Prefix sk₃ i) i = (rows i).secondQuery (radix3Trit sk₃ i))
    (hTarget : ∀ t : Fin 3,
      matchesTarget (radix3Prefix sk₃ (e₃ - 1) + t.val * 3 ^ (e₃ - 1)) =
        decide (t = radix3Trit sk₃ (e₃ - 1))) :
    attackFullKey e₃ rows oracle1 oracle2 matchesTarget = sk₃ := by
  rw [attackFullKey, attackLoop_correct sk₃ rows oracle1 oracle2 (e₃ - 1) hO1 hO2,
    attackFinalBruteForce]
  have hfull : radix3Prefix sk₃ (e₃ - 1) + (radix3Trit sk₃ (e₃ - 1)).val * 3 ^ (e₃ - 1) = sk₃ := by
    rw [← radix3Prefix_succ, Nat.sub_add_cancel he, radix3Prefix_eq_self hsk]
  have h0 := hTarget 0
  have h1 := hTarget 1
  simp only [Fin.val_zero, Fin.val_one] at h0 h1
  rw [h0, h1]
  have hv_lt : (radix3Trit sk₃ (e₃ - 1)).val < 3 := (radix3Trit sk₃ (e₃ - 1)).isLt
  interval_cases hval : (radix3Trit sk₃ (e₃ - 1)).val
  · have htrit0 : (0 : Fin 3) = radix3Trit sk₃ (e₃ - 1) := Fin.ext hval.symm
    simp only [htrit0, decide_true, ↓reduceIte]
    simpa [hval] using hfull
  · have htrit1 : (1 : Fin 3) = radix3Trit sk₃ (e₃ - 1) := Fin.ext hval.symm
    have h0ne : (0 : Fin 3) ≠ radix3Trit sk₃ (e₃ - 1) := by
      rw [← htrit1]; decide
    simp only [h0ne, htrit1, decide_false, decide_true, Bool.false_eq_true, ↓reduceIte]
    simpa [hval] using hfull
  · have htrit2 : (2 : Fin 3) = radix3Trit sk₃ (e₃ - 1) := Fin.ext hval.symm
    have h0ne : (0 : Fin 3) ≠ radix3Trit sk₃ (e₃ - 1) := by
      rw [← htrit2]; decide
    have h1ne : (1 : Fin 3) ≠ radix3Trit sk₃ (e₃ - 1) := by
      rw [← htrit2]; decide
    simp only [h0ne, h1ne, decide_false, Bool.false_eq_true, ↓reduceIte]
    simpa [hval] using hfull

/-! ### End-to-End Geometric Key Recovery Wiring Sections 3.1, 3.2, 3.3, and 3.4 -/

/-- **Complete geometric key-recovery theorem (`analysis.tex` §§3.1–3.4)**:
on the SIDH starting curve `E = model (algebraMap 6) 1` over `QuadExt K` (for any field `K`
satisfying `-1` non-square, `2, 3, 7 ≠ 0`, `IsSquare 3`, and `∀ a, IsSquare a ∨ IsSquare (-a)`),
given a `3^{e₃}`-torsion basis `(P, Q)` of `E` and secret key `sk₃ < 3^{e₃}`, suppose at each
step `i < e₃ - 1`:
1. `φ i : E → Eᵢ` is the `3^i`-isogeny with kernel `⟨[3^{e₃ - i}](P + [radix3Prefix sk₃ i] Q)⟩`,
2. `T i ∈ Eᵢ` has exact order `3^{e₃}` with `[3^{e₃ - 1}](T i) ≠ ± [3^{e₃ - 1}](φ i)(Q)`
   (Condition 1 of Section 3.3), producing forged public keys `(P', Q')` and `(P'', Q')`,
3. `(a₁ i + ib₁ i : c₁ i + id₁ i)` (`a₁ i ≠ c₁ i`) and `(a₂ i + ib₂ i : c₂ i + id₂ i)`
   (`a₂ i ≠ c₂ i`) are projective representations of the `(i+1)`-th Montgomery codomain
   `xisog3Coeff 6 (xCoord K)` generated by Bob's kernel points at step `i`,
   where the fault oracle returns `decide (zeroImag preserves projCoeffToAffine)`.

Then by Lemma 2 (`backtrack_quotient_isomorphic_to_start`), Equation (3) (`step_kernel_eq_first`/
`second`), Table 1 classification (`existsUnique_table1Row_of_orderThreeBasis`), codomain
base-field criterion (`isBaseField_xisog3Coeff_iff_of_A_eq_six`), and Lemma 1
(`projCoeffToAffine_realPart_eq_iff`):
* at each step `i < e₃ - 1`, both forged keys backtrack through `Eᵢ / K₁ ≅ E` with `(P₃, Q₃)`
  forming a genuine `E[3]`-basis, Bob's `(i+1)`-th kernel generators on `E` equal
  `P₃ + [s_i] Q₃` and `(P₃ + Q₃) + [s_i] Q₃`, and `(P₃, Q₃)` determines a unique `Table1Row`;
* for **every** `rows : ℕ → Table1Row` matching `(P₃, Q₃)` at each step `i < e₃ - 1`,
  `attackFullKey e₃ rows oracle1 oracle2 matchesTarget = sk₃`. -/
theorem attackFullKey_geometric_correct
    {K : Type*} [Field K] [DecidableEq K]
    (h3 : (3 : K) ≠ 0) (h7 : (7 : K) ≠ 0)
    (h3sq : IsSquare (3 : K)) (hor : ∀ a : K, IsSquare a ∨ IsSquare (-a))
    [Fact (¬ IsSquare (-1 : K))]
    [(model (algebraMap K (QuadExt K) 6) 1).IsElliptic]
    {e₃ sk₃ : ℕ} (he : 1 ≤ e₃) (hsk : sk₃ < 3 ^ e₃)
    {P Q : (model (algebraMap K (QuadExt K) 6) 1).toAffine.Point}
    (hP_ord : addOrderOf P = 3 ^ e₃) (hQ_ord : addOrderOf Q = 3 ^ e₃)
    (hdisj : ∀ a b : ℕ, a • P + b • Q = 0 → 3 ^ e₃ ∣ a ∧ 3 ^ e₃ ∣ b)
    (Eᵢ : ∀ i : ℕ, i < e₃ - 1 → WeierstrassCurve.Affine (QuadExt K))
    (hEllᵢ : ∀ i (hi : i < e₃ - 1), (Eᵢ i hi).IsElliptic)
    (φ : ∀ i (hi : i < e₃ - 1),
      Isogeny (model (algebraMap K (QuadExt K) 6) 1).toAffine (Eᵢ i hi))
    (hdeg : ∀ i (hi : i < e₃ - 1), (φ i hi).degree = 3 ^ i)
    (hker : ∀ i (hi : i < e₃ - 1),
      (Hom.ofIsogeny (φ i hi)).pointMapHom.ker =
        AddSubgroup.zmultiples ((3 ^ (e₃ - i)) • (P + radix3Prefix sk₃ i • Q)))
    (T : ∀ i (hi : i < e₃ - 1), (Eᵢ i hi).Point)
    (hT_ord : ∀ i (hi : i < e₃ - 1), addOrderOf (T i hi) = 3 ^ e₃)
    (hT_indep : ∀ i (hi : i < e₃ - 1),
      ((3 ^ (e₃ - 1)) • T i hi : (Eᵢ i hi).Point) ≠
        (3 ^ (e₃ - 1)) • (Hom.ofIsogeny (φ i hi)).pointMap Q ∧
      ((3 ^ (e₃ - 1)) • T i hi : (Eᵢ i hi).Point) ≠
        -((3 ^ (e₃ - 1)) • (Hom.ofIsogeny (φ i hi)).pointMap Q))
    (a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : ℕ → ℕ → K)
    (hac₁ : ∀ i < e₃ - 1, ∀ sk, a₁ sk i ≠ c₁ sk i)
    (hac₂ : ∀ i < e₃ - 1, ∀ sk, a₂ sk i ≠ c₂ sk i)
    (hproj₁ : ∀ i (hi : i < e₃ - 1),
      let P' := forgedPointP ((Hom.ofIsogeny (φ i hi)).pointMap Q) (T i hi) (radix3Prefix sk₃ i)
      let Q' := forgedPointQ (T i hi)
      let K1 := (3 ^ (e₃ - 1 - i)) • (Hom.ofIsogeny (φ i hi).dual).pointMap (P' + sk₃ • Q')
      projCoeffToAffine (⟨a₁ (radix3Prefix sk₃ i) i, b₁ (radix3Prefix sk₃ i) i⟩ : QuadExt K)
          ⟨c₁ (radix3Prefix sk₃ i) i, d₁ (radix3Prefix sk₃ i) i⟩ =
        xisog3Coeff (algebraMap K (QuadExt K) 6) (Affine.Point.xCoord K1))
    (hproj₂ : ∀ i (hi : i < e₃ - 1),
      let P'' :=
        forgedPointPAlt ((Hom.ofIsogeny (φ i hi)).pointMap Q) (T i hi) (radix3Prefix sk₃ i) i
      let Q' := forgedPointQ (T i hi)
      let K2 := (3 ^ (e₃ - 1 - i)) • (Hom.ofIsogeny (φ i hi).dual).pointMap (P'' + sk₃ • Q')
      projCoeffToAffine (⟨a₂ (radix3Prefix sk₃ i) i, b₂ (radix3Prefix sk₃ i) i⟩ : QuadExt K)
          ⟨c₂ (radix3Prefix sk₃ i) i, d₂ (radix3Prefix sk₃ i) i⟩ =
        xisog3Coeff (algebraMap K (QuadExt K) 6) (Affine.Point.xCoord K2))
    (matchesTarget : ℕ → Bool)
    (hTarget : ∀ t : Fin 3,
      matchesTarget (radix3Prefix sk₃ (e₃ - 1) + t.val * 3 ^ (e₃ - 1)) =
        decide (t = radix3Trit sk₃ (e₃ - 1))) :
    let oracle1 : ℕ → ℕ → Bool := fun sk i ↦
      decide (projCoeffToAffine (zeroImag (⟨a₁ sk i, b₁ sk i⟩ : QuadExt K))
          (zeroImag ⟨c₁ sk i, d₁ sk i⟩) =
        projCoeffToAffine (⟨a₁ sk i, b₁ sk i⟩ : QuadExt K) ⟨c₁ sk i, d₁ sk i⟩)
    let oracle2 : ℕ → ℕ → Bool := fun sk i ↦
      decide (projCoeffToAffine (zeroImag (⟨a₂ sk i, b₂ sk i⟩ : QuadExt K))
          (zeroImag ⟨c₂ sk i, d₂ sk i⟩) =
        projCoeffToAffine (⟨a₂ sk i, b₂ sk i⟩ : QuadExt K) ⟨c₂ sk i, d₂ sk i⟩)
    (∀ i (hi : i < e₃ - 1),
      let _ : (Eᵢ i hi).IsElliptic := hEllᵢ i hi
      let P' := forgedPointP ((Hom.ofIsogeny (φ i hi)).pointMap Q) (T i hi) (radix3Prefix sk₃ i)
      let P'' :=
        forgedPointPAlt ((Hom.ofIsogeny (φ i hi)).pointMap Q) (T i hi) (radix3Prefix sk₃ i) i
      let Q' := forgedPointQ (T i hi)
      let P₃ := (3 ^ (e₃ - 1 - i)) •
        ((Hom.ofIsogeny (φ i hi).dual).pointMap P' +
          radix3Prefix sk₃ i • (Hom.ofIsogeny (φ i hi).dual).pointMap Q')
      let Q₃ := (3 ^ (e₃ - 1)) • (Hom.ofIsogeny (φ i hi).dual).pointMap Q'
      ((3 : ℕ) • P₃ = 0 ∧ (3 : ℕ) • Q₃ = 0 ∧
        ∀ a b : Fin 3, a.val • P₃ + b.val • Q₃ = 0 → a = 0 ∧ b = 0) ∧
      (3 ^ (e₃ - 1 - i)) • (Hom.ofIsogeny (φ i hi).dual).pointMap (P' + sk₃ • Q') =
        P₃ + (radix3Trit sk₃ i).val • Q₃ ∧
      (3 ^ (e₃ - 1 - i)) • (Hom.ofIsogeny (φ i hi).dual).pointMap (P'' + sk₃ • Q') =
        (P₃ + Q₃) + (radix3Trit sk₃ i).val • Q₃ ∧
      (∃! row : Table1Row,
        (row.qInBase = true ↔ isBaseField (Affine.Point.xCoord Q₃)) ∧
        ∀ s : Fin 3,
          row.firstQuery s = true ↔ isBaseField (Affine.Point.xCoord (P₃ + s.val • Q₃)))) ∧
    (∀ rows : ℕ → Table1Row,
      (∀ i (hi : i < e₃ - 1),
        let _ : (Eᵢ i hi).IsElliptic := hEllᵢ i hi
        let P' :=
          forgedPointP ((Hom.ofIsogeny (φ i hi)).pointMap Q) (T i hi) (radix3Prefix sk₃ i)
        let Q' := forgedPointQ (T i hi)
        let P₃ := (3 ^ (e₃ - 1 - i)) •
          ((Hom.ofIsogeny (φ i hi).dual).pointMap P' +
            radix3Prefix sk₃ i • (Hom.ofIsogeny (φ i hi).dual).pointMap Q')
        let Q₃ := (3 ^ (e₃ - 1)) • (Hom.ofIsogeny (φ i hi).dual).pointMap Q'
        ((rows i).qInBase = true ↔ isBaseField (Affine.Point.xCoord Q₃)) ∧
        ∀ s : Fin 3,
          (rows i).firstQuery s = true ↔ isBaseField (Affine.Point.xCoord (P₃ + s.val • Q₃))) →
      attackFullKey e₃ rows oracle1 oracle2 matchesTarget = sk₃) := by
  classical
  have hnsq : ¬ IsSquare (-1 : K) := Fact.out
  have h2' : (2 : QuadExt K) ≠ 0 :=
    ((isElliptic_model_iff_ne_zero (A := algebraMap K (QuadExt K) 6)
      (B := 1)).mp inferInstance).1
  have h2 : (2 : K) ≠ 0 := by
    intro h0
    apply h2'
    rw [← map_ofNat (algebraMap K (QuadExt K)) 2, h0, map_zero]
  have step_prop : ∀ i (hi : i < e₃ - 1),
      let _ : (Eᵢ i hi).IsElliptic := hEllᵢ i hi
      let P' := forgedPointP ((Hom.ofIsogeny (φ i hi)).pointMap Q) (T i hi) (radix3Prefix sk₃ i)
      let P'' :=
        forgedPointPAlt ((Hom.ofIsogeny (φ i hi)).pointMap Q) (T i hi) (radix3Prefix sk₃ i) i
      let Q' := forgedPointQ (T i hi)
      let P₃ := (3 ^ (e₃ - 1 - i)) •
        ((Hom.ofIsogeny (φ i hi).dual).pointMap P' +
          radix3Prefix sk₃ i • (Hom.ofIsogeny (φ i hi).dual).pointMap Q')
      let Q₃ := (3 ^ (e₃ - 1)) • (Hom.ofIsogeny (φ i hi).dual).pointMap Q'
      (((3 : ℕ) • P₃ = 0 ∧ (3 : ℕ) • Q₃ = 0 ∧
        ∀ a b : Fin 3, a.val • P₃ + b.val • Q₃ = 0 → a = 0 ∧ b = 0) ∧
        (3 ^ (e₃ - 1 - i)) • (Hom.ofIsogeny (φ i hi).dual).pointMap (P' + sk₃ • Q') =
          P₃ + (radix3Trit sk₃ i).val • Q₃ ∧
        (3 ^ (e₃ - 1 - i)) • (Hom.ofIsogeny (φ i hi).dual).pointMap (P'' + sk₃ • Q') =
          (P₃ + Q₃) + (radix3Trit sk₃ i).val • Q₃ ∧
        (∃! row : Table1Row,
          (row.qInBase = true ↔ isBaseField (Affine.Point.xCoord Q₃)) ∧
          ∀ s : Fin 3,
            row.firstQuery s = true ↔ isBaseField (Affine.Point.xCoord (P₃ + s.val • Q₃)))) ∧
      (∀ row : Table1Row,
        ((row.qInBase = true ↔ isBaseField (Affine.Point.xCoord Q₃)) ∧
          ∀ s : Fin 3,
            row.firstQuery s = true ↔ isBaseField (Affine.Point.xCoord (P₃ + s.val • Q₃))) →
        decide (projCoeffToAffine
            (zeroImag (⟨a₁ (radix3Prefix sk₃ i) i, b₁ (radix3Prefix sk₃ i) i⟩ : QuadExt K))
            (zeroImag ⟨c₁ (radix3Prefix sk₃ i) i, d₁ (radix3Prefix sk₃ i) i⟩) =
          projCoeffToAffine (⟨a₁ (radix3Prefix sk₃ i) i, b₁ (radix3Prefix sk₃ i) i⟩ : QuadExt K)
            ⟨c₁ (radix3Prefix sk₃ i) i, d₁ (radix3Prefix sk₃ i) i⟩) =
          row.firstQuery (radix3Trit sk₃ i) ∧
        decide (projCoeffToAffine
            (zeroImag (⟨a₂ (radix3Prefix sk₃ i) i, b₂ (radix3Prefix sk₃ i) i⟩ : QuadExt K))
            (zeroImag ⟨c₂ (radix3Prefix sk₃ i) i, d₂ (radix3Prefix sk₃ i) i⟩) =
          projCoeffToAffine (⟨a₂ (radix3Prefix sk₃ i) i, b₂ (radix3Prefix sk₃ i) i⟩ : QuadExt K)
            ⟨c₂ (radix3Prefix sk₃ i) i, d₂ (radix3Prefix sk₃ i) i⟩) =
          row.secondQuery (radix3Trit sk₃ i)) := by
    intro i hi
    let _ : (Eᵢ i hi).IsElliptic := hEllᵢ i hi
    have hi_le : i + 1 ≤ e₃ := by omega
    have hbt := backtrack_quotient_isomorphic_to_start (φ i hi) (q := sk₃ / 3 ^ i) hi_le
      (hdeg i hi) hP_ord hQ_ord hdisj (hker i hi) (hT_ord i hi) (hT_indep i hi)
    rcases hbt with ⟨_, _, _, hbasis⟩
    rcases hbasis with ⟨hP₃, hQ₃, hindep⟩
    have hT_dual : (3 ^ e₃) • (Hom.ofIsogeny (φ i hi).dual).pointMapHom (T i hi) = 0 := by
      rw [Hom.pointMapHom_apply, ← Hom.pointMap_nsmul, show (3 ^ e₃) • T i hi = 0 from by
        rw [← hT_ord i hi, addOrderOf_nsmul_eq_zero], Hom.pointMap_zero]
    have hsplit : sk₃ = radix3Prefix sk₃ i + (radix3Trit sk₃ i).val * 3 ^ i +
        3 ^ (i + 1) * (sk₃ / 3 ^ (i + 1)) := radix3_split sk₃ i
    have hstep1_raw := step_kernel_eq_first (Hom.ofIsogeny (φ i hi).dual).pointMapHom
      (φQ := (Hom.ofIsogeny (φ i hi)).pointMap Q) (T := T i hi)
      (sk := radix3Prefix sk₃ i) (sᵢ := (radix3Trit sk₃ i).val) (r := sk₃ / 3 ^ (i + 1))
      hi_le hT_dual
    have hstep2_raw := step_kernel_eq_second (Hom.ofIsogeny (φ i hi).dual).pointMapHom
      (φQ := (Hom.ofIsogeny (φ i hi)).pointMap Q) (T := T i hi)
      (sk := radix3Prefix sk₃ i) (sᵢ := (radix3Trit sk₃ i).val) (r := sk₃ / 3 ^ (i + 1))
      hi_le hT_dual
    rw [← hsplit] at hstep1_raw hstep2_raw
    have hstep1 :
        (3 ^ (e₃ - 1 - i)) • (Hom.ofIsogeny (φ i hi).dual).pointMap
            (forgedPointP ((Hom.ofIsogeny (φ i hi)).pointMap Q) (T i hi)
                (radix3Prefix sk₃ i) +
              sk₃ • forgedPointQ (T i hi)) =
          (3 ^ (e₃ - 1 - i)) •
            ((Hom.ofIsogeny (φ i hi).dual).pointMap
                (forgedPointP ((Hom.ofIsogeny (φ i hi)).pointMap Q) (T i hi)
                  (radix3Prefix sk₃ i)) +
              radix3Prefix sk₃ i •
                (Hom.ofIsogeny (φ i hi).dual).pointMap (forgedPointQ (T i hi))) +
            (radix3Trit sk₃ i).val • ((3 ^ (e₃ - 1)) •
              (Hom.ofIsogeny (φ i hi).dual).pointMap (forgedPointQ (T i hi))) := by
      simpa only [Hom.pointMapHom_apply, Hom.pointMap_add, Hom.pointMap_nsmul] using hstep1_raw
    have hstep2' :
        (3 ^ (e₃ - 1 - i)) • (Hom.ofIsogeny (φ i hi).dual).pointMap
            (forgedPointPAlt ((Hom.ofIsogeny (φ i hi)).pointMap Q) (T i hi)
                (radix3Prefix sk₃ i) i +
              sk₃ • forgedPointQ (T i hi)) =
          ((3 ^ (e₃ - 1 - i)) •
            ((Hom.ofIsogeny (φ i hi).dual).pointMap
                (forgedPointP ((Hom.ofIsogeny (φ i hi)).pointMap Q) (T i hi)
                  (radix3Prefix sk₃ i)) +
              radix3Prefix sk₃ i •
                (Hom.ofIsogeny (φ i hi).dual).pointMap (forgedPointQ (T i hi))) +
            (3 ^ (e₃ - 1)) • (Hom.ofIsogeny (φ i hi).dual).pointMap (forgedPointQ (T i hi))) +
            (radix3Trit sk₃ i).val • ((3 ^ (e₃ - 1)) •
              (Hom.ofIsogeny (φ i hi).dual).pointMap (forgedPointQ (T i hi))) := by
      have hstep2_pm :
          (3 ^ (e₃ - 1 - i)) • (Hom.ofIsogeny (φ i hi).dual).pointMap
              (forgedPointPAlt ((Hom.ofIsogeny (φ i hi)).pointMap Q) (T i hi)
                  (radix3Prefix sk₃ i) i +
                sk₃ • forgedPointQ (T i hi)) =
            (3 ^ (e₃ - 1 - i)) •
              ((Hom.ofIsogeny (φ i hi).dual).pointMap
                  (forgedPointP ((Hom.ofIsogeny (φ i hi)).pointMap Q) (T i hi)
                    (radix3Prefix sk₃ i)) +
                radix3Prefix sk₃ i •
                  (Hom.ofIsogeny (φ i hi).dual).pointMap (forgedPointQ (T i hi))) +
              ((radix3Trit sk₃ i).val + 1) • ((3 ^ (e₃ - 1)) •
                (Hom.ofIsogeny (φ i hi).dual).pointMap (forgedPointQ (T i hi))) := by
        simpa only [Hom.pointMapHom_apply, Hom.pointMap_add, Hom.pointMap_nsmul] using hstep2_raw
      rw [hstep2_pm, add_nsmul, one_nsmul]
      abel
    obtain ⟨row₀, hrow₀, huniq₀⟩ :=
      existsUnique_table1Row_of_orderThreeBasis h2 h3 h7 h3sq hor hP₃ hQ₃ hindep
    have huniq_short :
        ∃! row : Table1Row,
          (row.qInBase = true ↔ isBaseField (Affine.Point.xCoord
            ((3 ^ (e₃ - 1)) • (Hom.ofIsogeny (φ i hi).dual).pointMap
              (forgedPointQ (T i hi))))) ∧
          ∀ s : Fin 3,
            row.firstQuery s = true ↔ isBaseField (Affine.Point.xCoord
              ((3 ^ (e₃ - 1 - i)) •
                ((Hom.ofIsogeny (φ i hi).dual).pointMap
                    (forgedPointP ((Hom.ofIsogeny (φ i hi)).pointMap Q) (T i hi)
                      (radix3Prefix sk₃ i)) +
                  radix3Prefix sk₃ i •
                    (Hom.ofIsogeny (φ i hi).dual).pointMap (forgedPointQ (T i hi))) +
                s.val • ((3 ^ (e₃ - 1)) •
                  (Hom.ofIsogeny (φ i hi).dual).pointMap (forgedPointQ (T i hi))))) := by
      refine ⟨row₀, ⟨hrow₀.1, fun s ↦ (hrow₀.2 s).1⟩, fun row' hrow' ↦ ?_⟩
      rcases existsUnique_table1Row_of_two_in_base
          row'.qInBase (row'.firstQuery 0) (row'.firstQuery 1) (row'.firstQuery 2)
          (table1Row_two_in_base row') with ⟨_, _, huniq_tab⟩
      have htab1 := huniq_tab row' ⟨rfl, rfl, rfl, rfl⟩
      have htab0 : row₀ = _ := huniq_tab row₀ ⟨?_, ?_, ?_, ?_⟩
      · exact htab1.trans htab0.symm
      · rw [Bool.eq_iff_iff]; exact hrow₀.1.trans hrow'.1.symm
      · rw [Bool.eq_iff_iff]; exact (hrow₀.2 0).1.trans (hrow'.2 0).symm
      · rw [Bool.eq_iff_iff]; exact (hrow₀.2 1).1.trans (hrow'.2 1).symm
      · rw [Bool.eq_iff_iff]; exact (hrow₀.2 2).1.trans (hrow'.2 2).symm
    have hbase₁ :
        isBaseField (projCoeffToAffine (⟨a₁ (radix3Prefix sk₃ i) i, b₁ (radix3Prefix sk₃ i) i⟩ :
            QuadExt K) ⟨c₁ (radix3Prefix sk₃ i) i, d₁ (radix3Prefix sk₃ i) i⟩) ↔
          projCoeffToAffine (zeroImag (⟨a₁ (radix3Prefix sk₃ i) i, b₁ (radix3Prefix sk₃ i) i⟩ :
            QuadExt K)) (zeroImag ⟨c₁ (radix3Prefix sk₃ i) i, d₁ (radix3Prefix sk₃ i) i⟩) =
            projCoeffToAffine (⟨a₁ (radix3Prefix sk₃ i) i, b₁ (radix3Prefix sk₃ i) i⟩ : QuadExt K)
              ⟨c₁ (radix3Prefix sk₃ i) i, d₁ (radix3Prefix sk₃ i) i⟩ := by
      have hne : (⟨a₁ (radix3Prefix sk₃ i) i, b₁ (radix3Prefix sk₃ i) i⟩ : QuadExt K) ≠
          ⟨c₁ (radix3Prefix sk₃ i) i, d₁ (radix3Prefix sk₃ i) i⟩ := by
        intro heq
        exact hac₁ i hi (radix3Prefix sk₃ i) (congr_arg QuadraticAlgebra.re heq)
      rw [isBaseField_projCoeffToAffine_iff _ _ _ _ h2 hne,
        projCoeffToAffine_realPart_eq_iff _ _ _ _ h2 (hac₁ i hi (radix3Prefix sk₃ i))]
    have hbase₂ :
        isBaseField (projCoeffToAffine (⟨a₂ (radix3Prefix sk₃ i) i, b₂ (radix3Prefix sk₃ i) i⟩ :
            QuadExt K) ⟨c₂ (radix3Prefix sk₃ i) i, d₂ (radix3Prefix sk₃ i) i⟩) ↔
          projCoeffToAffine (zeroImag (⟨a₂ (radix3Prefix sk₃ i) i, b₂ (radix3Prefix sk₃ i) i⟩ :
            QuadExt K)) (zeroImag ⟨c₂ (radix3Prefix sk₃ i) i, d₂ (radix3Prefix sk₃ i) i⟩) =
            projCoeffToAffine (⟨a₂ (radix3Prefix sk₃ i) i, b₂ (radix3Prefix sk₃ i) i⟩ : QuadExt K)
              ⟨c₂ (radix3Prefix sk₃ i) i, d₂ (radix3Prefix sk₃ i) i⟩ := by
      have hne : (⟨a₂ (radix3Prefix sk₃ i) i, b₂ (radix3Prefix sk₃ i) i⟩ : QuadExt K) ≠
          ⟨c₂ (radix3Prefix sk₃ i) i, d₂ (radix3Prefix sk₃ i) i⟩ := by
        intro heq
        exact hac₂ i hi (radix3Prefix sk₃ i) (congr_arg QuadraticAlgebra.re heq)
      rw [isBaseField_projCoeffToAffine_iff _ _ _ _ h2 hne,
        projCoeffToAffine_realPart_eq_iff _ _ _ _ h2 (hac₂ i hi (radix3Prefix sk₃ i))]
    refine ⟨⟨⟨hP₃, hQ₃, hindep⟩, hstep1, hstep2', huniq_short⟩, ?_⟩
    intro row hrow
    have hrow_eq : row = row₀ := huniq_short.unique hrow ⟨hrow₀.1, fun s ↦ (hrow₀.2 s).1⟩
    subst hrow_eq
    refine ⟨?_, ?_⟩
    · rw [Bool.eq_iff_iff, decide_eq_true_iff, ← hbase₁, hproj₁ i hi, hstep1,
        (hrow₀.2 (radix3Trit sk₃ i)).2.1]
    · rw [Bool.eq_iff_iff, decide_eq_true_iff, ← hbase₂, hproj₂ i hi, hstep2',
        (hrow₀.2 (radix3Trit sk₃ i)).2.2.2.1]
  refine ⟨fun i hi ↦ (step_prop i hi).1, fun rows hrows ↦ ?_⟩
  refine attackFullKey_correct he hsk rows _ _ matchesTarget ?_ ?_ hTarget
  · intro i hi
    exact ((step_prop i hi).2 (rows i) (hrows i hi)).1
  · intro i hi
    exact ((step_prop i hi).2 (rows i) (hrows i hi)).2

/-- **SIDH-prime specialization of `attackFullKey_geometric_correct`**:
automatically discharges `p ≡ 11 (mod 12)`, `2, 3, 7 ≠ 0`, `IsSquare 3`, and `±`-squareness for
every SIDH prime `p = 2^{e₂} 3^{e₃} - 1` (`e₂ ≥ 2`, `e₃ ≥ 1`). -/
theorem attackFullKey_sidh_prime {e₂ e₃ : ℕ} (he₂ : 2 ≤ e₂) (he₃ : 1 ≤ e₃)
    [Fact (Nat.Prime (2 ^ e₂ * 3 ^ e₃ - 1))]
    [Fact (¬ IsSquare (-1 : ZMod (2 ^ e₂ * 3 ^ e₃ - 1)))]
    [(model (algebraMap (ZMod (2 ^ e₂ * 3 ^ e₃ - 1))
      (QuadExt (ZMod (2 ^ e₂ * 3 ^ e₃ - 1))) 6) 1).IsElliptic]
    {sk₃ : ℕ} (hsk : sk₃ < 3 ^ e₃)
    {P Q : (model (algebraMap (ZMod (2 ^ e₂ * 3 ^ e₃ - 1))
      (QuadExt (ZMod (2 ^ e₂ * 3 ^ e₃ - 1))) 6) 1).toAffine.Point}
    (hP_ord : addOrderOf P = 3 ^ e₃) (hQ_ord : addOrderOf Q = 3 ^ e₃)
    (hdisj : ∀ a b : ℕ, a • P + b • Q = 0 → 3 ^ e₃ ∣ a ∧ 3 ^ e₃ ∣ b)
    (Eᵢ : ∀ i : ℕ, i < e₃ - 1 → WeierstrassCurve.Affine (QuadExt (ZMod (2 ^ e₂ * 3 ^ e₃ - 1))))
    (hEllᵢ : ∀ i (hi : i < e₃ - 1), (Eᵢ i hi).IsElliptic)
    (φ : ∀ i (hi : i < e₃ - 1),
      Isogeny (model (algebraMap (ZMod (2 ^ e₂ * 3 ^ e₃ - 1))
        (QuadExt (ZMod (2 ^ e₂ * 3 ^ e₃ - 1))) 6) 1).toAffine (Eᵢ i hi))
    (hdeg : ∀ i (hi : i < e₃ - 1), (φ i hi).degree = 3 ^ i)
    (hker : ∀ i (hi : i < e₃ - 1),
      (Hom.ofIsogeny (φ i hi)).pointMapHom.ker =
        AddSubgroup.zmultiples ((3 ^ (e₃ - i)) • (P + radix3Prefix sk₃ i • Q)))
    (T : ∀ i (hi : i < e₃ - 1), (Eᵢ i hi).Point)
    (hT_ord : ∀ i (hi : i < e₃ - 1), addOrderOf (T i hi) = 3 ^ e₃)
    (hT_indep : ∀ i (hi : i < e₃ - 1),
      ((3 ^ (e₃ - 1)) • T i hi : (Eᵢ i hi).Point) ≠
        (3 ^ (e₃ - 1)) • (Hom.ofIsogeny (φ i hi)).pointMap Q ∧
      ((3 ^ (e₃ - 1)) • T i hi : (Eᵢ i hi).Point) ≠
        -((3 ^ (e₃ - 1)) • (Hom.ofIsogeny (φ i hi)).pointMap Q))
    (a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : ℕ → ℕ → ZMod (2 ^ e₂ * 3 ^ e₃ - 1))
    (hac₁ : ∀ i < e₃ - 1, ∀ sk, a₁ sk i ≠ c₁ sk i)
    (hac₂ : ∀ i < e₃ - 1, ∀ sk, a₂ sk i ≠ c₂ sk i)
    (hproj₁ : ∀ i (hi : i < e₃ - 1),
      let P' := forgedPointP ((Hom.ofIsogeny (φ i hi)).pointMap Q) (T i hi) (radix3Prefix sk₃ i)
      let Q' := forgedPointQ (T i hi)
      let K1 := (3 ^ (e₃ - 1 - i)) • (Hom.ofIsogeny (φ i hi).dual).pointMap (P' + sk₃ • Q')
      projCoeffToAffine (⟨a₁ (radix3Prefix sk₃ i) i, b₁ (radix3Prefix sk₃ i) i⟩ :
            QuadExt (ZMod (2 ^ e₂ * 3 ^ e₃ - 1)))
          ⟨c₁ (radix3Prefix sk₃ i) i, d₁ (radix3Prefix sk₃ i) i⟩ =
        xisog3Coeff (algebraMap (ZMod (2 ^ e₂ * 3 ^ e₃ - 1))
          (QuadExt (ZMod (2 ^ e₂ * 3 ^ e₃ - 1))) 6) (Affine.Point.xCoord K1))
    (hproj₂ : ∀ i (hi : i < e₃ - 1),
      let P'' :=
        forgedPointPAlt ((Hom.ofIsogeny (φ i hi)).pointMap Q) (T i hi) (radix3Prefix sk₃ i) i
      let Q' := forgedPointQ (T i hi)
      let K2 := (3 ^ (e₃ - 1 - i)) • (Hom.ofIsogeny (φ i hi).dual).pointMap (P'' + sk₃ • Q')
      projCoeffToAffine (⟨a₂ (radix3Prefix sk₃ i) i, b₂ (radix3Prefix sk₃ i) i⟩ :
            QuadExt (ZMod (2 ^ e₂ * 3 ^ e₃ - 1)))
          ⟨c₂ (radix3Prefix sk₃ i) i, d₂ (radix3Prefix sk₃ i) i⟩ =
        xisog3Coeff (algebraMap (ZMod (2 ^ e₂ * 3 ^ e₃ - 1))
          (QuadExt (ZMod (2 ^ e₂ * 3 ^ e₃ - 1))) 6) (Affine.Point.xCoord K2))
    (matchesTarget : ℕ → Bool)
    (hTarget : ∀ t : Fin 3,
      matchesTarget (radix3Prefix sk₃ (e₃ - 1) + t.val * 3 ^ (e₃ - 1)) =
        decide (t = radix3Trit sk₃ (e₃ - 1))) :
    let p := 2 ^ e₂ * 3 ^ e₃ - 1
    let oracle1 : ℕ → ℕ → Bool := fun sk i ↦
      decide (projCoeffToAffine (zeroImag (⟨a₁ sk i, b₁ sk i⟩ : QuadExt (ZMod p)))
          (zeroImag ⟨c₁ sk i, d₁ sk i⟩) =
        projCoeffToAffine (⟨a₁ sk i, b₁ sk i⟩ : QuadExt (ZMod p)) ⟨c₁ sk i, d₁ sk i⟩)
    let oracle2 : ℕ → ℕ → Bool := fun sk i ↦
      decide (projCoeffToAffine (zeroImag (⟨a₂ sk i, b₂ sk i⟩ : QuadExt (ZMod p)))
          (zeroImag ⟨c₂ sk i, d₂ sk i⟩) =
        projCoeffToAffine (⟨a₂ sk i, b₂ sk i⟩ : QuadExt (ZMod p)) ⟨c₂ sk i, d₂ sk i⟩)
    (∀ i (hi : i < e₃ - 1),
      let _ : (Eᵢ i hi).IsElliptic := hEllᵢ i hi
      let P' := forgedPointP ((Hom.ofIsogeny (φ i hi)).pointMap Q) (T i hi) (radix3Prefix sk₃ i)
      let Q' := forgedPointQ (T i hi)
      let P₃ := (3 ^ (e₃ - 1 - i)) •
        ((Hom.ofIsogeny (φ i hi).dual).pointMap P' +
          radix3Prefix sk₃ i • (Hom.ofIsogeny (φ i hi).dual).pointMap Q')
      let Q₃ := (3 ^ (e₃ - 1)) • (Hom.ofIsogeny (φ i hi).dual).pointMap Q'
      ∃! row : Table1Row,
        (row.qInBase = true ↔ isBaseField (Affine.Point.xCoord Q₃)) ∧
        ∀ s : Fin 3,
          row.firstQuery s = true ↔ isBaseField (Affine.Point.xCoord (P₃ + s.val • Q₃))) ∧
    (∀ rows : ℕ → Table1Row,
      (∀ i (hi : i < e₃ - 1),
        let _ : (Eᵢ i hi).IsElliptic := hEllᵢ i hi
        let P' :=
          forgedPointP ((Hom.ofIsogeny (φ i hi)).pointMap Q) (T i hi) (radix3Prefix sk₃ i)
        let Q' := forgedPointQ (T i hi)
        let P₃ := (3 ^ (e₃ - 1 - i)) •
          ((Hom.ofIsogeny (φ i hi).dual).pointMap P' +
            radix3Prefix sk₃ i • (Hom.ofIsogeny (φ i hi).dual).pointMap Q')
        let Q₃ := (3 ^ (e₃ - 1)) • (Hom.ofIsogeny (φ i hi).dual).pointMap Q'
        ((rows i).qInBase = true ↔ isBaseField (Affine.Point.xCoord Q₃)) ∧
        ∀ s : Fin 3,
          (rows i).firstQuery s = true ↔ isBaseField (Affine.Point.xCoord (P₃ + s.val • Q₃))) →
      attackFullKey e₃ rows oracle1 oracle2 matchesTarget = sk₃) := by
  let p := 2 ^ e₂ * 3 ^ e₃ - 1
  have hp12 : p % 12 = 11 := sidh_prime_mod_twelve he₂ he₃
  have hnsq_neg1 : ¬ IsSquare (-1 : ZMod p) := Fact.out
  have h2 : (2 : ZMod p) ≠ 0 := by
    rw [← Nat.cast_ofNat (R := ZMod p), Ne, ZMod.natCast_eq_zero_iff]
    intro hd; have := Nat.le_of_dvd (by decide) hd; omega
  have h3 : (3 : ZMod p) ≠ 0 := by
    rw [← Nat.cast_ofNat (R := ZMod p), Ne, ZMod.natCast_eq_zero_iff]
    intro hd; have := Nat.le_of_dvd (by decide) hd; omega
  have h7 : (7 : ZMod p) ≠ 0 := by
    rw [← Nat.cast_ofNat (R := ZMod p), Ne, ZMod.natCast_eq_zero_iff]
    intro hd
    rcases (Nat.dvd_prime (by decide : Nat.Prime 7)).mp hd with h1 | h7'
    · have : 1 < p := (Fact.out : Nat.Prime p).one_lt; omega
    · omega
  have h3sq : IsSquare (3 : ZMod p) := by
    rw [← Nat.cast_ofNat (R := ZMod p),
      ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_three (by omega) (by decide) (by omega)]
    have hp_mod3 : (p : ZMod 3) = 2 := by
      have : p % 3 = 2 := by omega
      rw [← ZMod.natCast_mod p 3, this]; rfl
    rw [hp_mod3]
    decide
  have hneg1_ne : (-1 : ZMod p) ≠ 0 := neg_ne_zero.mpr one_ne_zero
  have hor : ∀ a : ZMod p, IsSquare a ∨ IsSquare (-a) := by
    intro a
    by_cases ha : a = 0
    · left; subst ha; exact ⟨0, by simp⟩
    · by_cases hsq : IsSquare a
      · exact Or.inl hsq
      · right
        have hq_a : quadraticChar (ZMod p) a = -1 := by
          rcases quadraticChar_dichotomy ha with h1 | hm1
          · exact absurd ((quadraticChar_one_iff_isSquare ha).mp h1) hsq
          · exact hm1
        have hq_neg1 : quadraticChar (ZMod p) (-1) = -1 := by
          rcases quadraticChar_dichotomy hneg1_ne with h1 | hm1
          · exact absurd ((quadraticChar_one_iff_isSquare hneg1_ne).mp h1) hnsq_neg1
          · exact hm1
        have hq_neg : quadraticChar (ZMod p) (-a) = 1 := by
          rw [neg_eq_neg_one_mul, map_mul, hq_neg1, hq_a]; norm_num
        exact (quadraticChar_one_iff_isSquare (neg_ne_zero.mpr ha)).mp hq_neg
  have hgeom := attackFullKey_geometric_correct h3 h7 h3sq hor he₃ hsk
    hP_ord hQ_ord hdisj Eᵢ hEllᵢ φ hdeg hker T hT_ord hT_indep a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ hac₁ hac₂
    hproj₁ hproj₂ matchesTarget hTarget
  exact ⟨fun i hi ↦ (hgeom.1 i hi).2.2.2, hgeom.2⟩

/-! ### Exact query complexity bounds (Section 3.4 & Section 4) -/

/-- Total number of oracle calls made by `attackLoop` over `k` iterations for secret key `sk₃`. -/
def attackLoopQueryCount (rows : ℕ → Table1Row) (sk₃ k : ℕ) : ℕ :=
  ∑ i ∈ Finset.range k, table1QueryCount (rows i) (radix3Trit sk₃ i)

/-- **Worst-case query bound**: Algorithm 2 makes at least `k` and at most `2k` oracle queries
across `k` iterations (in particular at most `2(e₃ - 1)` for `k = e₃ - 1`). -/
theorem attackLoopQueryCount_bounds (rows : ℕ → Table1Row) (sk₃ k : ℕ) :
    k ≤ attackLoopQueryCount rows sk₃ k ∧ attackLoopQueryCount rows sk₃ k ≤ 2 * k := by
  have hstep : ∀ i, 1 ≤ table1QueryCount (rows i) (radix3Trit sk₃ i) ∧
      table1QueryCount (rows i) (radix3Trit sk₃ i) ≤ 2 :=
    fun i ↦ table1QueryCount_bounds (rows i) (radix3Trit sk₃ i)
  constructor
  · calc k = ∑ _i ∈ Finset.range k, 1 := by simp
      _ ≤ attackLoopQueryCount rows sk₃ k :=
        Finset.sum_le_sum fun i _ ↦ (hstep i).1
  · calc attackLoopQueryCount rows sk₃ k
        ≤ ∑ _i ∈ Finset.range k, 2 := Finset.sum_le_sum fun i _ ↦ (hstep i).2
      _ = 2 * k := by simp [mul_comm]

/-- **Exact expected query complexity for SIDH** (`subsec:attack3`, line 407):
for any sequence of Table 1 configurations `rows`, averaging `attackLoopQueryCount` over a
uniformly sampled trit at each of the `k` steps gives exactly `(5 / 3) * k` oracle queries
(hence `(5 / 3) * (e₃ - 1) ≤ (5 / 3) * e₃` for the `e₃ - 1` loop iterations). -/
theorem attackLoop_expected_queries (rows : ℕ → Table1Row) (k : ℕ) :
    ∑ i ∈ Finset.range k,
      (((∑ s : Fin 3, table1QueryCount (rows i) s : ℕ) : ℚ) / 3) = (5 / 3 : ℚ) * k := by
  have hcongr :
      ∑ i ∈ Finset.range k, (((∑ s : Fin 3, table1QueryCount (rows i) s : ℕ) : ℚ) / 3) =
        ∑ _i ∈ Finset.range k, (5 / 3 : ℚ) :=
    Finset.sum_congr rfl fun i _ ↦ table1_row_average_queries (rows i)
  rw [hcongr, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_comm]

/-- **Expected query complexity for SIKE decapsulation** (`experiments.tex`, lines 64–65):
adding `1` extra plaintext-checking query per iteration to the `(5 / 3)` fault queries gives
`(8 / 3) * k` total oracle calls across `k` iterations. -/
theorem sike_expected_queries (rows : ℕ → Table1Row) (k : ℕ) :
    ∑ i ∈ Finset.range k,
      ((((∑ s : Fin 3, table1QueryCount (rows i) s : ℕ) : ℚ) / 3) + 1) = (8 / 3 : ℚ) * k := by
  have hcongr :
      ∑ i ∈ Finset.range k,
          ((((∑ s : Fin 3, table1QueryCount (rows i) s : ℕ) : ℚ) / 3) + 1) =
        ∑ _i ∈ Finset.range k, (8 / 3 : ℚ) :=
    Finset.sum_congr rfl fun i _ ↦ by
      rw [table1_row_average_queries (rows i)]
      norm_num
  rw [hcongr, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_comm]

end Algorithm2

/-! ### Fault-free attack on the naive $\mathbb{F}_p$-rejection countermeasure (Section 4) -/

section NaiveCountermeasureAttack

/-- **Naive countermeasure attack step** (`experiments.tex`, lines 119–135):
if Bob rejects any public key whose intermediate curve has `A ∈ 𝔽_p`, the attacker crafts
a public key whose `(i+1)`-th curve is over `𝔽_p` iff `s_i = 0` (`reject0`), and if accepted,
a second public key whose `(i+1)`-th curve is over `𝔽_p` iff `s_i = 1` (`reject1`).
At most 2 queries recover `s_i` without any fault injection. -/
def naiveCountermeasureRecover (reject0 reject1 : Bool) : Fin 3 :=
  if reject0 then 0
  else if reject1 then 1
  else 2

/-- Correctness of the fault-free attack against the naive `𝔽_p`-rejection countermeasure:
for every secret trit `s ∈ Fin 3`, testing `s = 0` then `s = 1` recovers `s` in at most
`2` oracle calls (and `1` call when `s = 0`, averaging `5 / 3` calls per uniform trit). -/
theorem naiveCountermeasureRecover_correct (s : Fin 3) :
    naiveCountermeasureRecover (decide (s = 0)) (decide (s = 1)) = s := by
  fin_cases s <;> decide

/-- Expected queries of the fault-free attack against the naive `𝔽_p`-rejection
countermeasure is also `(1 + 2 + 2) / 3 = 5 / 3` per uniformly random trit. -/
theorem naiveCountermeasure_average_queries :
    ((∑ s : Fin 3, if s = 0 then (1 : ℕ) else 2 : ℕ) : ℚ) / 3 = 5 / 3 := by
  have hsum : (∑ s : Fin 3, if s = 0 then (1 : ℕ) else 2) = 5 := by decide
  rw [hsum]
  norm_num

/-- **Backtracking-connected naive-countermeasure attack theorem (`experiments.tex:119-135`)**:
on `E : y² = x³ + 6x² + x`, given Bob's `3^i`-isogeny `φ : E → Eᵢ` (`i + 1 ≤ e₃`) and a forging
point `T ∈ Eᵢ` of exact order `3^{e_3}` satisfying `[3^{e_3 - 1}] T ≠ ± [3^{e_3 - 1}] φ(Q)`,
if the attacker crafts the forged public key `(P', Q')` with guessed trit `0` (so the backtracked
`E[3]`-basis `(P₃, Q₃)` satisfies `x(P₃) ∈ K`, `x(P₃ + Q₃) ∉ K`, `x(P₃ + [2]Q₃) ∉ K` — achieved
either directly or by shifting `(P', Q')` for Row 1):
1. by `backtrack_quotient_isomorphic_to_start`, `(P₃, Q₃)` is a genuine `E[3]`-basis and both
   forged keys `pk_0 = (P', Q')` and `pk_1 = (P' + [2·3^i] Q', Q')` backtrack to `E`;
2. on `pk_0`, Bob's `(i+1)`-th codomain Montgomery coefficient `xisog3Coeff 6` lies in `K`
   (triggering `𝔽_p`-rejection) **if and only if** `radix3Trit sk₃ i = 0`;
3. on `pk_1`, Bob's `(i+1)`-th codomain Montgomery coefficient `xisog3Coeff 6` lies in `K`
   **if and only if** `radix3Trit sk₃ i = 1`;
4. `naiveCountermeasureRecover reject0 reject1 = radix3Trit sk₃ i` recovers `s_i` without any
   fault injection. -/
theorem naiveCountermeasure_backtrack_correct
    {K : Type*} [Field K] [DecidableEq K]
    (h3 : (3 : K) ≠ 0) (h7 : (7 : K) ≠ 0)
    [Fact (¬ IsSquare (-1 : K))]
    [(model (algebraMap K (QuadExt K) 6) 1).IsElliptic]
    {e₃ i sk₃ : ℕ} (hi : i + 1 ≤ e₃)
    {P Q : (model (algebraMap K (QuadExt K) 6) 1).toAffine.Point}
    (hP_ord : addOrderOf P = 3 ^ e₃) (hQ_ord : addOrderOf Q = 3 ^ e₃)
    (hdisj : ∀ a b : ℕ, a • P + b • Q = 0 → 3 ^ e₃ ∣ a ∧ 3 ^ e₃ ∣ b)
    {Eᵢ : WeierstrassCurve.Affine (QuadExt K)} [Eᵢ.IsElliptic]
    (φ : Isogeny (model (algebraMap K (QuadExt K) 6) 1).toAffine Eᵢ)
    (hdeg : φ.degree = 3 ^ i)
    (hker : (Hom.ofIsogeny φ).pointMapHom.ker =
      AddSubgroup.zmultiples ((3 ^ (e₃ - i)) • (P + radix3Prefix sk₃ i • Q)))
    {T : Eᵢ.Point} (hT_ord : addOrderOf T = 3 ^ e₃)
    (hT_indep :
      ((3 ^ (e₃ - 1)) • T : Eᵢ.Point) ≠ (3 ^ (e₃ - 1)) • (Hom.ofIsogeny φ).pointMap Q ∧
      ((3 ^ (e₃ - 1)) • T : Eᵢ.Point) ≠ -((3 ^ (e₃ - 1)) • (Hom.ofIsogeny φ).pointMap Q))
    (hRow1 :
      let P' := forgedPointP ((Hom.ofIsogeny φ).pointMap Q) T (radix3Prefix sk₃ i)
      let Q' := forgedPointQ T
      let P₃ := (3 ^ (e₃ - 1 - i)) •
        ((Hom.ofIsogeny φ.dual).pointMap P' +
          radix3Prefix sk₃ i • (Hom.ofIsogeny φ.dual).pointMap Q')
      let Q₃ := (3 ^ (e₃ - 1)) • (Hom.ofIsogeny φ.dual).pointMap Q'
      isBaseField (Affine.Point.xCoord P₃) ∧
      ¬ isBaseField (Affine.Point.xCoord (P₃ + Q₃)) ∧
      ¬ isBaseField (Affine.Point.xCoord (P₃ + (2 : ℕ) • Q₃))) :
    let A6 : QuadExt K := algebraMap K (QuadExt K) 6
    let P' := forgedPointP ((Hom.ofIsogeny φ).pointMap Q) T (radix3Prefix sk₃ i)
    let Q' := forgedPointQ T
    let P'₁ := P' + (2 * 3 ^ i) • Q'
    let K₀ := (3 ^ (e₃ - 1 - i)) • (Hom.ofIsogeny φ.dual).pointMap (P' + sk₃ • Q')
    let K₁ := (3 ^ (e₃ - 1 - i)) • (Hom.ofIsogeny φ.dual).pointMap (P'₁ + sk₃ • Q')
    let _ := Classical.propDecidable (isBaseField (xisog3Coeff A6 (Affine.Point.xCoord K₀)))
    let _ := Classical.propDecidable (isBaseField (xisog3Coeff A6 (Affine.Point.xCoord K₁)))
    let reject0 : Bool := decide (isBaseField (xisog3Coeff A6 (Affine.Point.xCoord K₀)))
    let reject1 : Bool := decide (isBaseField (xisog3Coeff A6 (Affine.Point.xCoord K₁)))
    (reject0 = decide (radix3Trit sk₃ i = 0)) ∧
    (reject1 = decide (radix3Trit sk₃ i = 1)) ∧
    naiveCountermeasureRecover reject0 reject1 = radix3Trit sk₃ i := by
  classical
  have hnsq : ¬ IsSquare (-1 : K) := Fact.out
  intro A6 P' Q' P'₁ K₀ K₁ _ _ reject0 reject1
  have h2' : (2 : QuadExt K) ≠ 0 :=
    ((isElliptic_model_iff_ne_zero (A := algebraMap K (QuadExt K) 6)
      (B := 1)).mp inferInstance).1
  have h2 : (2 : K) ≠ 0 := by
    intro h0
    apply h2'
    rw [← map_ofNat (algebraMap K (QuadExt K)) 2, h0, map_zero]
  rcases backtrack_quotient_isomorphic_to_start φ (q := sk₃ / 3 ^ i) hi hdeg hP_ord hQ_ord hdisj
    hker hT_ord hT_indep with ⟨_, _, _, hP3, hQ3, hindep⟩
  let P₃ := (3 ^ (e₃ - 1 - i)) •
    ((Hom.ofIsogeny φ.dual).pointMap P' +
      radix3Prefix sk₃ i • (Hom.ofIsogeny φ.dual).pointMap Q')
  let Q₃ := (3 ^ (e₃ - 1)) • (Hom.ofIsogeny φ.dual).pointMap Q'
  rcases hRow1 with ⟨hP_in, hPQ_out, hPsub_out⟩
  have hT_dual : (3 ^ e₃) • (Hom.ofIsogeny φ.dual).pointMapHom T = 0 := by
    rw [Hom.pointMapHom_apply, ← Hom.pointMap_nsmul, show (3 ^ e₃) • T = 0 from by
      rw [← hT_ord, addOrderOf_nsmul_eq_zero], Hom.pointMap_zero]
  have hsplit : sk₃ = radix3Prefix sk₃ i + (radix3Trit sk₃ i).val * 3 ^ i +
      3 ^ (i + 1) * (sk₃ / 3 ^ (i + 1)) := radix3_split sk₃ i
  have hK₀_eq : K₀ = P₃ + (radix3Trit sk₃ i).val • Q₃ := by
    have hstep := step_kernel_eq_first (Hom.ofIsogeny φ.dual).pointMapHom
      (φQ := (Hom.ofIsogeny φ).pointMap Q) (T := T)
      (sk := radix3Prefix sk₃ i) (sᵢ := (radix3Trit sk₃ i).val) (r := sk₃ / 3 ^ (i + 1))
      hi hT_dual
    rw [← hsplit] at hstep
    simpa only [K₀, P', Q', P₃, Q₃, Hom.pointMapHom_apply, ← Hom.pointMap_add,
      ← Hom.pointMap_nsmul] using hstep
  have hK₁_eq : K₁ = P₃ + ((radix3Trit sk₃ i + 2 : Fin 3).val) • Q₃ := by
    have hshift : P'₁ + sk₃ • Q' =
        forgedPointP ((Hom.ofIsogeny φ).pointMap Q) T (radix3Prefix sk₃ i) +
          (radix3Prefix sk₃ i + ((radix3Trit sk₃ i).val + 2) * 3 ^ i +
            3 ^ (i + 1) * (sk₃ / 3 ^ (i + 1))) • forgedPointQ T := by
      dsimp only [P'₁, P', Q']
      conv_lhs =>
        arg 2
        rw [hsplit]
      rw [add_assoc, ← add_nsmul]
      congr 2
      ring
    have hstep := step_kernel_eq_first (Hom.ofIsogeny φ.dual).pointMapHom
      (φQ := (Hom.ofIsogeny φ).pointMap Q) (T := T)
      (sk := radix3Prefix sk₃ i) (sᵢ := (radix3Trit sk₃ i).val + 2) (r := sk₃ / 3 ^ (i + 1))
      hi hT_dual
    have hstep_pm :
        (3 ^ (e₃ - 1 - i)) • (Hom.ofIsogeny φ.dual).pointMap
            (forgedPointP ((Hom.ofIsogeny φ).pointMap Q) T (radix3Prefix sk₃ i) +
              (radix3Prefix sk₃ i + ((radix3Trit sk₃ i).val + 2) * 3 ^ i +
                3 ^ (i + 1) * (sk₃ / 3 ^ (i + 1))) • forgedPointQ T) =
          (3 ^ (e₃ - 1 - i)) • ((Hom.ofIsogeny φ.dual).pointMap
              (forgedPointP ((Hom.ofIsogeny φ).pointMap Q) T (radix3Prefix sk₃ i)) +
            radix3Prefix sk₃ i • (Hom.ofIsogeny φ.dual).pointMap (forgedPointQ T)) +
          ((radix3Trit sk₃ i).val + 2) • ((3 ^ (e₃ - 1)) •
            (Hom.ofIsogeny φ.dual).pointMap (forgedPointQ T)) := by
      simpa only [Hom.pointMapHom_apply, Hom.pointMap_add, Hom.pointMap_nsmul] using hstep
    rw [← hshift] at hstep_pm
    have hK₁_raw : K₁ = P₃ + ((radix3Trit sk₃ i).val + 2) • Q₃ := by
      simpa only [K₁, P', Q', P₃, Q₃, ← Hom.pointMap_add, ← Hom.pointMap_nsmul] using hstep_pm
    rw [hK₁_raw]
    congr 1
    have hfin : ((radix3Trit sk₃ i + 2 : Fin 3).val) = ((radix3Trit sk₃ i).val + 2) % 3 := rfl
    rw [hfin]
    conv_lhs => rw [← Nat.div_add_mod ((radix3Trit sk₃ i).val + 2) 3]
    rw [add_nsmul, mul_comm 3, mul_nsmul', hQ3, smul_zero, zero_add]
  have hs_root : ∀ t : Fin 3,
      threeTorsionEval A6 (Affine.Point.xCoord (P₃ + t.val • Q₃)) = 0 := by
    intro t
    have hpt_ne : P₃ + t.val • Q₃ ≠ 0 := by
      intro h0
      have h := hindep 1 t (by rw [Fin.val_one, one_nsmul]; exact h0)
      exact absurd h.1 (by decide)
    have h3t : (3 : ℕ) • (P₃ + t.val • Q₃) = 0 := by
      rw [nsmul_add, hP3, zero_add, ← mul_nsmul', mul_comm 3 t.val, mul_nsmul', hQ3, nsmul_zero]
    exact (threeTorsionEval_eq_zero_of_three_nsmul_eq_zero h2' hpt_ne h3t).1
  have hiff : ∀ t : Fin 3,
      isBaseField (xisog3Coeff A6 (Affine.Point.xCoord (P₃ + t.val • Q₃))) ↔ t = 0 := by
    intro t
    rw [isBaseField_xisog3Coeff_iff_of_A_eq_six hnsq h2 h3 h7 (hs_root t)]
    fin_cases t
    · simp only [Fin.zero_eta, zero_nsmul, add_zero, iff_true]; exact hP_in
    · simp only [Fin.mk_one, one_nsmul, Fin.reduceEq, iff_false]; exact hPQ_out
    · simp only [Fin.reduceFinMk, Fin.reduceEq, iff_false]; exact hPsub_out
  have hr0 : reject0 = decide (radix3Trit sk₃ i = 0) := by
    dsimp only [reject0]
    rw [Bool.eq_iff_iff, decide_eq_true_iff, decide_eq_true_iff, hK₀_eq, hiff]
  have hr1 : reject1 = decide (radix3Trit sk₃ i = 1) := by
    dsimp only [reject1]
    rw [Bool.eq_iff_iff, decide_eq_true_iff, decide_eq_true_iff, hK₁_eq, hiff]
    exact (by decide : ∀ t : Fin 3, t + 2 = 0 ↔ t = 1) (radix3Trit sk₃ i)
  refine ⟨hr0, hr1, ?_⟩
  rw [hr0, hr1]
  exact naiveCountermeasureRecover_correct (radix3Trit sk₃ i)

end NaiveCountermeasureAttack

/-! ### Worked SIDH starting-curve instance over `𝔽_{11²}` -/

section ConcreteSIDHInstance

local instance instFactNatPrime11Concrete : Fact (Nat.Prime 11) := ⟨by decide⟩

local instance instFactNotIsSquareNegOneZMod11Concrete : Fact (¬ IsSquare (-1 : ZMod 11)) :=
  ⟨by decide⟩

/-- **Concrete intended-domain witness on `E : y² = x³ + 6x² + x` over `𝔽₁₁²` (`p = 11`)**:
verifies simultaneously that on the paper's actual starting curve `E : y² = x³ + 6x² + x` over
the smallest SIDH prime field `𝔽₁₁` and its quadratic extension `𝔽₁₁² = QuadExt (ZMod 11)`:
1. `E` is elliptic with `j(E) = 287496 ≡ 0 (mod 11)`.
2. The four roots of the 3-torsion polynomial `3x⁴ + 24x³ + 6x² - 1 = 0` in `𝔽₁₁²` split as
   exactly two roots in `𝔽₁₁` (`x = 8` and `x = 9`) and two conjugate roots in `𝔽₁₁² \ 𝔽₁₁`
   (`x = 4 + 8i` and `x = 4 + 3i`), matching Table 1 (`tb:instances`).
3. The two `𝔽₁₁`-roots produce `3`-isogenous codomains with `A' ∈ 𝔽₁₁` (`A' = 0` for `x = 8`
   and `A' = 5` for `x = 9`), whereas the two non-`𝔽₁₁` roots produce codomain curves with
   `A' ∈ 𝔽₁₁² \ 𝔽₁₁` (`A' = i` for `x = 4 + 8i` and `A' = -i` for `x = 4 + 3i`), matching
   `isBaseField_xisog3Coeff_iff_of_A_eq_six`.
4. Projective real-part zeroing (`lemma:curve`) preserves `A' = 5` for the nontrivial projective
   representation `(a + ib : c + id) = (7 + 7i : 3 + 3i)` representing `A' = 5 ∈ 𝔽₁₁`, and alters
   `A' = i ∉ 𝔽₁₁` represented by `(2 + i : -2 + i) = (2 + i : 9 + i)`. -/
theorem sidh_p11_concrete_instance :
    let E := model (6 : QuadExt (ZMod 11)) 1
    let A6 : QuadExt (ZMod 11) := algebraMap (ZMod 11) (QuadExt (ZMod 11)) 6
    let r₁ : QuadExt (ZMod 11) := algebraMap (ZMod 11) (QuadExt (ZMod 11)) 8
    let r₂ : QuadExt (ZMod 11) := algebraMap (ZMod 11) (QuadExt (ZMod 11)) 9
    let r₃ : QuadExt (ZMod 11) := ⟨4, 8⟩
    let r₄ : QuadExt (ZMod 11) := ⟨4, 3⟩
    ∃ (hEll : E.IsElliptic),
      @WeierstrassCurve.j (QuadExt (ZMod 11)) _ E hEll = 287496 ∧
      threeTorsionEval A6 r₁ = 0 ∧
      threeTorsionEval A6 r₂ = 0 ∧
      threeTorsionEval A6 r₃ = 0 ∧
      threeTorsionEval A6 r₄ = 0 ∧
      xisog3Coeff A6 r₁ = algebraMap (ZMod 11) (QuadExt (ZMod 11)) 0 ∧
      xisog3Coeff A6 r₂ = algebraMap (ZMod 11) (QuadExt (ZMod 11)) 5 ∧
      isBaseField r₁ ∧ isBaseField r₂ ∧ ¬ isBaseField r₃ ∧ ¬ isBaseField r₄ ∧
      isBaseField (xisog3Coeff A6 r₁) ∧
      isBaseField (xisog3Coeff A6 r₂) ∧
      ¬ isBaseField (xisog3Coeff A6 r₃) ∧
      ¬ isBaseField (xisog3Coeff A6 r₄) ∧
      projCoeffToAffine (⟨7, 7⟩ : QuadExt (ZMod 11)) ⟨3, 3⟩ = xisog3Coeff A6 r₂ ∧
      projCoeffToAffine (zeroImag (⟨7, 7⟩ : QuadExt (ZMod 11))) (zeroImag ⟨3, 3⟩) =
        projCoeffToAffine (⟨7, 7⟩ : QuadExt (ZMod 11)) ⟨3, 3⟩ ∧
      projCoeffToAffine (⟨2, 1⟩ : QuadExt (ZMod 11)) ⟨9, 1⟩ = xisog3Coeff A6 r₃ ∧
      projCoeffToAffine (zeroImag (⟨2, 1⟩ : QuadExt (ZMod 11))) (zeroImag ⟨9, 1⟩) ≠
        projCoeffToAffine (⟨2, 1⟩ : QuadExt (ZMod 11)) ⟨9, 1⟩ := by
  have h2 : (2 : QuadExt (ZMod 11)) ≠ 0 := by
    intro h0
    have hre : (2 : ZMod 11) = 0 := by simpa using congr_arg QuadraticAlgebra.re h0
    revert hre
    decide
  have hA : (6 : QuadExt (ZMod 11)) ^ 2 ≠ 4 := by
    intro h
    have hre := congr_arg QuadraticAlgebra.re h
    simp only [sq, QuadraticAlgebra.re_mul, QuadraticAlgebra.re_ofNat,
      QuadraticAlgebra.im_ofNat] at hre
    revert hre
    decide
  have hEll : (model (6 : QuadExt (ZMod 11)) 1).IsElliptic :=
    (isElliptic_model_iff_ne_zero (A := (6 : QuadExt (ZMod 11))) (B := 1)).mpr
      ⟨h2, one_ne_zero, hA⟩
  have hj : @WeierstrassCurve.j (QuadExt (ZMod 11)) _ (model (6 : QuadExt (ZMod 11)) 1) hEll =
      287496 :=
    @model_six_j_eq (QuadExt (ZMod 11)) _ hEll
  have h2_11 : (2 : ZMod 11) ≠ 0 := by decide
  have h3_11 : (3 : ZMod 11) ≠ 0 := by decide
  have h7_11 : (7 : ZMod 11) ≠ 0 := by decide
  have hr1 : threeTorsionEval (algebraMap (ZMod 11) (QuadExt (ZMod 11)) 6)
      (algebraMap (ZMod 11) (QuadExt (ZMod 11)) 8) = 0 := by
    rw [threeTorsionEval_def]
    ext <;> decide
  have hr2 : threeTorsionEval (algebraMap (ZMod 11) (QuadExt (ZMod 11)) 6)
      (algebraMap (ZMod 11) (QuadExt (ZMod 11)) 9) = 0 := by
    rw [threeTorsionEval_def]
    ext <;> decide
  have hr3 : threeTorsionEval (algebraMap (ZMod 11) (QuadExt (ZMod 11)) 6) ⟨4, 8⟩ = 0 := by
    rw [threeTorsionEval_def]
    ext <;> decide
  have hr4 : threeTorsionEval (algebraMap (ZMod 11) (QuadExt (ZMod 11)) 6) ⟨4, 3⟩ = 0 := by
    rw [threeTorsionEval_def]
    ext <;> decide
  have hc1 : xisog3Coeff (algebraMap (ZMod 11) (QuadExt (ZMod 11)) 6)
      (algebraMap (ZMod 11) (QuadExt (ZMod 11)) 8) =
      algebraMap (ZMod 11) (QuadExt (ZMod 11)) 0 := by
    rw [xisog3Coeff_def]
    ext <;> decide
  have hc2 : xisog3Coeff (algebraMap (ZMod 11) (QuadExt (ZMod 11)) 6)
      (algebraMap (ZMod 11) (QuadExt (ZMod 11)) 9) =
      algebraMap (ZMod 11) (QuadExt (ZMod 11)) 5 := by
    rw [xisog3Coeff_def]
    ext <;> decide
  have hnr3 : ¬ isBaseField (⟨4, 8⟩ : QuadExt (ZMod 11)) := by
    rw [isBaseField_def]; decide
  have hnr4 : ¬ isBaseField (⟨4, 3⟩ : QuadExt (ZMod 11)) := by
    rw [isBaseField_def]; decide
  have hproj_eq : projCoeffToAffine (⟨7, 7⟩ : QuadExt (ZMod 11)) ⟨3, 3⟩ =
      xisog3Coeff (algebraMap (ZMod 11) (QuadExt (ZMod 11)) 6)
        (algebraMap (ZMod 11) (QuadExt (ZMod 11)) 9) := by
    rw [hc2, projCoeffToAffine_def, div_eq_iff (sub_ne_zero.mpr (by decide))]
    ext <;> decide
  have hzero_in : projCoeffToAffine (zeroImag (⟨7, 7⟩ : QuadExt (ZMod 11))) (zeroImag ⟨3, 3⟩) =
      projCoeffToAffine (⟨7, 7⟩ : QuadExt (ZMod 11)) ⟨3, 3⟩ :=
    (projCoeffToAffine_realPart_eq_iff 7 7 3 3 h2_11 (by decide)).mpr (by decide)
  have hproj_out : projCoeffToAffine (⟨2, 1⟩ : QuadExt (ZMod 11)) ⟨9, 1⟩ =
      xisog3Coeff (algebraMap (ZMod 11) (QuadExt (ZMod 11)) 6) ⟨4, 8⟩ := by
    rw [xisog3Coeff_def, projCoeffToAffine_def, div_eq_iff (sub_ne_zero.mpr (by decide))]
    ext <;> decide
  have hzero_out : projCoeffToAffine (zeroImag (⟨2, 1⟩ : QuadExt (ZMod 11))) (zeroImag ⟨9, 1⟩) ≠
      projCoeffToAffine (⟨2, 1⟩ : QuadExt (ZMod 11)) ⟨9, 1⟩ := by
    intro heq
    have had := (projCoeffToAffine_realPart_eq_iff 2 1 9 1 h2_11 (by decide)).mp heq
    revert had
    decide
  refine ⟨hEll, hj, hr1, hr2, hr3, hr4, hc1, hc2,
    isBaseField_algebraMap 8, isBaseField_algebraMap 9, hnr3, hnr4,
    (isBaseField_xisog3Coeff_iff_of_A_eq_six Fact.out h2_11 h3_11 h7_11 hr1).mpr
      (isBaseField_algebraMap 8),
    (isBaseField_xisog3Coeff_iff_of_A_eq_six Fact.out h2_11 h3_11 h7_11 hr2).mpr
      (isBaseField_algebraMap 9),
    (isBaseField_xisog3Coeff_iff_of_A_eq_six Fact.out h2_11 h3_11 h7_11 hr3).not.mpr hnr3,
    (isBaseField_xisog3Coeff_iff_of_A_eq_six Fact.out h2_11 h3_11 h7_11 hr4).not.mpr hnr4,
    hproj_eq, hzero_in, hproj_out, hzero_out⟩

end ConcreteSIDHInstance

end Papers.arxiv_2202_04896
