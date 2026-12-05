module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Olesia Zavarzina, "On expand-contract
   plasticity in quasi-metric spaces", arXiv:2207.11513, https://arxiv.org/abs/2207.11513.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Exponential
public import Papers.arxiv_2207_11513.Defs

import Mathlib.Analysis.Real.Pi.Irrational
import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-!
# Counterexample to Expand-Contract Plasticity in Hereditarily Precompact Quasi-Metric Spaces

This module formalizes Theorem 2 from Section 2 (Main results) of
Olesia Zavarzina, *"On expand-contract plasticity in quasi-metric spaces"* (`arXiv:2207.11513`,
`Zavarzina_changed.tex`, lines 133--176): there exist a
hereditarily precompact quasi-metric space $(X, d)$ and a non-contractive mapping $F : X \to X$
which is not an isometry.

Following the paper's construction verbatim, $X = \{e^{in}\}_{n=1}^\infty \subset \mathbb{C}$,
equipped with the asymmetric distance
\[
  d(e^{in}, e^{im}) =
  \begin{cases}
    |e^{in} - e^{im}| & \text{if } n \equiv m \pmod 2 \text{ and } m \ge n,\\
    2 & \text{if } n = 1 \text{ and } m \in 2\mathbb{N},\\
    3 & \text{otherwise},
  \end{cases}
\]
and $F(e^{in}) = e^{i(n+2)}$ is a non-contractive shift satisfying
$d(F(e^i), F(e^{2i})) = d(e^{3i}, e^{4i}) = 3 > 2 = d(e^i, e^{2i})$.

## Main declarations

* `Papers.arxiv_2207_11513.UnitCircleExpSet`: the carrier set
  $X = \{e^{in}\}_{n=1}^\infty \subset \mathbb{C}$.
* `Papers.arxiv_2207_11513.unitCircleExp`, `Papers.arxiv_2207_11513.unitCircleIndex`:
  bijective parametrization between $\{n \in \mathbb{N} \mid 1 \le n\}$ and `UnitCircleExpSet`
  (using irrationality of $\pi$).
* `Papers.arxiv_2207_11513.zavarzinaQuasiMetric`: the quasi-metric $d$ on `UnitCircleExpSet`.
* `Papers.arxiv_2207_11513.isQuasiMetric_zavarzinaQuasiMetric`: proof that
  `zavarzinaQuasiMetric` satisfies the quasi-metric axioms.
* `Papers.arxiv_2207_11513.isHereditarilyPrecompact_zavarzinaQuasiMetric`: proof that
  `(UnitCircleExpSet, zavarzinaQuasiMetric)` is hereditarily precompact.
* `Papers.arxiv_2207_11513.zavarzinaShift`: the parity-preserving shift $F(e^{in}) = e^{i(n+2)}$.
* `Papers.arxiv_2207_11513.isNoncontractive_zavarzinaShift`,
  `Papers.arxiv_2207_11513.not_isQuasiIsometry_zavarzinaShift`,
  `Papers.arxiv_2207_11513.theorem_examp`: complete formalization of Theorem .

## Source correspondence

* `Zavarzina_changed.tex`:
  - Section 2, Theorem  (lines 133--176): `UnitCircleExpSet`,
    `zavarzinaQuasiMetric`, `isQuasiMetric_zavarzinaQuasiMetric`,
    `isHereditarilyPrecompact_zavarzinaQuasiMetric`, `zavarzinaShift`,
    `isNoncontractive_zavarzinaShift`, `not_isQuasiIsometry_zavarzinaShift`, `theorem_examp`.

## Formalization Notes

* Line 163 of `Zavarzina_changed.tex` contains the typographical slip `$F(e^{in}) = F(e^{i(n+2)})$`
  for `$F(e^{in}) = e^{i(n+2)}$` (confirmed on lines 170 and 175).
-/

@[expose] public section

namespace Papers.arxiv_2207_11513

section Carrier

/-- The carrier set $X = \{e^{in}\}_{n=1}^\infty \subset \mathbb{C}$ of Theorem . -/
def UnitCircleExpSet : Set ℂ :=
  {z : ℂ | ∃ n : ℕ, 1 ≤ n ∧ z = Complex.exp (Complex.I * (n : ℂ))}

/-- The element $e^{in} \in X$ for $n \ge 1$. -/
noncomputable def unitCircleExp (n : ℕ) (hn : 1 ≤ n) : UnitCircleExpSet :=
  ⟨Complex.exp (Complex.I * (n : ℂ)), ⟨n, hn, rfl⟩⟩

/-- Coercion of `unitCircleExp n hn` to $\mathbb{C}$ is $e^{in}$. -/
@[simp]
lemma coe_unitCircleExp (n : ℕ) (hn : 1 ≤ n) :
    ((unitCircleExp n hn : UnitCircleExpSet) : ℂ) = Complex.exp (Complex.I * (n : ℂ)) := rfl

private lemma norm_exp_I_mul_nat (n : ℕ) : ‖Complex.exp (Complex.I * (n : ℂ))‖ = 1 := by
  rw [Complex.norm_exp]
  simp

private lemma exp_I_mul_nat_injective :
    Function.Injective (fun n : ℕ ↦ Complex.exp (Complex.I * (n : ℂ))) := by
  intro n m hnm
  rw [Complex.exp_eq_exp_iff_exists_int] at hnm
  obtain ⟨k, hk⟩ := hnm
  have him : (n : ℝ) = (m : ℝ) + (k : ℝ) * (2 * Real.pi) := by
    simpa using congrArg Complex.im hk
  by_cases hk0 : k = 0
  · subst hk0
    simp only [Int.cast_zero, zero_mul, add_zero, Nat.cast_inj] at him
    exact him
  · exfalso
    have hk_ne : (k : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hk0
    have hpi : Real.pi = ((n : ℝ) - (m : ℝ)) / (2 * (k : ℝ)) := by
      field_simp [hk_ne]
      linarith
    have hrat : Real.pi = (((n : ℚ) - (m : ℚ)) / (2 * (k : ℚ)) : ℚ) := by
      push_cast
      exact hpi
    exact irrational_pi ⟨((n : ℚ) - (m : ℚ)) / (2 * (k : ℚ)), hrat.symm⟩

/-- The map $n \mapsto e^{in}$ is injective on $\{n \in \mathbb{N} \mid 1 \le n\}$. -/
theorem unitCircleExp_injective {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    (h : unitCircleExp n hn = unitCircleExp m hm) : n = m :=
  exp_I_mul_nat_injective (congrArg Subtype.val h)

/-- The unique positive integer index $n \ge 1$ such that $x = e^{in}$. -/
noncomputable def unitCircleIndex (x : UnitCircleExpSet) : ℕ :=
  x.2.choose

/-- Positivity bound $1 \le \mathrm{idx}(x)$ for every $x \in X$. -/
lemma one_le_unitCircleIndex (x : UnitCircleExpSet) : 1 ≤ unitCircleIndex x :=
  x.2.choose_spec.1

/-- Representation $x = e^{i \cdot \mathrm{idx}(x)}$ for every $x \in X$. -/
lemma coe_eq_exp_unitCircleIndex (x : UnitCircleExpSet) :
    (x : ℂ) = Complex.exp (Complex.I * (unitCircleIndex x : ℂ)) :=
  x.2.choose_spec.2

/-- Every point of $X$ lies on the unit circle $\|x\| = 1$. -/
lemma norm_coe_unitCircleExpSet (x : UnitCircleExpSet) : ‖(x : ℂ)‖ = 1 := by
  rw [coe_eq_exp_unitCircleIndex]
  exact norm_exp_I_mul_nat _

/-- Distance bound $\|x - y\| \le 2$ for any two points $x, y \in X$. -/
lemma norm_sub_le_two_unitCircleExpSet (x y : UnitCircleExpSet) : ‖(x : ℂ) - (y : ℂ)‖ ≤ 2 := by
  calc
    ‖(x : ℂ) - (y : ℂ)‖ ≤ ‖(x : ℂ)‖ + ‖(y : ℂ)‖ := norm_sub_le _ _
    _ = 1 + 1 := by rw [norm_coe_unitCircleExpSet, norm_coe_unitCircleExpSet]
    _ = 2 := by norm_num

/-- Index evaluation on `unitCircleExp n hn`. -/
@[simp]
lemma unitCircleIndex_unitCircleExp {n : ℕ} (hn : 1 ≤ n) :
    unitCircleIndex (unitCircleExp n hn) = n := by
  have heq : Complex.exp (Complex.I * (unitCircleIndex (unitCircleExp n hn) : ℂ)) =
      Complex.exp (Complex.I * (n : ℂ)) :=
    (coe_eq_exp_unitCircleIndex (unitCircleExp n hn)).symm
  exact exp_I_mul_nat_injective heq

/-- Recovering $x = \mathrm{unitCircleExp}(\mathrm{idx}(x), \cdot)$. -/
@[simp]
lemma unitCircleExp_unitCircleIndex (x : UnitCircleExpSet) :
    unitCircleExp (unitCircleIndex x) (one_le_unitCircleIndex x) = x := by
  apply Subtype.ext
  exact (coe_eq_exp_unitCircleIndex x).symm

end Carrier

section QuasiMetric

/-- Zavarzina's asymmetric quasi-metric on $X = \{e^{in}\}_{n=1}^\infty$:
$d(e^{in}, e^{im}) = |e^{in} - e^{im}|$ if $n \equiv m \pmod 2$ and $m \ge n$,
$d(e^{in}, e^{im}) = 2$ if $n = 1$ and $m$ is even, and $d(e^{in}, e^{im}) = 3$ otherwise. -/
noncomputable def zavarzinaQuasiMetric (x y : UnitCircleExpSet) : ℝ :=
  let n := unitCircleIndex x
  let m := unitCircleIndex y
  if n % 2 = m % 2 ∧ n ≤ m then ‖(x : ℂ) - (y : ℂ)‖
  else if n = 1 ∧ m % 2 = 0 then 2
  else 3

/-- Explicit evaluation of `zavarzinaQuasiMetric` on `unitCircleExp n hn` and
`unitCircleExp m hm`. -/
theorem zavarzinaQuasiMetric_unitCircleExp {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) :
    zavarzinaQuasiMetric (unitCircleExp n hn) (unitCircleExp m hm) =
      if n % 2 = m % 2 ∧ n ≤ m then
        ‖Complex.exp (Complex.I * (n : ℂ)) - Complex.exp (Complex.I * (m : ℂ))‖
      else if n = 1 ∧ m % 2 = 0 then 2
      else 3 := by
  simp only [zavarzinaQuasiMetric, unitCircleIndex_unitCircleExp, coe_unitCircleExp]

private lemma zavarzinaQuasiMetric_nonneg (x y : UnitCircleExpSet) :
    0 ≤ zavarzinaQuasiMetric x y := by
  dsimp only [zavarzinaQuasiMetric]
  split_ifs
  · exact norm_nonneg _
  · norm_num
  · norm_num

private lemma zavarzinaQuasiMetric_self (x : UnitCircleExpSet) :
    zavarzinaQuasiMetric x x = 0 := by
  dsimp only [zavarzinaQuasiMetric]
  simp

private lemma zavarzinaQuasiMetric_le_three (x y : UnitCircleExpSet) :
    zavarzinaQuasiMetric x y ≤ 3 := by
  dsimp only [zavarzinaQuasiMetric]
  split_ifs
  · linarith [norm_sub_le_two_unitCircleExpSet x y]
  · norm_num
  · norm_num

private lemma zavarzinaQuasiMetric_eq_zero_iff (x y : UnitCircleExpSet) :
    zavarzinaQuasiMetric x y = 0 ↔ x = y := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ zavarzinaQuasiMetric_self x⟩
  dsimp only [zavarzinaQuasiMetric] at h
  split_ifs at h with h1 h2
  · rw [norm_eq_zero, sub_eq_zero] at h
    exact Subtype.ext h
  · norm_num at h
  · norm_num at h

private lemma two_le_zavarzinaQuasiMetric_of_not_branch1 {x y : UnitCircleExpSet}
    (h : ¬ (unitCircleIndex x % 2 = unitCircleIndex y % 2 ∧
      unitCircleIndex x ≤ unitCircleIndex y)) :
    2 ≤ zavarzinaQuasiMetric x y := by
  dsimp only [zavarzinaQuasiMetric]
  rw [ite_eq_right (fun h1 ↦ absurd h1 h)]
  split_ifs <;> norm_num

private lemma zavarzinaQuasiMetric_triangle (x z y : UnitCircleExpSet) :
    zavarzinaQuasiMetric x y ≤ zavarzinaQuasiMetric x z + zavarzinaQuasiMetric z y := by
  by_cases hxz : x = z
  · subst hxz; simp [zavarzinaQuasiMetric_self]
  by_cases hzy : z = y
  · subst hzy; simp [zavarzinaQuasiMetric_self]
  set n := unitCircleIndex x
  set k := unitCircleIndex z
  set m := unitCircleIndex y
  have h1 := zavarzinaQuasiMetric_nonneg x z
  have h2 := zavarzinaQuasiMetric_nonneg z y
  by_cases hb1 : n % 2 = m % 2 ∧ n ≤ m
  · have hxy : zavarzinaQuasiMetric x y = ‖(x : ℂ) - (y : ℂ)‖ := by
      dsimp only [zavarzinaQuasiMetric]
      exact ite_eq_left hb1
    by_cases hmid : n % 2 = k % 2 ∧ n ≤ k ∧ k ≤ m
    · have hxz_val : zavarzinaQuasiMetric x z = ‖(x : ℂ) - (z : ℂ)‖ := by
        dsimp only [zavarzinaQuasiMetric]
        exact ite_eq_left ⟨hmid.1, hmid.2.1⟩
      have hzy_val : zavarzinaQuasiMetric z y = ‖(z : ℂ) - (y : ℂ)‖ := by
        dsimp only [zavarzinaQuasiMetric]
        exact ite_eq_left ⟨hmid.1.symm.trans hb1.1, hmid.2.2⟩
      rw [hxy, hxz_val, hzy_val]
      exact norm_sub_le_norm_sub_add_norm_sub _ _ _
    · have hnotboth :
          ¬ (n % 2 = k % 2 ∧ n ≤ k) ∨ ¬ (k % 2 = m % 2 ∧ k ≤ m) := by
        by_cases ha : n % 2 = k % 2 ∧ n ≤ k
        · right; intro hb; exact hmid ⟨ha.1, ha.2, hb.2⟩
        · left; exact ha
      have hsum2 : 2 ≤ zavarzinaQuasiMetric x z + zavarzinaQuasiMetric z y := by
        rcases hnotboth with hna | hnb
        · linarith [two_le_zavarzinaQuasiMetric_of_not_branch1 hna]
        · linarith [two_le_zavarzinaQuasiMetric_of_not_branch1 hnb]
      rw [hxy]
      linarith [norm_sub_le_two_unitCircleExpSet x y]
  · by_cases hb2 : n = 1 ∧ m % 2 = 0
    · have hxy : zavarzinaQuasiMetric x y = 2 := by
        dsimp only [zavarzinaQuasiMetric]
        rw [ite_eq_right (fun h ↦ absurd h hb1), ite_eq_left hb2]
      rw [hxy]
      by_cases hxk : n % 2 = k % 2 ∧ n ≤ k
      · have hnotzy1 : ¬ (k % 2 = m % 2 ∧ k ≤ m) := by
          intro hzy1
          exact hb1 ⟨hxk.1.trans hzy1.1, hxk.2.trans hzy1.2⟩
        have hnotzy2 : ¬ (k = 1 ∧ m % 2 = 0) := by
          intro hzy2
          have hk_eq_n : k = n := hzy2.1.trans hb2.1.symm
          have hidx_eq : unitCircleIndex z = unitCircleIndex x := hk_eq_n
          have hzx : z = x := by
            rw [← unitCircleExp_unitCircleIndex z, ← unitCircleExp_unitCircleIndex x]
            simp only [hidx_eq]
          exact hxz hzx.symm
        have hzy_val : zavarzinaQuasiMetric z y = 3 := by
          dsimp only [zavarzinaQuasiMetric]
          rw [ite_eq_right (fun h ↦ absurd h hnotzy1), ite_eq_right (fun h ↦ absurd h hnotzy2)]
        linarith
      · linarith [two_le_zavarzinaQuasiMetric_of_not_branch1 hxk]
    · have hxy : zavarzinaQuasiMetric x y = 3 := by
        dsimp only [zavarzinaQuasiMetric]
        rw [ite_eq_right (fun h ↦ absurd h hb1), ite_eq_right (fun h ↦ absurd h hb2)]
      rw [hxy]
      by_cases hxz1 : n % 2 = k % 2 ∧ n ≤ k
      · by_cases hzy1 : k % 2 = m % 2 ∧ k ≤ m
        · exact absurd ⟨hxz1.1.trans hzy1.1, hxz1.2.trans hzy1.2⟩ hb1
        · by_cases hzy2 : k = 1 ∧ m % 2 = 0
          · have hn1 : n = 1 := by omega
            exact absurd ⟨hn1, hzy2.2⟩ hb2
          · have hzy_val : zavarzinaQuasiMetric z y = 3 := by
              dsimp only [zavarzinaQuasiMetric]
              rw [ite_eq_right (fun h ↦ absurd h hzy1), ite_eq_right (fun h ↦ absurd h hzy2)]
            linarith
      · by_cases hxz2 : n = 1 ∧ k % 2 = 0
        · have hnotzy1 : ¬ (k % 2 = m % 2 ∧ k ≤ m) := by
            intro hzy1
            exact hb2 ⟨hxz2.1, by omega⟩
          have hnotzy2 : ¬ (k = 1 ∧ m % 2 = 0) := by
            intro hzy2; omega
          have hzy_val : zavarzinaQuasiMetric z y = 3 := by
              dsimp only [zavarzinaQuasiMetric]
              rw [ite_eq_right (fun h ↦ absurd h hnotzy1), ite_eq_right (fun h ↦ absurd h hnotzy2)]
          linarith
        · have hxz_val : zavarzinaQuasiMetric x z = 3 := by
            dsimp only [zavarzinaQuasiMetric]
            rw [ite_eq_right (fun h ↦ absurd h hxz1), ite_eq_right (fun h ↦ absurd h hxz2)]
          linarith

/-- `zavarzinaQuasiMetric` is a quasi-metric on `UnitCircleExpSet`
(`Zavarzina_changed.tex`, lines 147--151). -/
theorem isQuasiMetric_zavarzinaQuasiMetric : IsQuasiMetric zavarzinaQuasiMetric := by
  rw [isQuasiMetric_iff]
  exact ⟨zavarzinaQuasiMetric_nonneg, zavarzinaQuasiMetric_self,
    zavarzinaQuasiMetric_triangle, fun _ _ h ↦ (zavarzinaQuasiMetric_eq_zero_iff _ _).mp h⟩

end QuasiMetric

section HereditaryPrecompactness

private lemma exists_parity_net (S : Set UnitCircleExpSet) (p : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ Y : Finset S, ∀ z : S, unitCircleIndex z.1 % 2 = p →
      ∃ c ∈ Y, zavarzinaQuasiMetric c.1 z.1 < ε := by
  classical
  let Sp : Set S := {z : S | unitCircleIndex z.1 % 2 = p}
  let imgSp : Set ℂ := (fun z : S ↦ (z.1 : ℂ)) '' Sp
  have hsub_sphere : imgSp ⊆ Metric.sphere (0 : ℂ) 1 := by
    rintro _ ⟨z, _, rfl⟩
    simp [norm_coe_unitCircleExpSet]
  have htb : TotallyBounded imgSp :=
    (isCompact_sphere (0 : ℂ) 1).totallyBounded.subset hsub_sphere
  obtain ⟨t, ht_fin, ht_cov⟩ :=
    Metric.totallyBounded_iff.mp htb (ε / 2) (half_pos hε)
  let tHit : Finset ℂ := ht_fin.toFinset.filter fun w ↦ ∃ z : S, z ∈ Sp ∧ dist w (z.1 : ℂ) < ε / 2
  let liftCenter : ℂ → Option S := fun w ↦
    if h : ∃ z : S, z ∈ Sp ∧ dist w (z.1 : ℂ) < ε / 2 then some h.choose else none
  let F₀ : Finset S := tHit.biUnion fun w ↦ (liftCenter w).toFinset
  have hF₀_mem : ∀ c ∈ F₀, c ∈ Sp := by
    intro c hc
    obtain ⟨w, hwHit, hcw⟩ := Finset.mem_biUnion.mp hc
    have hex : ∃ z : S, z ∈ Sp ∧ dist w (z.1 : ℂ) < ε / 2 := (Finset.mem_filter.mp hwHit).2
    have hlift : liftCenter w = some hex.choose := by
      dsimp only [liftCenter]
      split_ifs
      rfl
    rw [hlift] at hcw
    simp only [Option.toFinset_some, Finset.mem_singleton] at hcw
    subst hcw
    exact hex.choose_spec.1
  let M : ℕ := F₀.sup fun c ↦ unitCircleIndex c.1
  let liftIdx : ℕ → Option S := fun k ↦
    if h : ∃ z : S, unitCircleIndex z.1 = k then some h.choose else none
  let F₁ : Finset S := (Finset.range (M + 1)).biUnion fun k ↦ (liftIdx k).toFinset
  refine ⟨F₀ ∪ F₁, fun z hzp ↦ ?_⟩
  by_cases hle : unitCircleIndex z.1 ≤ M
  · have hex : ∃ w : S, unitCircleIndex w.1 = unitCircleIndex z.1 := ⟨z, rfl⟩
    have hlift : liftIdx (unitCircleIndex z.1) = some hex.choose := by
      dsimp only [liftIdx]
      split_ifs
      rfl
    refine ⟨hex.choose, Finset.mem_union_right _ (Finset.mem_biUnion.mpr
      ⟨unitCircleIndex z.1, Finset.mem_range.mpr (Nat.lt_succ_of_le hle), by simp [hlift]⟩), ?_⟩
    have heq_idx : unitCircleIndex hex.choose.1 = unitCircleIndex z.1 := hex.choose_spec
    have heq_val : hex.choose.1 = z.1 := by
      apply Subtype.ext
      rw [coe_eq_exp_unitCircleIndex hex.choose.1, coe_eq_exp_unitCircleIndex z.1, heq_idx]
    rw [heq_val, zavarzinaQuasiMetric_self]
    exact hε
  · have hzSp : z ∈ Sp := hzp
    obtain ⟨w, hwt, hzw⟩ := Set.mem_iUnion₂.mp (ht_cov ⟨z, hzSp, rfl⟩)
    have hwz' : dist w (z.1 : ℂ) < ε / 2 := by rw [dist_comm]; exact Metric.mem_ball.mp hzw
    have hex : ∃ u : S, u ∈ Sp ∧ dist w (u.1 : ℂ) < ε / 2 := ⟨z, hzSp, hwz'⟩
    have hwHit : w ∈ tHit := Finset.mem_filter.mpr ⟨ht_fin.mem_toFinset.mpr hwt, hex⟩
    have hlift : liftCenter w = some hex.choose := by
      dsimp only [liftCenter]
      split_ifs
      rfl
    have hcF₀ : hex.choose ∈ F₀ :=
      Finset.mem_biUnion.mpr ⟨w, hwHit, by simp [hlift]⟩
    have hcSp : hex.choose ∈ Sp := hF₀_mem hex.choose hcF₀
    have hc_le_M : unitCircleIndex hex.choose.1 ≤ M :=
      Finset.le_sup (f := fun c : S ↦ unitCircleIndex c.1) hcF₀
    have hc_le_z : unitCircleIndex hex.choose.1 ≤ unitCircleIndex z.1 := by omega
    have hpar : unitCircleIndex hex.choose.1 % 2 = unitCircleIndex z.1 % 2 :=
      hcSp.trans hzp.symm
    have hd_eq : zavarzinaQuasiMetric hex.choose.1 z.1 =
        ‖(hex.choose.1 : ℂ) - (z.1 : ℂ)‖ := by
      dsimp only [zavarzinaQuasiMetric]
      exact ite_eq_left ⟨hpar, hc_le_z⟩
    refine ⟨hex.choose, Finset.mem_union_left _ hcF₀, ?_⟩
    rw [hd_eq, ← dist_eq_norm]
    calc
      dist (hex.choose.1 : ℂ) (z.1 : ℂ) ≤ dist (hex.choose.1 : ℂ) w + dist w (z.1 : ℂ) :=
        dist_triangle _ _ _
      _ = dist w (hex.choose.1 : ℂ) + dist w (z.1 : ℂ) := by rw [dist_comm]
      _ < ε / 2 + ε / 2 := add_lt_add hex.choose_spec.2 hwz'
      _ = ε := add_halves ε

/-- `(UnitCircleExpSet, zavarzinaQuasiMetric)` is hereditarily precompact
(`Zavarzina_changed.tex`, lines 153--161). -/
theorem isHereditarilyPrecompact_zavarzinaQuasiMetric :
    IsHereditarilyPrecompact zavarzinaQuasiMetric := by
  classical
  intro S ε hε
  obtain ⟨Y₀, hY₀⟩ := exists_parity_net S 0 hε
  obtain ⟨Y₁, hY₁⟩ := exists_parity_net S 1 hε
  refine ⟨Y₀ ∪ Y₁, fun z ↦ ?_⟩
  rcases Nat.mod_two_eq_zero_or_one (unitCircleIndex z.1) with hp0 | hp1
  · obtain ⟨c, hc, hcz⟩ := hY₀ z hp0
    exact ⟨c, Finset.mem_union_left _ hc, hcz⟩
  · obtain ⟨c, hc, hcz⟩ := hY₁ z hp1
    exact ⟨c, Finset.mem_union_right _ hc, hcz⟩

end HereditaryPrecompactness

section ShiftAndCounterexample

/-- The parity-preserving shift $F(e^{in}) = e^{i(n+2)}$ on $X = \{e^{in}\}_{n=1}^\infty$
(`Zavarzina_changed.tex`, line 163). -/
noncomputable def zavarzinaShift (x : UnitCircleExpSet) : UnitCircleExpSet :=
  unitCircleExp (unitCircleIndex x + 2) (by omega)

/-- Action of `zavarzinaShift` on basis elements $e^{in}$. -/
@[simp]
theorem zavarzinaShift_unitCircleExp {n : ℕ} (hn : 1 ≤ n) :
    zavarzinaShift (unitCircleExp n hn) = unitCircleExp (n + 2) (by omega) := by
  simp only [zavarzinaShift, unitCircleIndex_unitCircleExp]

/-- Index of `zavarzinaShift x`: $\mathrm{idx}(F(x)) = \mathrm{idx}(x) + 2$. -/
@[simp]
lemma unitCircleIndex_zavarzinaShift (x : UnitCircleExpSet) :
    unitCircleIndex (zavarzinaShift x) = unitCircleIndex x + 2 := by
  simp only [zavarzinaShift, unitCircleIndex_unitCircleExp]

/-- `zavarzinaShift` preserves Euclidean distances: $\|F(x) - F(y)\| = \|x - y\|$. -/
lemma norm_sub_zavarzinaShift (x y : UnitCircleExpSet) :
    ‖(zavarzinaShift x : ℂ) - (zavarzinaShift y : ℂ)‖ = ‖(x : ℂ) - (y : ℂ)‖ := by
  have hx : (zavarzinaShift x : ℂ) = Complex.exp (Complex.I * 2) * (x : ℂ) := by
    rw [zavarzinaShift, coe_unitCircleExp, coe_eq_exp_unitCircleIndex x]
    push_cast
    rw [mul_add, Complex.exp_add, mul_comm]
  have hy : (zavarzinaShift y : ℂ) = Complex.exp (Complex.I * 2) * (y : ℂ) := by
    rw [zavarzinaShift, coe_unitCircleExp, coe_eq_exp_unitCircleIndex y]
    push_cast
    rw [mul_add, Complex.exp_add, mul_comm]
  rw [hx, hy, ← mul_sub, norm_mul]
  have hnorm2 : ‖Complex.exp (Complex.I * 2)‖ = 1 := by
    simpa using norm_exp_I_mul_nat 2
  rw [hnorm2, one_mul]

/-- The shift $F(e^{in}) = e^{i(n+2)}$ is non-contractive with respect to `zavarzinaQuasiMetric`:
$d(x, y) \le d(F(x), F(y))$ for all $x, y \in X$ (`Zavarzina_changed.tex`, lines 164--173). -/
theorem isNoncontractive_zavarzinaShift :
    IsNoncontractive zavarzinaQuasiMetric zavarzinaShift := by
  intro x y
  have hne1 : unitCircleIndex (zavarzinaShift x) ≠ 1 := by
    rw [unitCircleIndex_zavarzinaShift]
    have := one_le_unitCircleIndex x
    omega
  by_cases hb1 :
      unitCircleIndex (zavarzinaShift x) % 2 = unitCircleIndex (zavarzinaShift y) % 2 ∧
        unitCircleIndex (zavarzinaShift x) ≤ unitCircleIndex (zavarzinaShift y)
  · have hb1' : unitCircleIndex x % 2 = unitCircleIndex y % 2 ∧
        unitCircleIndex x ≤ unitCircleIndex y := by
      rw [unitCircleIndex_zavarzinaShift, unitCircleIndex_zavarzinaShift] at hb1
      omega
    have hF : zavarzinaQuasiMetric (zavarzinaShift x) (zavarzinaShift y) =
        ‖(zavarzinaShift x : ℂ) - (zavarzinaShift y : ℂ)‖ := by
      dsimp only [zavarzinaQuasiMetric]
      exact ite_eq_left hb1
    have h0 : zavarzinaQuasiMetric x y = ‖(x : ℂ) - (y : ℂ)‖ := by
      dsimp only [zavarzinaQuasiMetric]
      exact ite_eq_left hb1'
    rw [hF, h0, norm_sub_zavarzinaShift]
  · have hF : zavarzinaQuasiMetric (zavarzinaShift x) (zavarzinaShift y) = 3 := by
      dsimp only [zavarzinaQuasiMetric]
      rw [ite_eq_right (fun h ↦ absurd h hb1), ite_eq_right (fun h ↦ absurd h.1 hne1)]
    rw [hF]
    exact zavarzinaQuasiMetric_le_three x y

/-- The shift $F(e^{in}) = e^{i(n+2)}$ is not an isometry:
$d(F(e^i), F(e^{2i})) = d(e^{3i}, e^{4i}) = 3 > 2 = d(e^i, e^{2i})$
(`Zavarzina_changed.tex`, lines 174--175). -/
theorem not_isQuasiIsometry_zavarzinaShift :
    ¬ IsQuasiIsometry zavarzinaQuasiMetric zavarzinaShift := by
  intro hiso
  let e1 := unitCircleExp 1 le_rfl
  let e2 := unitCircleExp 2 (by omega)
  have heq := hiso e1 e2
  have hd12 : zavarzinaQuasiMetric e1 e2 = 2 := by
    simp only [e1, e2, zavarzinaQuasiMetric_unitCircleExp]
    norm_num
  have hd34 : zavarzinaQuasiMetric (zavarzinaShift e1) (zavarzinaShift e2) = 3 := by
    simp only [e1, e2, zavarzinaShift_unitCircleExp, zavarzinaQuasiMetric_unitCircleExp]
    norm_num
  rw [hd34, hd12] at heq
  norm_num at heq

/-- **Main Theorem 1** (, `Zavarzina_changed.tex`, lines 133--135): There exist a
hereditarily precompact quasi-metric space $(X, d)$ and a non-contractive mapping $F : X \to X$
which is not an isometry. -/
theorem theorem_examp :
    ∃ (X : Type) (d : X → X → ℝ) (F : X → X),
      IsQuasiMetric d ∧ IsHereditarilyPrecompact d ∧
      IsNoncontractive d F ∧ ¬ IsQuasiIsometry d F :=
  ⟨UnitCircleExpSet, zavarzinaQuasiMetric, zavarzinaShift,
    isQuasiMetric_zavarzinaQuasiMetric, isHereditarilyPrecompact_zavarzinaQuasiMetric,
    isNoncontractive_zavarzinaShift, not_isQuasiIsometry_zavarzinaShift⟩

end ShiftAndCounterexample

end Papers.arxiv_2207_11513
