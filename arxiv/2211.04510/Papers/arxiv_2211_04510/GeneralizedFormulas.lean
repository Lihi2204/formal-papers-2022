module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ruihua Fan, Pengfei Zhang, Yingfei Gu,
   "Generalized Real-space Chern Number Formula and Entanglement Hamiltonian", arXiv:2211.04510
   (v1), https://arxiv.org/abs/2211.04510, DOI: https://doi.org/10.21468/SciPostPhys.15.6.249.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_04510.FourQuadrantLemma
import Mathlib.Data.Nat.Choose.Sum
import Papers.arxiv_2211_04510.ExpDecayOperators

/-!
# Generalized Real-Space Chern Number Formulas and Recurrences

Derives the coupled recurrence relations for $\alpha_3(m, n)$ and $\alpha_2(m, n)$ (Appendix A,
Eqs. A.6–A.12) and evaluates them in closed form (Eqs. 2.8–2.9, A.1–A.2).

## Main declarations

- `alphaThree_rec`: $\alpha_3(m, n) = \alpha_3(m - 1, n) - \alpha_3(m - 1, n + 1)$ for
  $m > 1, n \ge 1$ (Eq. A.6).
- `alphaThree_row_one`, `alphaThree_row_one_symm`: binomial boundary expansions for
  $\alpha_3(m, 1)$ (Eq. A.7).
- `alphaTwo_two_chern_sum`, `alphaTwo_row_one`, `alphaTwo_row_one_even`: coupled four-quadrant
  and cyclic recurrences for $\alpha_2$ (Eqs. A.9, A.10, A.12).
- `alphaThree_alphaTwo_rel`: $(m + n + 1) \alpha_3(m, n) = 3 \alpha_2(m, n)$ for all $m, n \ge 1$
  (Eq. A.11).
- `alphaThree_eq`: $\alpha_3(m, n) = \frac{6 m! n!}{(m + n + 1)!} \nu(P)$ for all $m, n \ge 1$
  (Eqs. 2.8, A.1).
- `alphaTwo_eq`: $\alpha_2(m, n) = \frac{2 m! n!}{(m + n)!} \nu(P)$ for all $m, n \ge 1$
  (Eqs. 2.9, A.2).
- `alphaThree_finite_reassignment`, `alphaTwo_finite_reassignment`: topological invariance under
  finite site reassignment.

## Source correspondence

`main.tex`, Section 2.2 (Eqs. 2.8–2.9) and Appendix A
(, Eqs. A.1–A.12).

## Formalization notes

- In `main.tex` (Eq. A.6, line 743), the side condition is printed
  as $n > 1$, whereas the recurrence steps $m \mapsto m - 1$ (and is applied at $n = 1$ on line
  745); `alphaThree_rec` is proved for all $m \ge 1$ and $n \ge 1$.
- In `main.tex` (Eq. A.9, line 775), the first binomial sum swaps
  the indices of $\alpha_2(n, j)$ to $\alpha_2(j, n)$ (and identifies the rotated four-quadrant
  branch with $\alpha_2(m, j)$); both forms coincide once $\alpha_2$ is evaluated (`alphaTwo_eq`
  and `alphaTwo_two_chern_sum`).
-/

public section

noncomputable section

open Complex Filter Topology InnerProductSpace Finset
open scoped ENNReal NNReal InnerProductSpace lp

namespace Papers.arxiv_2211_04510

/-! ### Algebraic, trace-class, and trace-cycling helpers -/

section Helpers

private lemma clm_pow_sub_pow_sum {σ : Type*}
    {A B C : SingleParticleHilbert σ →L[ℂ] SingleParticleHilbert σ} (hAB : A = C + B) :
    ∀ k : ℕ, A ^ k - B ^ k = ∑ j ∈ Finset.range k, B ^ j * C * A ^ (k - 1 - j) := by
  intro k
  have hC : A - B = C := by rw [hAB]; exact add_sub_cancel_right C B
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, Nat.add_sub_cancel]
    have hshift : ∀ j ∈ Finset.range k,
        B ^ j * C * A ^ (k - j) = (B ^ j * C * A ^ (k - 1 - j)) * A := fun j hj ↦ by
      have hj' := Finset.mem_range.mp hj
      rw [show k - j = (k - 1 - j) + 1 by omega, pow_succ]; simp only [mul_assoc]
    rw [Finset.sum_congr rfl hshift, ← Finset.sum_mul, ← ih]
    simp only [Nat.sub_self, pow_zero, mul_one, pow_succ]
    rw [← hC]; simp only [sub_mul, mul_sub]; abel

private lemma isTraceClassOp_finset_sum {σ ι : Type*} (s : Finset ι)
    (f : ι → SingleParticleHilbert σ →L[ℂ] SingleParticleHilbert σ)
    (hf : ∀ i ∈ s, IsTraceClassOp (f i)) : IsTraceClassOp (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using IsTraceClassOp.zero
  | @insert a s has ih =>
    rw [Finset.sum_insert has]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma operatorTrace_finset_sum {σ ι : Type*} (s : Finset ι)
    (f : ι → SingleParticleHilbert σ →L[ℂ] SingleParticleHilbert σ)
    (hf : ∀ i ∈ s, IsTraceClassOp (f i)) :
    (∑ i ∈ s, f i).operatorTrace = ∑ i ∈ s, (f i).operatorTrace := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
    have hs : ∀ i ∈ s, IsTraceClassOp (f i) := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    rw [Finset.sum_insert has, Finset.sum_insert has,
      operatorTrace_add (hf a (Finset.mem_insert_self a s)) (isTraceClassOp_finset_sum s f hs),
      ih hs]

private lemma P_op_mul_P_op_left {σ : Type*} [Fintype σ] (P : GappedProjector σ)
    (A : SingleParticleHilbert σ →L[ℂ] SingleParticleHilbert σ) : P.op * (P.op * A) = P.op * A := by
  rw [← mul_assoc, P.isIdempotent]

private lemma P_mul_sectorProj {σ : Type*} [Fintype σ] (P : GappedProjector σ) (U : Set (ℤ × ℤ)) :
    P.op * (P.op * spatialProj U * P.op) = P.op * spatialProj U * P.op ∧
      (P.op * spatialProj U * P.op) * P.op = P.op * spatialProj U * P.op :=
  ⟨by simp only [mul_assoc, P_op_mul_P_op_left], by simp only [mul_assoc, P.isIdempotent]⟩

private lemma P_mul_pow_eq {σ : Type*} [Fintype σ] (P : GappedProjector σ)
    {W : SingleParticleHilbert σ →L[ℂ] SingleParticleHilbert σ}
    (hPW : P.op * W = W ∧ W * P.op = W) :
    ∀ {k : ℕ}, 1 ≤ k → P.op * W ^ k = W ^ k ∧ W ^ k * P.op = W ^ k := by
  intro k hk; obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  exact ⟨by rw [pow_succ', ← mul_assoc, hPW.1], by rw [pow_succ, mul_assoc, hPW.2]⟩

private lemma hasExpDecay_P_spatialProj_P {σ : Type*} [Fintype σ] (P : GappedProjector σ)
    (U : Set (ℤ × ℤ)) : HasExpDecay (P.op * spatialProj U * P.op) :=
  ((hasExpDecay_gappedProjector P).mul (hasExpDecay_spatialProj U)).mul
    (hasExpDecay_gappedProjector P)

private lemma P_sub_pow_eq {σ : Type*} [Fintype σ] (P : GappedProjector σ)
    (Y : SingleParticleHilbert σ →L[ℂ] SingleParticleHilbert σ)
    (hPY : P.op * Y = Y ∧ Y * P.op = Y) {m : ℕ} (hm : 1 ≤ m) :
    (P.op - Y) ^ m = P.op + ∑ j ∈ Finset.Icc 1 m, ((-1 : ℂ) ^ j * (m.choose j : ℂ)) • Y ^ j := by
  have hP_pow : ∀ k : ℕ, 1 ≤ k → P.op ^ k = P.op := by
    intro k hk; induction k with
    | zero => omega
    | succ k ih =>
      cases k with | zero => simp | succ k => rw [pow_succ, ih (by omega), P.isIdempotent]
  have hY_pow_P : ∀ b a : ℕ, 1 ≤ b → Y ^ b * P.op ^ a = Y ^ b := fun b a hb ↦ by
    cases a with
    | zero => simp
    | succ a => rw [hP_pow (a + 1) (Nat.succ_pos a), (P_mul_pow_eq P hPY hb).2]
  have hmul_nat : ∀ (A : SingleParticleHilbert σ →L[ℂ] SingleParticleHilbert σ) (n : ℕ),
      A * (n : _) = (n : ℂ) • A := by
    intro A n
    induction n with | zero => simp | succ n ih => simp [Nat.cast_succ, mul_add, ih, add_smul]
  have hcomm : Commute (-Y) P.op := by
    change (-Y) * P.op = P.op * (-Y); rw [neg_mul, mul_neg, hPY.1, hPY.2]
  rw [sub_eq_add_neg, add_comm, hcomm.add_pow, Finset.sum_range_succ']
  simp only [Nat.sub_zero, pow_zero, one_mul, Nat.choose_zero_right, Nat.cast_one, mul_one,
    hP_pow m hm]
  rw [add_comm _ P.op]; congr 1
  rw [← Finset.Ico_succ_right_eq_Icc, Finset.sum_Ico_eq_sum_range]
  simp only [Order.succ_eq_add_one, Nat.add_sub_cancel]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [add_comm 1 j, ← neg_one_smul ℂ Y, smul_pow, smul_mul_assoc,
    hY_pow_P (j + 1) (m - (j + 1)) (Nat.succ_pos j), hmul_nat, smul_smul,
    mul_comm (m.choose (j + 1) : ℂ)]

private lemma comm_P_sub_pow_left {σ : Type*} [Fintype σ] (P : GappedProjector σ)
    (Y X : SingleParticleHilbert σ →L[ℂ] SingleParticleHilbert σ)
    (hPY : P.op * Y = Y ∧ Y * P.op = Y) (hPX : P.op * X = X ∧ X * P.op = X)
    {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    (P.op - Y) ^ m * X ^ n - X ^ n * (P.op - Y) ^ m =
      ∑ j ∈ Finset.Icc 1 m,
        ((-1 : ℂ) ^ j * (m.choose j : ℂ)) • (Y ^ j * X ^ n - X ^ n * Y ^ j) := by
  have hPXn := P_mul_pow_eq P hPX hn
  rw [P_sub_pow_eq P Y hPY hm, add_mul, mul_add, Finset.sum_mul, Finset.mul_sum, hPXn.1, hPXn.2]
  have hcancel : X ^ n + ∑ x ∈ Finset.Icc 1 m, ((-1 : ℂ) ^ x * (m.choose x : ℂ)) • Y ^ x * X ^ n -
      (X ^ n + ∑ x ∈ Finset.Icc 1 m, X ^ n * ((-1 : ℂ) ^ x * (m.choose x : ℂ)) • Y ^ x) =
      (∑ x ∈ Finset.Icc 1 m, ((-1 : ℂ) ^ x * (m.choose x : ℂ)) • (Y ^ x * X ^ n)) -
      (∑ x ∈ Finset.Icc 1 m, ((-1 : ℂ) ^ x * (m.choose x : ℂ)) • (X ^ n * Y ^ x)) := by
    simp only [smul_mul_assoc, mul_smul_comm]; abel
  rw [hcancel, ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun j _ ↦ (smul_sub _ _ _).symm

private lemma isTraceClassOp_spatialProj_triple_expDecay {σ : Type*} [Finite σ]
    (S : SectorPartition) {T₁ T₂ : SingleParticleHilbert σ →L[ℂ] SingleParticleHilbert σ}
    (hT₁ : HasExpDecay T₁) (hT₂ : HasExpDecay T₂) :
    IsTraceClassOp (spatialProj S.A * T₁ * spatialProj S.B * T₂ * spatialProj S.C) := by
  obtain ⟨M₁, r₁, hM₁, hr₁, dT₁⟩ := (hasExpDecay_def T₁).mp hT₁
  obtain ⟨M₂, r₂, hM₂, hr₂, dT₂⟩ := (hasExpDecay_def T₂).mp hT₂
  set r₀ : ℝ := min r₁ r₂
  set r : ℝ := (S.sepConst / 2) * r₀
  have hr₀ : 0 < r₀ := lt_min hr₁ hr₂
  have hr : 0 < r := mul_pos (half_pos S.sepConst_pos) hr₀
  have hZ_sum : Summable fun l : LatticeSite σ ↦ Real.exp (-r * latNorm l.1) :=
    summable_exp_neg_latNorm_site hr
  set Z : ℝ := ∑' l : LatticeSite σ, Real.exp (-r * latNorm l.1)
  have hZ_nonneg : 0 ≤ Z := tsum_nonneg fun _ ↦ Real.exp_nonneg _
  refine isTraceClassOp_of_matrix_exp_decay (M := M₁ * M₂ * Z) hr fun j k ↦ ?_
  have hmul : ⟪siteBasis j, ((spatialProj S.A * T₁ * spatialProj S.B * T₂ * spatialProj S.C :
      SingleParticleHilbert σ →L[ℂ] SingleParticleHilbert σ) (siteBasis k))⟫_ℂ =
      ⟪spatialProj S.A (siteBasis j),
        ((T₁ * spatialProj S.B * T₂ : SingleParticleHilbert σ →L[ℂ] SingleParticleHilbert σ)
          (spatialProj S.C (siteBasis k)))⟫_ℂ := by
    simp only [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]
    exact (inner_spatialProj_left S.A (siteBasis j) _).symm
  have hmid : ⟪siteBasis j, ((T₁ * spatialProj S.B * T₂ :
      SingleParticleHilbert σ →L[ℂ] SingleParticleHilbert σ) (siteBasis k))⟫_ℂ =
      ∑' l : LatticeSite σ, @ite _ (l.1 ∈ S.B) (Classical.propDecidable _)
        (⟪siteBasis j, T₁ (siteBasis l)⟫_ℂ * ⟪siteBasis l, T₂ (siteBasis k)⟫_ℂ) 0 := by
    let f : SingleParticleHilbert σ →L[ℂ] ℂ :=
      (innerSL ℂ (siteBasis j)).comp (T₁ * spatialProj S.B)
    have hmap := ((siteHilbertBasis σ).hasSum_repr (T₂ (siteBasis k))).map f f.continuous
    have hval : f (T₂ (siteBasis k)) = ⟪siteBasis j, ((T₁ * spatialProj S.B * T₂ :
        SingleParticleHilbert σ →L[ℂ] SingleParticleHilbert σ) (siteBasis k))⟫_ℂ := by
      simp [f, ContinuousLinearMap.mul_def]
    rw [← hval, ← hmap.tsum_eq]
    refine tsum_congr fun l ↦ ?_
    dsimp only [Function.comp_apply, f]
    rw [map_smul, smul_eq_mul, (siteHilbertBasis σ).repr_apply_apply, siteHilbertBasis_apply,
      ContinuousLinearMap.comp_apply, innerSL_apply_apply, ContinuousLinearMap.mul_def,
      ContinuousLinearMap.comp_apply, spatialProj_siteBasis S.B l]
    split_ifs <;> simp [mul_comm]
  rw [hmul, spatialProj_siteBasis S.A j, spatialProj_siteBasis S.C k]
  split_ifs with hj hk
  · rw [hmid]
    have hterm : ∀ l : LatticeSite σ, ‖@ite _ (l.1 ∈ S.B) (Classical.propDecidable _)
          (⟪siteBasis j, T₁ (siteBasis l)⟫_ℂ * ⟪siteBasis l, T₂ (siteBasis k)⟫_ℂ) 0‖ ≤
        (M₁ * M₂ * Real.exp (-r * (latNorm j.1 + latNorm k.1))) * Real.exp (-r * latNorm l.1) := by
      intro l; split_ifs with hl
      · rw [norm_mul]
        refine (mul_le_mul (dT₁ j l) (dT₂ l k) (norm_nonneg _) (by positivity)).trans ?_
        have hsep := S.triple_sep j.1 hj l.1 hl k.1 hk
        have htri : latDist k.1 j.1 ≤ latDist j.1 l.1 + latDist l.1 k.1 := by
          rw [latDist_comm]; exact latDist_triangle j.1 l.1 k.1
        have hr1 : r₀ ≤ r₁ := min_le_left _ _; have hr2 : r₀ ≤ r₂ := min_le_right _ _
        have hd1 : 0 ≤ latDist j.1 l.1 := latDist_nonneg _ _
        have hd2 : 0 ≤ latDist l.1 k.1 := latDist_nonneg _ _
        calc M₁ * Real.exp (-r₁ * latDist j.1 l.1) * (M₂ * Real.exp (-r₂ * latDist l.1 k.1))
            = M₁ * M₂ * Real.exp (-(r₁ * latDist j.1 l.1 + r₂ * latDist l.1 k.1)) := by
              rw [mul_mul_mul_comm, ← Real.exp_add]; ring_nf
          _ ≤ M₁ * M₂ * Real.exp (-r * (latNorm j.1 + latNorm l.1 + latNorm k.1)) := by
              refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
              dsimp only [r]; nlinarith
          _ = (M₁ * M₂ * Real.exp (-r * (latNorm j.1 + latNorm k.1))) *
                Real.exp (-r * latNorm l.1) := by
              rw [show -r * (latNorm j.1 + latNorm l.1 + latNorm k.1) =
                -r * (latNorm j.1 + latNorm k.1) + -r * latNorm l.1 by ring, Real.exp_add]; ring
      · rw [norm_zero]; positivity
    have hsum_norm : Summable fun l : LatticeSite σ ↦
        ‖@ite _ (l.1 ∈ S.B) (Classical.propDecidable _)
          (⟪siteBasis j, T₁ (siteBasis l)⟫_ℂ * ⟪siteBasis l, T₂ (siteBasis k)⟫_ℂ) 0‖ :=
      (hZ_sum.mul_left _).of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm
    refine (norm_tsum_le_tsum_norm hsum_norm).trans
      ((hsum_norm.tsum_le_tsum hterm (hZ_sum.mul_left _)).trans_eq ?_)
    rw [tsum_mul_left]; dsimp only [Z]; ring
  · simp only [map_zero, inner_zero_right, norm_zero]; positivity
  · simp only [inner_zero_left, norm_zero]; positivity
  · simp only [inner_zero_left, norm_zero]; positivity

private lemma isTraceClassOp_ZXmY {σ : Type*} [Fintype σ] (P : GappedProjector σ)
    (S : SectorPartition) {m : ℕ} (hm : 1 ≤ m) :
    IsTraceClassOp ((P.op * spatialProj S.C * P.op) * (P.op * spatialProj S.A * P.op) ^ m *
      (P.op * spatialProj S.B * P.op)) := by
  let X := P.op * spatialProj S.A * P.op
  let Y := P.op * spatialProj S.B * P.op
  let Z := P.op * spatialProj S.C * P.op
  have hid : Z * X ^ m * Y = (Z * X ^ m - X ^ m * Z) * Y + X ^ m * (Z * Y - Y * Z) +
      X ^ m * Y * Z := by simp only [sub_mul, mul_sub, mul_assoc]; abel
  have hZX : IsTraceClassOp (Z * X ^ m - X ^ m * Z) := by
    have h := isTraceClassOp_comm_sector_pow P S.rotate.rotate 1 m
    simpa only [SectorPartition.rotate_A, SectorPartition.rotate_B,
      SectorPartition.rotate_C, pow_one] using h
  have hZY : IsTraceClassOp (Z * Y - Y * Z) := by
    simpa only [SectorPartition.rotate_A, SectorPartition.rotate_B, neg_sub] using
      (isTraceClassOp_comm_sector P S.rotate).neg
  have hXmYZ : IsTraceClassOp (X ^ m * Y * Z) := by
    simpa only [pow_one] using isTraceClassOp_triple_sector_pow P S hm le_rfl
  change IsTraceClassOp (Z * X ^ m * Y)
  rw [hid]; exact ((hZX.mul_right Y).add (hZY.mul_left (X ^ m))).add hXmYZ

private lemma isTraceClassOp_YXmZ {σ : Type*} [Fintype σ] (P : GappedProjector σ)
    (S : SectorPartition) {m : ℕ} (hm : 1 ≤ m) :
    IsTraceClassOp ((P.op * spatialProj S.B * P.op) * (P.op * spatialProj S.A * P.op) ^ m *
      (P.op * spatialProj S.C * P.op)) := by
  let X := P.op * spatialProj S.A * P.op
  let Y := P.op * spatialProj S.B * P.op
  let Z := P.op * spatialProj S.C * P.op
  have hid : Y * X ^ m * Z = Y * (X ^ m * Z - Z * X ^ m) + (Y * Z - Z * Y) * X ^ m +
      Z * Y * X ^ m := by simp only [sub_mul, mul_sub, mul_assoc]; abel
  have hXZ : IsTraceClassOp (X ^ m * Z - Z * X ^ m) := by
    have h := (isTraceClassOp_comm_sector_pow P S.rotate.rotate 1 m).neg
    simpa only [SectorPartition.rotate_A, SectorPartition.rotate_B,
      SectorPartition.rotate_C, pow_one, neg_sub] using h
  have hYZ : IsTraceClassOp (Y * Z - Z * Y) := by
    simpa only [SectorPartition.rotate_A, SectorPartition.rotate_B] using
      isTraceClassOp_comm_sector P S.rotate
  have hZYXm : IsTraceClassOp (Z * Y * X ^ m) := by
    have h := isTraceClassOp_triple_sector_pow P S.reflect (le_rfl : 1 ≤ 1) hm
    simpa only [SectorPartition.reflect_A, SectorPartition.reflect_B,
      SectorPartition.reflect_C, pow_one] using h
  change IsTraceClassOp (Y * X ^ m * Z)
  rw [hid]; exact ((hXZ.mul_left Y).add (hYZ.mul_right (X ^ m))).add hZYXm

private lemma operatorTrace_ZnXmY_sub_YXmZn {σ : Type*} [Fintype σ] (P : GappedProjector σ)
    (S : SectorPartition) {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    let X := P.op * spatialProj S.A * P.op
    let Y := P.op * spatialProj S.B * P.op
    let Z := P.op * spatialProj S.C * P.op
    IsTraceClassOp (Z ^ n * X ^ m * Y) ∧ IsTraceClassOp (Y * X ^ m * Z ^ n) ∧
    (Z ^ n * X ^ m * Y - Y * X ^ m * Z ^ n).operatorTrace =
      (X ^ m * Y * Z ^ n - Z ^ n * Y * X ^ m).operatorTrace := by
  intro X Y Z
  obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  obtain ⟨n', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have hP := hasExpDecay_gappedProjector P
  have hXm' : HasExpDecay (P.op * X ^ m' * P.op) :=
    (hP.mul ((hasExpDecay_P_spatialProj_P P S.A).pow m')).mul hP
  have htc_ZXmY := isTraceClassOp_ZXmY P S hm
  have htc_YXmZ := isTraceClassOp_YXmZ P S hm
  have htc_ZnXmY_all : ∀ k : ℕ, 1 ≤ k → IsTraceClassOp (Z ^ k * X ^ (m' + 1) * Y) := by
    intro k hk; obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    rw [show Z ^ (k' + 1) * X ^ (m' + 1) * Y = Z ^ k' * (Z * X ^ (m' + 1) * Y) by
      rw [pow_succ Z k']; simp only [mul_assoc]]
    exact htc_ZXmY.mul_left _
  have htc_YXmZn_all : ∀ k : ℕ, 1 ≤ k → IsTraceClassOp (Y * X ^ (m' + 1) * Z ^ k) := by
    intro k hk; obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    rw [show Y * X ^ (m' + 1) * Z ^ (k' + 1) = (Y * X ^ (m' + 1) * Z) * Z ^ k' by
      rw [pow_succ' Z k']; simp only [mul_assoc]]
    exact htc_YXmZ.mul_right _
  have htcA1 : IsTraceClassOp (X ^ (m' + 1) * Y * Z) := by
    simpa only [pow_one] using isTraceClassOp_triple_sector_pow P S hm (le_rfl : 1 ≤ 1)
  have htcB1 : IsTraceClassOp (Z * Y * X ^ (m' + 1)) := by
    simpa only [SectorPartition.reflect_A, SectorPartition.reflect_B, SectorPartition.reflect_C,
      pow_one] using isTraceClassOp_triple_sector_pow P S.reflect (le_rfl : 1 ≤ 1) hm
  have h1_base : (Z * X ^ (m' + 1) * Y).operatorTrace = (X ^ (m' + 1) * Y * Z).operatorTrace := by
    rw [mul_assoc Z]
    refine operatorTrace_P_spatialProj_P_mul_comm P S.C (X ^ (m' + 1) * Y) ?_ ?_
    · rw [show spatialProj S.C * P.op * (X ^ (m' + 1) * Y) = (spatialProj S.C * P.op *
          spatialProj S.A * (P.op * X ^ m' * P.op) * spatialProj S.B) * P.op by
        rw [pow_succ']; dsimp only [X, Y]; simp only [mul_assoc, P_op_mul_P_op_left]]
      have htc := isTraceClassOp_spatialProj_triple_expDecay S.rotate.rotate hP hXm'
      simp only [SectorPartition.rotate_A, SectorPartition.rotate_B,
        SectorPartition.rotate_C] at htc
      exact htc.mul_right P.op
    · rw [show (X ^ (m' + 1) * Y) * P.op * spatialProj S.C = P.op * (spatialProj S.A *
          (P.op * X ^ m' * P.op) * spatialProj S.B * P.op * spatialProj S.C) by
        rw [pow_succ']; dsimp only [X, Y]; simp only [mul_assoc, P_op_mul_P_op_left]]
      exact (isTraceClassOp_spatialProj_triple_expDecay S hXm' hP).mul_left P.op
  have h2_base : (Y * X ^ (m' + 1) * Z).operatorTrace = (Z * Y * X ^ (m' + 1)).operatorTrace := by
    rw [mul_assoc Z Y]
    refine (operatorTrace_P_spatialProj_P_mul_comm P S.C (Y * X ^ (m' + 1)) ?_ ?_).symm
    · rw [show spatialProj S.C * P.op * (Y * X ^ (m' + 1)) = (spatialProj S.C * P.op *
          spatialProj S.B * (P.op * X ^ m' * P.op) * spatialProj S.A) * P.op by
        rw [pow_succ]; dsimp only [X, Y]; simp only [mul_assoc, P_op_mul_P_op_left]]
      have htc := isTraceClassOp_spatialProj_triple_expDecay S.reflect hP hXm'
      simp only [SectorPartition.reflect_A, SectorPartition.reflect_B,
        SectorPartition.reflect_C] at htc
      exact htc.mul_right P.op
    · rw [show (Y * X ^ (m' + 1)) * P.op * spatialProj S.C = P.op * (spatialProj S.B *
          (P.op * X ^ m' * P.op) * spatialProj S.A * P.op * spatialProj S.C) by
        rw [pow_succ]; dsimp only [X, Y]; simp only [mul_assoc, P_op_mul_P_op_left]]
      have htc := isTraceClassOp_spatialProj_triple_expDecay S.reflect.rotate hXm' hP
      simp only [SectorPartition.rotate_A, SectorPartition.rotate_B, SectorPartition.rotate_C,
        SectorPartition.reflect_A, SectorPartition.reflect_B, SectorPartition.reflect_C] at htc
      exact htc.mul_left P.op
  have htc_ZnXmY := htc_ZnXmY_all (n' + 1) hn
  have htc_YXmZn := htc_YXmZn_all (n' + 1) hn
  refine ⟨htc_ZnXmY, htc_YXmZn, ?_⟩
  have htc_core := isTraceClassOp_triple_sector_pow P S hm hn
  have htc_core_bwd : IsTraceClassOp (Z ^ (n' + 1) * Y * X ^ (m' + 1)) := by
    simpa only [SectorPartition.reflect_A, SectorPartition.reflect_B,
      SectorPartition.reflect_C] using isTraceClassOp_triple_sector_pow P S.reflect hn hm
  rw [operatorTrace_sub htc_ZnXmY htc_YXmZn, operatorTrace_sub htc_core htc_core_bwd]
  cases n' with
  | zero => simp only [zero_add, pow_one]; rw [h1_base, h2_base]
  | succ n'' =>
    have htcA2 := htc_ZnXmY_all (n'' + 1) (Nat.succ_pos n'')
    have htcB2 := htc_YXmZn_all (n'' + 1) (Nat.succ_pos n'')
    have h1 : (Z ^ (n'' + 1 + 1) * X ^ (m' + 1) * Y).operatorTrace =
        (X ^ (m' + 1) * Y * Z ^ (n'' + 1 + 1)).operatorTrace := by
      rw [show Z ^ (n'' + 1 + 1) * X ^ (m' + 1) * Y = Z * (Z ^ (n'' + 1) * X ^ (m' + 1) * Y) by
        rw [pow_succ' Z (n'' + 1)]; simp only [mul_assoc], operatorTrace_mul_comm htcA2 Z,
        show (Z ^ (n'' + 1) * X ^ (m' + 1) * Y) * Z = Z ^ (n'' + 1) * (X ^ (m' + 1) * Y * Z) by
          simp only [mul_assoc], operatorTrace_mul_comm htcA1 (Z ^ (n'' + 1)),
        show (X ^ (m' + 1) * Y * Z) * Z ^ (n'' + 1) = X ^ (m' + 1) * Y * Z ^ (n'' + 1 + 1) by
          rw [pow_succ' Z (n'' + 1)]; simp only [mul_assoc]]
    have h2 : (Y * X ^ (m' + 1) * Z ^ (n'' + 1 + 1)).operatorTrace =
        (Z ^ (n'' + 1 + 1) * Y * X ^ (m' + 1)).operatorTrace := by
      rw [show Y * X ^ (m' + 1) * Z ^ (n'' + 1 + 1) = (Y * X ^ (m' + 1) * Z ^ (n'' + 1)) * Z by
        rw [pow_succ Z (n'' + 1)]; simp only [mul_assoc], ← operatorTrace_mul_comm htcB2 Z,
        show Z * (Y * X ^ (m' + 1) * Z ^ (n'' + 1)) = (Z * Y * X ^ (m' + 1)) * Z ^ (n'' + 1) by
          simp only [mul_assoc], ← operatorTrace_mul_comm htcB1 (Z ^ (n'' + 1)),
        show Z ^ (n'' + 1) * (Z * Y * X ^ (m' + 1)) = Z ^ (n'' + 1 + 1) * Y * X ^ (m' + 1) by
          rw [pow_succ Z (n'' + 1)]; simp only [mul_assoc]]
    rw [h1, h2]

private lemma operatorTrace_sep_cycle {σ : Type*} [Fintype σ] (P : GappedProjector σ)
    {U V : Set (ℤ × ℤ)} {c : ℝ} (hc : 0 < c)
    (hsep : ∀ a ∈ U, ∀ b ∈ V, c * (latNorm a + latNorm b) ≤ latDist a b)
    {T₁ T₂ : SingleParticleHilbert σ →L[ℂ] SingleParticleHilbert σ}
    (hT₁ : HasExpDecay T₁) (hT₂ : HasExpDecay T₂) :
    IsTraceClassOp ((P.op * spatialProj U * P.op) * T₁ * (P.op * spatialProj V * P.op)) ∧
    IsTraceClassOp ((P.op * spatialProj V * P.op) * T₂ * (P.op * spatialProj U * P.op)) ∧
    ((P.op * spatialProj U * P.op) * T₁ * (P.op * spatialProj V * P.op) * T₂).operatorTrace =
      ((P.op * spatialProj V * P.op) * T₂ * (P.op * spatialProj U * P.op) * T₁).operatorTrace := by
  let A := P.op * spatialProj U * P.op; let B := P.op * spatialProj V * P.op
  have hP := hasExpDecay_gappedProjector P
  have hU_V := isTraceClassOp_spatialProj_expDecay_sep ((hP.mul hT₁).mul hP) hc hsep
  have hV_U := isTraceClassOp_spatialProj_expDecay_sep ((hP.mul hT₂).mul hP) hc
    (fun a ha b hb ↦ by rw [latDist_comm, add_comm]; exact hsep b hb a ha)
  have hAT₁B : IsTraceClassOp (A * T₁ * B) := by
    rw [show A * T₁ * B = P.op * (spatialProj U * (P.op * T₁ * P.op) * spatialProj V) * P.op by
      dsimp only [A, B]; simp only [mul_assoc]]
    exact (hU_V.mul_left P.op).mul_right P.op
  have hBT₂A : IsTraceClassOp (B * T₂ * A) := by
    rw [show B * T₂ * A = P.op * (spatialProj V * (P.op * T₂ * P.op) * spatialProj U) * P.op by
      dsimp only [A, B]; simp only [mul_assoc]]
    exact (hV_U.mul_left P.op).mul_right P.op
  refine ⟨hAT₁B, hBT₂A, ?_⟩
  have hcomm1 : (A * T₁ * B * T₂).operatorTrace = ((T₂ * A * T₁) * B).operatorTrace := by
    rw [← operatorTrace_mul_comm hAT₁B T₂]; dsimp only [A, B]; simp only [mul_assoc]
  have hcomm2 : ((T₂ * A * T₁) * B).operatorTrace = (B * (T₂ * A * T₁)).operatorTrace := by
    refine (operatorTrace_P_spatialProj_P_mul_comm P V (T₂ * A * T₁) ?_ ?_).symm
    · rw [show spatialProj V * P.op * (T₂ * A * T₁) = (spatialProj V * (P.op * T₂ * P.op) *
          spatialProj U) * (P.op * T₁) by dsimp only [A]; simp only [mul_assoc]]
      exact hV_U.mul_right _
    · rw [show (T₂ * A * T₁) * P.op * spatialProj V = (T₂ * P.op) * (spatialProj U *
          (P.op * T₁ * P.op) * spatialProj V) by dsimp only [A]; simp only [mul_assoc]]
      exact hU_V.mul_left _
  rw [hcomm1, hcomm2]; dsimp only [A, B]; simp only [mul_assoc]

private lemma comm_finset_sum_sep_trace_zero {σ ι₁ ι₂ : Type*} [Fintype σ]
    (P : GappedProjector σ) {U V : Set (ℤ × ℤ)} {c : ℝ} (hc : 0 < c)
    (hsep : ∀ a ∈ U, ∀ b ∈ V, c * (latNorm a + latNorm b) ≤ latDist a b)
    (s : Finset ι₁) (L₁ R₁ : ι₁ → SingleParticleHilbert σ →L[ℂ] SingleParticleHilbert σ)
    (hL₁ : ∀ i ∈ s, HasExpDecay (L₁ i)) (hR₁ : ∀ i ∈ s, HasExpDecay (R₁ i))
    (t : Finset ι₂) (L₂ R₂ : ι₂ → SingleParticleHilbert σ →L[ℂ] SingleParticleHilbert σ)
    (hL₂ : ∀ j ∈ t, HasExpDecay (L₂ j)) (hR₂ : ∀ j ∈ t, HasExpDecay (R₂ j)) :
    let X_U := P.op * spatialProj U * P.op
    let X_V := P.op * spatialProj V * P.op
    let S₁ := ∑ i ∈ s, L₁ i * X_U * R₁ i
    let S₂ := ∑ j ∈ t, L₂ j * X_V * R₂ j
    IsTraceClassOp (S₁ * S₂ - S₂ * S₁) ∧ (S₁ * S₂ - S₂ * S₁).operatorTrace = 0 := by
  intro X_U X_V S₁ S₂
  have hpair : ∀ i ∈ s, ∀ j ∈ t,
      IsTraceClassOp ((L₁ i * X_U * R₁ i) * (L₂ j * X_V * R₂ j)) ∧
      IsTraceClassOp ((L₂ j * X_V * R₂ j) * (L₁ i * X_U * R₁ i)) ∧
      ((L₁ i * X_U * R₁ i) * (L₂ j * X_V * R₂ j)).operatorTrace =
        ((L₂ j * X_V * R₂ j) * (L₁ i * X_U * R₁ i)).operatorTrace := by
    intro i hi j hj
    obtain ⟨h1, h2, htr⟩ := operatorTrace_sep_cycle P hc hsep
      ((hR₁ i hi).mul (hL₂ j hj)) ((hR₂ j hj).mul (hL₁ i hi))
    have eL : (L₁ i * X_U * R₁ i) * (L₂ j * X_V * R₂ j) =
        L₁ i * ((X_U * (R₁ i * L₂ j) * X_V) * R₂ j) := by simp only [mul_assoc]
    have eR : (L₂ j * X_V * R₂ j) * (L₁ i * X_U * R₁ i) =
        L₂ j * ((X_V * (R₂ j * L₁ i) * X_U) * R₁ i) := by simp only [mul_assoc]
    exact ⟨eL ▸ (h1.mul_right _).mul_left _, eR ▸ (h2.mul_right _).mul_left _, by
      rw [eL, eR, operatorTrace_mul_comm (h1.mul_right _) (L₁ i),
        operatorTrace_mul_comm (h2.mul_right _) (L₂ j)]
      simpa only [mul_assoc] using htr⟩
  have hS12 : S₁ * S₂ = ∑ i ∈ s, ∑ j ∈ t, (L₁ i * X_U * R₁ i) * (L₂ j * X_V * R₂ j) := by
    dsimp only [S₁, S₂]; rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.mul_sum _ _ _
  have hS21 : S₂ * S₁ = ∑ j ∈ t, ∑ i ∈ s, (L₂ j * X_V * R₂ j) * (L₁ i * X_U * R₁ i) := by
    dsimp only [S₁, S₂]; rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.mul_sum _ _ _
  have hL_tc : IsTraceClassOp (S₁ * S₂) := hS12 ▸ isTraceClassOp_finset_sum _ _ fun i hi ↦
    isTraceClassOp_finset_sum _ _ fun j hj ↦ (hpair i hi j hj).1
  have hR_tc : IsTraceClassOp (S₂ * S₁) := hS21 ▸ isTraceClassOp_finset_sum _ _ fun j hj ↦
    isTraceClassOp_finset_sum _ _ fun i hi ↦ (hpair i hi j hj).2.1
  refine ⟨hL_tc.sub hR_tc, ?_⟩
  rw [operatorTrace_sub hL_tc hR_tc, hS12, hS21,
    operatorTrace_finset_sum _ _ (fun i hi ↦
      isTraceClassOp_finset_sum _ _ fun j hj ↦ (hpair i hi j hj).1),
    operatorTrace_finset_sum _ _ (fun j hj ↦
      isTraceClassOp_finset_sum _ _ fun i hi ↦ (hpair i hi j hj).2.1),
    Finset.sum_congr rfl (fun i hi ↦ operatorTrace_finset_sum _ _ fun j hj ↦ (hpair i hi j hj).1),
    Finset.sum_congr rfl
      (fun j hj ↦ operatorTrace_finset_sum _ _ fun i hi ↦ (hpair i hi j hj).2.1)]
  conv_lhs => rhs; rw [Finset.sum_comm]
  exact sub_eq_zero.mpr (Finset.sum_congr rfl fun i hi ↦ Finset.sum_congr rfl fun j hj ↦
    (hpair i hi j hj).2.2)

end Helpers

/-! ### Recurrence relations for $\alpha_3(m, n)$ and $\alpha_2(m, n)$ (Appendix A) -/

section Recurrences

private lemma alphaThree_rec_aux {σ : Type*} [Fintype σ] (P : GappedProjector σ)
    (S : SectorPartition) {m n : ℕ} (hm : 1 < m) (hn : 1 ≤ n) :
    alphaThree P S m n = alphaThree P S (m - 1) n - alphaThree P S (m - 1) (n + 1) := by
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  have hm' : 1 ≤ m' := by omega
  simp only [Nat.add_sub_cancel]
  let X := P.op * spatialProj S.A * P.op
  let Y := P.op * spatialProj S.B * P.op
  let Z := P.op * spatialProj S.C * P.op
  have hXeq : X = P.op - Y - Z := by
    have hsum : X + Y + Z = P.op := by
      dsimp only [X, Y, Z]
      rw [show P.op * spatialProj S.A * P.op + P.op * spatialProj S.B * P.op +
            P.op * spatialProj S.C * P.op =
          P.op * (spatialProj S.A + spatialProj S.B + spatialProj S.C) * P.op by
        simp only [mul_add, add_mul], spatialProj_add_compl_of_tripartition S, mul_one,
        P.isIdempotent]
    rw [sub_sub, eq_sub_iff_add_eq, ← hsum]; abel
  have hPXm : P.op * X ^ m' = X ^ m' ∧ X ^ m' * P.op = X ^ m' :=
    P_mul_pow_eq P (P_mul_sectorProj P S.A) hm'
  have halg : X ^ (m' + 1) * Y * Z ^ n - Z ^ n * Y * X ^ (m' + 1) =
      (X ^ m' * Y * Z ^ n - Z ^ n * Y * X ^ m') -
        (Z * (X ^ m' * Y * Z ^ n) - (Z ^ n * Y * X ^ m') * Z) -
        (Y * (X ^ m' * Y * Z ^ n) - (Z ^ n * Y * X ^ m') * Y) := by
    have h1 : P.op * (X ^ m' * Y * Z ^ n) = X ^ m' * Y * Z ^ n := by
      rw [← mul_assoc, ← mul_assoc, hPXm.1]
    have hRXP : (Z ^ n * Y * X ^ m') * P.op = Z ^ n * Y * X ^ m' := by
      rw [mul_assoc (Z ^ n * Y), hPXm.2]
    have hL : X ^ (m' + 1) * Y * Z ^ n =
        X ^ m' * Y * Z ^ n - Y * (X ^ m' * Y * Z ^ n) - Z * (X ^ m' * Y * Z ^ n) := by
      rw [pow_succ', mul_assoc X, mul_assoc X]
      conv_lhs => lhs; rw [hXeq]
      simp only [sub_mul]; rw [h1]
    have hR : Z ^ n * Y * X ^ (m' + 1) =
        Z ^ n * Y * X ^ m' - (Z ^ n * Y * X ^ m') * Y - (Z ^ n * Y * X ^ m') * Z := by
      rw [pow_succ X m', ← mul_assoc (Z ^ n * Y)]
      conv_lhs => rhs; rw [hXeq]
      simp only [mul_sub, hRXP]
    rw [hL, hR]; abel
  have htc_f := isTraceClassOp_triple_sector_pow P S hm' hn
  have htc_b : IsTraceClassOp (Z ^ n * Y * X ^ m') := by
    simpa only [SectorPartition.reflect_A, SectorPartition.reflect_B,
      SectorPartition.reflect_C] using isTraceClassOp_triple_sector_pow P S.reflect hn hm'
  have htc_f1 := isTraceClassOp_triple_sector_pow P S hm' (by omega : 1 ≤ n + 1)
  have htc_b1 : IsTraceClassOp (Z ^ (n + 1) * Y * X ^ m') := by
    simpa only [SectorPartition.reflect_A, SectorPartition.reflect_B, SectorPartition.reflect_C]
      using isTraceClassOp_triple_sector_pow P S.reflect (by omega : 1 ≤ n + 1) hm'
  have hZ_tr : (Z * (X ^ m' * Y * Z ^ n) - (Z ^ n * Y * X ^ m') * Z).operatorTrace =
      (X ^ m' * Y * Z ^ (n + 1) - Z ^ (n + 1) * Y * X ^ m').operatorTrace := by
    rw [operatorTrace_sub (htc_f.mul_left Z) (htc_b.mul_right Z),
      operatorTrace_sub htc_f1 htc_b1, operatorTrace_mul_comm htc_f Z,
      ← operatorTrace_mul_comm htc_b Z,
      show (X ^ m' * Y * Z ^ n) * Z = X ^ m' * Y * Z ^ (n + 1) by
        rw [pow_succ Z n]; simp only [mul_assoc],
      show Z * (Z ^ n * Y * X ^ m') = Z ^ (n + 1) * Y * X ^ m' by
        rw [pow_succ' Z n]; simp only [mul_assoc]]
  have hY_tr : (Y * (X ^ m' * Y * Z ^ n) - (Z ^ n * Y * X ^ m') * Y).operatorTrace = 0 := by
    rw [operatorTrace_sub (htc_f.mul_left Y) (htc_b.mul_right Y), sub_eq_zero]
    obtain ⟨n', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    obtain ⟨m'', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m' ≠ 0)
    cases n' with
    | zero =>
      simp only [pow_one]
      have hcomm :=
        (operatorTrace_P_spatialProj_P_mul_comm P S.C (Y * X ^ (m'' + 1) * Y) ?_ ?_).symm
      · rw [show Y * (X ^ m''.succ * Y * Z) =
            (Y * X ^ (m'' + 1) * Y) * (P.op * spatialProj S.C * P.op) by
          dsimp only [Z]; simp only [mul_assoc, Nat.succ_eq_add_one],
          show Z * Y * X ^ m''.succ * Y =
            (P.op * spatialProj S.C * P.op) * (Y * X ^ (m'' + 1) * Y) by
          dsimp only [Z]; simp only [mul_assoc, Nat.succ_eq_add_one]]
        exact hcomm
      · rw [show spatialProj S.C * P.op * (Y * X ^ (m'' + 1) * Y) =
            (spatialProj S.C * P.op * spatialProj S.B * P.op * spatialProj S.A) *
              (P.op * X ^ m'' * Y) by
          rw [pow_succ']; dsimp only [X, Y]; simp only [mul_assoc, P_op_mul_P_op_left]]
        have htr := isTraceClassOp_spatialProj_triple P S.reflect
        simp only [SectorPartition.reflect_A, SectorPartition.reflect_B,
          SectorPartition.reflect_C] at htr
        exact htr.mul_right _
      · rw [show (Y * X ^ (m'' + 1) * Y) * P.op * spatialProj S.C =
            (Y * X ^ m'' * P.op) *
              (spatialProj S.A * P.op * spatialProj S.B * P.op * spatialProj S.C) by
          rw [pow_succ]; dsimp only [X, Y]; simp only [mul_assoc, P_op_mul_P_op_left]]
        exact (isTraceClassOp_spatialProj_triple P S).mul_left _
    | succ n'' =>
      have htc_1 : IsTraceClassOp (Y * X ^ (m'' + 1) * Y * Z) := by
        have h := isTraceClassOp_triple_sector_pow P S (Nat.succ_pos m'') (le_rfl : 1 ≤ 1)
        rw [pow_one] at h
        rw [show Y * X ^ (m'' + 1) * Y * Z = Y * (X ^ (m'' + 1) * Y * Z) by
          simp only [mul_assoc]]
        exact h.mul_left Y
      have htc_2 : IsTraceClassOp (Z ^ (n'' + 1) * Y * X ^ (m'' + 1) * Y) := by
        have h := isTraceClassOp_triple_sector_pow P S.reflect (Nat.succ_pos n'') (Nat.succ_pos m'')
        simp only [SectorPartition.reflect_A, SectorPartition.reflect_B,
          SectorPartition.reflect_C] at h
        exact h.mul_right Y
      rw [show Y * (X ^ (m'' + 1) * Y * Z ^ (n'' + 1 + 1)) =
            (Y * X ^ (m'' + 1) * Y * Z) * Z ^ (n'' + 1) by
          rw [pow_succ' Z (n'' + 1)]; simp only [mul_assoc],
        ← operatorTrace_mul_comm htc_1 (Z ^ (n'' + 1)),
        show Z ^ (n'' + 1) * (Y * X ^ (m'' + 1) * Y * Z) =
            (Z ^ (n'' + 1) * Y * X ^ (m'' + 1) * Y) * Z by simp only [mul_assoc],
        ← operatorTrace_mul_comm htc_2 Z,
        show Z * (Z ^ (n'' + 1) * Y * X ^ (m'' + 1) * Y) =
            Z ^ (n'' + 1 + 1) * Y * X ^ (m'' + 1) * Y by
          rw [pow_succ' Z (n'' + 1)]; simp only [mul_assoc]]
  rw [alphaThree_def, alphaThree_def, alphaThree_def]
  change (12 * Real.pi * Complex.I) *
      (X ^ (m' + 1) * Y * Z ^ n - Z ^ n * Y * X ^ (m' + 1)).operatorTrace =
    (12 * Real.pi * Complex.I) * (X ^ m' * Y * Z ^ n - Z ^ n * Y * X ^ m').operatorTrace -
    (12 * Real.pi * Complex.I) *
      (X ^ m' * Y * Z ^ (n + 1) - Z ^ (n + 1) * Y * X ^ m').operatorTrace
  rw [halg, operatorTrace_sub ((htc_f.sub htc_b).sub ((htc_f.mul_left Z).sub (htc_b.mul_right Z)))
      ((htc_f.mul_left Y).sub (htc_b.mul_right Y)),
    operatorTrace_sub (htc_f.sub htc_b) ((htc_f.mul_left Z).sub (htc_b.mul_right Z)),
    hY_tr, hZ_tr, sub_zero]
  ring

private lemma alphaThree_row_shift {σ : Type*} [Fintype σ] (P : GappedProjector σ)
    (S : SectorPartition) (m : ℕ) :
    ∀ n : ℕ, 1 ≤ n →
      alphaThree P S (m + 1) n =
        ∑ j ∈ Finset.range (m + 1),
          ((m.choose j : ℂ) * (-1 : ℂ) ^ j) * alphaThree P S 1 (n + j) := by
  induction m with
  | zero => intro n _; simp
  | succ m ih =>
    intro n hn
    have hrec := alphaThree_rec_aux P S (by omega : 1 < m + 2) hn
    rw [show m + 2 - 1 = m + 1 by omega] at hrec
    rw [hrec, ih n hn, ih (n + 1) (by omega), Finset.sum_range_succ', Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ']
    simp only [Nat.choose_zero_right, Nat.choose_self, Nat.cast_one, pow_zero, mul_one, add_zero,
      Nat.add_assoc]
    have hmid : (∑ x ∈ Finset.range m,
          ((m.choose (x + 1) : ℂ) * (-1 : ℂ) ^ (x + 1)) * alphaThree P S 1 (n + (x + 1))) -
        (∑ x ∈ Finset.range m,
          ((m.choose x : ℂ) * (-1 : ℂ) ^ x) * alphaThree P S 1 (n + (1 + x))) =
        ∑ x ∈ Finset.range m,
          (((m + 1).choose (x + 1) : ℂ) * (-1 : ℂ) ^ (x + 1)) *
            alphaThree P S 1 (n + (x + 1)) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      have hch : ((m + 1).choose (x + 1) : ℂ) = (m.choose x : ℂ) + (m.choose (x + 1) : ℂ) := by
        exact_mod_cast Nat.choose_succ_succ m x
      rw [add_comm 1 x, hch, pow_succ (-1 : ℂ) x]; ring
    have htail : -((-1 : ℂ) ^ m * alphaThree P S 1 (n + (1 + m))) =
        (-1 : ℂ) ^ (m + 1) * alphaThree P S 1 (n + (m + 1)) := by
      rw [add_comm 1 m, pow_succ (-1 : ℂ) m]; ring
    linear_combination hmid + htail

/-- Boundary binomial expansion for $\alpha_3(m, 1)$ in terms of $\alpha_3(1, j)$ (Eq. A.7). -/
theorem alphaThree_row_one {σ : Type*} [Fintype σ] (P : GappedProjector σ)
    (S : SectorPartition) {m : ℕ} (hm : 1 ≤ m) :
    alphaThree P S m 1 =
      ∑ j ∈ Finset.Icc 1 m,
        (((m - 1).choose (j - 1) : ℂ) * (-1 : ℂ) ^ (j - 1)) * alphaThree P S 1 j := by
  obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  rw [alphaThree_row_shift P S m' 1 le_rfl, ← Finset.Ico_succ_right_eq_Icc,
    Finset.sum_Ico_eq_sum_range]
  simp only [Order.succ_eq_add_one, Nat.add_sub_cancel, Nat.succ_sub_one, add_comm 1]

private lemma alphaTwo_ofSector_rel {σ : Type*} [Fintype σ] (P : GappedProjector σ)
    (S : SectorPartition) {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    2 * realSpaceChern P S =
      -(∑ j ∈ Finset.Icc 1 m, ((m.choose j : ℂ) * (-1 : ℂ) ^ j) * alphaTwo P S n j) -
        ∑ j ∈ Finset.Icc 1 n,
          ((n.choose j : ℂ) * (-1 : ℂ) ^ j) * alphaTwo P S.rotate.rotate j m := by
  let Q := GenFourQuadrantPartition.ofSector S
  let X₁ := P.op * spatialProj Q.Q₁ * P.op; let X₂ := P.op * spatialProj Q.Q₂ * P.op
  let X₃ := P.op * spatialProj Q.Q₃ * P.op; let X₄ := P.op * spatialProj Q.Q₄ * P.op
  let Px := P.op * Q.projX * P.op; let Py := P.op * Q.projY * P.op
  let Z := P.op * spatialProj S.C * P.op
  have hP := hasExpDecay_gappedProjector P
  have h1_dec : HasExpDecay (1 : SingleParticleHilbert σ →L[ℂ] SingleParticleHilbert σ) := by
    rw [← spatialProj_univ]; exact hasExpDecay_spatialProj Set.univ
  have hX₁_dec := hasExpDecay_P_spatialProj_P P Q.Q₁
  have hPx_dec : HasExpDecay Px := by
    dsimp only [Px]; rw [GenFourQuadrantPartition.projX_def]; exact hasExpDecay_P_spatialProj_P P _
  have hPy_dec : HasExpDecay Py := by
    dsimp only [Py]; rw [GenFourQuadrantPartition.projY_def]; exact hasExpDecay_P_spatialProj_P P _
  have hX₁_eq : X₁ = P.op * spatialProj S.A * P.op := by
    dsimp only [X₁]; rw [GenFourQuadrantPartition.ofSector_Q₁]
  have hX₂_eq : X₂ = P.op * spatialProj S.B * P.op := by
    dsimp only [X₂]; rw [GenFourQuadrantPartition.ofSector_Q₂]
  have hZ_eq : Z = X₃ + X₄ := by
    dsimp only [Z, X₃, X₄]; rw [← GenFourQuadrantPartition.ofSector_Q₃_union_Q₄ S,
      spatialProj_union_of_disjoint Q.disjoint_34, mul_add, add_mul]
  have hsum_P : X₁ + X₂ + X₃ + X₄ = P.op := by
    dsimp only [X₁, X₂, X₃, X₄]
    rw [show P.op * spatialProj Q.Q₁ * P.op + P.op * spatialProj Q.Q₂ * P.op +
        P.op * spatialProj Q.Q₃ * P.op + P.op * spatialProj Q.Q₄ * P.op = P.op * (spatialProj Q.Q₁
        + spatialProj Q.Q₂ + spatialProj Q.Q₃ + spatialProj Q.Q₄) * P.op by
        simp only [mul_add, add_mul], Q.spatialProj_sum, mul_one, P.isIdempotent]
  have hPx_split : Px = X₄ + X₁ := by
    dsimp only [Px, X₁, X₄]; rw [Q.projX_eq_add, add_comm (spatialProj Q.Q₁), mul_add, add_mul]
  have hPy_split : Py = X₂ + X₁ := by
    dsimp only [Py, X₁, X₂]; rw [Q.projY_eq_add, add_comm (spatialProj Q.Q₁), mul_add, add_mul]
  have hcross_tc : IsTraceClassOp ((Px ^ m - X₁ ^ m) * (Py ^ n - X₁ ^ n) -
        (Py ^ n - X₁ ^ n) * (Px ^ m - X₁ ^ m)) ∧ ((Px ^ m - X₁ ^ m) * (Py ^ n - X₁ ^ n) -
        (Py ^ n - X₁ ^ n) * (Px ^ m - X₁ ^ m)).operatorTrace = 0 := by
    rw [clm_pow_sub_pow_sum hPx_split m, clm_pow_sub_pow_sum hPy_split n]
    exact comm_finset_sum_sep_trace_zero P Q.sepConst_pos
      (fun a ha b hb ↦ by rw [latDist_comm, add_comm]; exact Q.sep_24 b hb a ha)
      (Finset.range m) (fun i ↦ X₁ ^ i) (fun i ↦ Px ^ (m - 1 - i)) (fun i _ ↦ hX₁_dec.pow i)
      (fun i _ ↦ hPx_dec.pow (m - 1 - i)) (Finset.range n) (fun j ↦ X₁ ^ j)
      (fun j ↦ Py ^ (n - 1 - j)) (fun j _ ↦ hX₁_dec.pow j) (fun j _ ↦ hPy_dec.pow (n - 1 - j))
  have hQ₃_comm : ∀ {k : ℕ}, 1 ≤ k →
      ∀ {A B : SingleParticleHilbert σ →L[ℂ] SingleParticleHilbert σ},
      HasExpDecay A → HasExpDecay B → A = X₃ + B → ∀ l : ℕ,
        IsTraceClassOp ((A ^ l - B ^ l) * X₁ ^ k - X₁ ^ k * (A ^ l - B ^ l)) ∧
        ((A ^ l - B ^ l) * X₁ ^ k - X₁ ^ k * (A ^ l - B ^ l)).operatorTrace = 0 := by
    intro k hk A B hA hB hAB l
    obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    rw [clm_pow_sub_pow_sum hAB l,
      show X₁ ^ (k' + 1) = ∑ _j ∈ ({()} : Finset Unit), 1 * X₁ * X₁ ^ k' by simp [pow_succ']]
    exact comm_finset_sum_sep_trace_zero P Q.sepConst_pos
      (fun a ha b hb ↦ by rw [latDist_comm, add_comm]; exact Q.sep_13 b hb a ha)
      (Finset.range l) (fun i ↦ B ^ i) (fun i ↦ A ^ (l - 1 - i)) (fun i _ ↦ hB.pow i)
      (fun i _ ↦ hA.pow (l - 1 - i)) ({()} : Finset Unit) (fun _ ↦ 1) (fun _ ↦ X₁ ^ k')
      (fun _ _ ↦ h1_dec) (fun _ _ ↦ hX₁_dec.pow k')
  have hstep1 := hQ₃_comm hn (hP.sub (hasExpDecay_P_spatialProj_P P Q.Q₂)) hPx_dec
    (show P.op - X₂ = X₃ + Px from by rw [← hsum_P, hPx_split]; abel) m
  have hstep2 := hQ₃_comm hm (hP.sub (hasExpDecay_P_spatialProj_P P Q.Q₄)) hPy_dec
    (show P.op - X₄ = X₃ + Py from by rw [← hsum_P, hPy_split]; abel) n
  have hstep3 := hQ₃_comm hm (hP.sub (hasExpDecay_P_spatialProj_P P Q.Q₄))
    (hP.sub (hasExpDecay_P_spatialProj_P P S.C))
    (show P.op - X₄ = X₃ + (P.op - Z) from by rw [hZ_eq]; abel) n
  have hLHS_sub : (P.op - X₂) ^ m * X₁ ^ n - X₁ ^ n * (P.op - X₂) ^ m =
      ∑ j ∈ Finset.Icc 1 m, ((-1 : ℂ) ^ j * (m.choose j : ℂ)) •
        (-(X₁ ^ n * X₂ ^ j - X₂ ^ j * X₁ ^ n)) := by
    rw [comm_P_sub_pow_left P X₂ X₁ (P_mul_sectorProj P Q.Q₂) (P_mul_sectorProj P Q.Q₁) hm hn]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [neg_sub]
  have hRHS_sub : X₁ ^ m * (P.op - Z) ^ n - (P.op - Z) ^ n * X₁ ^ m =
      ∑ j ∈ Finset.Icc 1 n, ((-1 : ℂ) ^ j * (n.choose j : ℂ)) •
        (-(Z ^ j * X₁ ^ m - X₁ ^ m * Z ^ j)) := by
    rw [← neg_sub ((P.op - Z) ^ n * X₁ ^ m),
      comm_P_sub_pow_left P Z X₁ (P_mul_sectorProj P S.C) (P_mul_sectorProj P Q.Q₁) hn hm,
      ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [smul_neg]
  have htcL_j : ∀ j : ℕ, IsTraceClassOp (X₁ ^ n * X₂ ^ j - X₂ ^ j * X₁ ^ n) := fun j ↦ by
    rw [hX₁_eq, hX₂_eq]; exact isTraceClassOp_comm_sector_pow P S n j
  have htcR_j : ∀ j : ℕ, IsTraceClassOp (Z ^ j * X₁ ^ m - X₁ ^ m * Z ^ j) := fun j ↦ by
    have h := isTraceClassOp_comm_sector_pow P S.rotate.rotate j m
    simp only [SectorPartition.rotate_A, SectorPartition.rotate_B, SectorPartition.rotate_C] at h
    rwa [hX₁_eq]
  have htcL : ∀ j ∈ Finset.Icc 1 m, IsTraceClassOp
      (((-1 : ℂ) ^ j * (m.choose j : ℂ)) • (-(X₁ ^ n * X₂ ^ j - X₂ ^ j * X₁ ^ n))) :=
    fun j _ ↦ (htcL_j j).neg.smul _
  have htcR : ∀ j ∈ Finset.Icc 1 n, IsTraceClassOp
      (((-1 : ℂ) ^ j * (n.choose j : ℂ)) • (-(Z ^ j * X₁ ^ m - X₁ ^ m * Z ^ j))) :=
    fun j _ ↦ (htcR_j j).neg.smul _
  have htc_PX : IsTraceClassOp ((P.op - X₂) ^ m * X₁ ^ n - X₁ ^ n * (P.op - X₂) ^ m) :=
    hLHS_sub ▸ isTraceClassOp_finset_sum _ _ htcL
  have htc_XZ : IsTraceClassOp (X₁ ^ m * (P.op - Z) ^ n - (P.op - Z) ^ n * X₁ ^ m) :=
    hRHS_sub ▸ isTraceClassOp_finset_sum _ _ htcR
  have hcomm_split : Px ^ m * Py ^ n - Py ^ n * Px ^ m =
      ((Px ^ m - X₁ ^ m) * (Py ^ n - X₁ ^ n) - (Py ^ n - X₁ ^ n) * (Px ^ m - X₁ ^ m)) +
      (((P.op - X₂) ^ m * X₁ ^ n - X₁ ^ n * (P.op - X₂) ^ m) -
        (((P.op - X₂) ^ m - Px ^ m) * X₁ ^ n - X₁ ^ n * ((P.op - X₂) ^ m - Px ^ m))) +
      ((X₁ ^ m * (P.op - Z) ^ n - (P.op - Z) ^ n * X₁ ^ m) +
        (((P.op - X₄) ^ n - Py ^ n) * X₁ ^ m - X₁ ^ m * ((P.op - X₄) ^ n - Py ^ n)) -
        (((P.op - X₄) ^ n - (P.op - Z) ^ n) * X₁ ^ m -
          X₁ ^ m * ((P.op - X₄) ^ n - (P.op - Z) ^ n))) := by
    have hcomm_X1 : X₁ ^ m * X₁ ^ n = X₁ ^ n * X₁ ^ m := by rw [← pow_add, add_comm, pow_add]
    simp only [sub_mul, mul_sub]; rw [hcomm_X1]; abel
  have hrho : rhoGenQuadrant P Q m n = realSpaceChern P S := by
    refine (rhoGenQuadrant_eq_realSpaceChern P Q hm hn).trans ?_
    rw [realSpaceChern_def P Q.toSector, realSpaceChern_def P S,
      GenFourQuadrantPartition.toSector_A, GenFourQuadrantPartition.toSector_B,
      GenFourQuadrantPartition.toSector_C, GenFourQuadrantPartition.ofSector_Q₁,
      GenFourQuadrantPartition.ofSector_Q₂, GenFourQuadrantPartition.ofSector_Q₃_union_Q₄]
  rw [← hrho, rhoGenQuadrant_def]
  change 2 * ((2 * Real.pi * Complex.I) * (Px ^ m * Py ^ n - Py ^ n * Px ^ m).operatorTrace) = _
  rw [hcomm_split, operatorTrace_add (hcross_tc.1.add (htc_PX.sub hstep1.1))
      ((htc_XZ.add hstep2.1).sub hstep3.1), operatorTrace_add hcross_tc.1 (htc_PX.sub hstep1.1),
    hcross_tc.2, zero_add, operatorTrace_sub htc_PX hstep1.1, hstep1.2, sub_zero,
    operatorTrace_sub (htc_XZ.add hstep2.1) hstep3.1, operatorTrace_add htc_XZ hstep2.1, hstep2.2,
    hstep3.2, add_zero, sub_zero, hLHS_sub, hRHS_sub, operatorTrace_finset_sum _ _ htcL,
    operatorTrace_finset_sum _ _ htcR]
  have hLsum : (4 * Real.pi * Complex.I) * ∑ j ∈ Finset.Icc 1 m,
      (((-1 : ℂ) ^ j * (m.choose j : ℂ)) • (-(X₁ ^ n * X₂ ^ j - X₂ ^ j * X₁ ^ n))).operatorTrace =
      -(∑ j ∈ Finset.Icc 1 m, ((m.choose j : ℂ) * (-1 : ℂ) ^ j) * alphaTwo P S n j) := by
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [operatorTrace_smul, operatorTrace_neg (htcL_j j), alphaTwo_def, hX₁_eq, hX₂_eq]; ring
  have hRsum : (4 * Real.pi * Complex.I) * ∑ j ∈ Finset.Icc 1 n,
      (((-1 : ℂ) ^ j * (n.choose j : ℂ)) • (-(Z ^ j * X₁ ^ m - X₁ ^ m * Z ^ j))).operatorTrace =
      -(∑ j ∈ Finset.Icc 1 n,
        ((n.choose j : ℂ) * (-1 : ℂ) ^ j) * alphaTwo P S.rotate.rotate j m) := by
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [operatorTrace_smul, operatorTrace_neg (htcR_j j), alphaTwo_def]
    simp only [SectorPartition.rotate_A, SectorPartition.rotate_B, SectorPartition.rotate_C,
      hX₁_eq]; ring
  rw [show ∀ a b : ℂ, 2 * ((2 * Real.pi * Complex.I) * (a + b)) =
    (4 * Real.pi * Complex.I) * a + (4 * Real.pi * Complex.I) * b from fun a b ↦ by ring,
    hLsum, hRsum]; ring

end Recurrences

/-! ### Cyclic identities and closed-form evaluation (Eqs. 2.8–2.9, A.1–A.2, A.10–A.12) -/

section ClosedForms

private lemma sum_range_symm_sub {α : Type*} [AddCommGroup α] (N : ℕ) (f : ℕ → ℕ → α) :
    (∑ k ∈ Finset.range (N + 1), f k (N - k)) -
      (∑ k ∈ Finset.range (N + 1), f (N - k) k) = 0 := by
  rw [← Finset.sum_range_reflect (fun k ↦ f k (N - k)) (N + 1)]
  have hcongr : (∑ j ∈ Finset.range (N + 1), f (N + 1 - 1 - j) (N - (N + 1 - 1 - j))) =
      ∑ j ∈ Finset.range (N + 1), f (N - j) j := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hle : j ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    simp only [Nat.add_sub_cancel, Nat.sub_sub_self hle]
  rw [hcongr, sub_self]

private lemma sum_range_pow_comm {R : Type*} [Ring R] (n : ℕ) (U A : R) :
    (∑ l ∈ Finset.range (n + 1), U ^ (n + 1 - l) * A * U ^ l) -
      (∑ l ∈ Finset.range (n + 1), U ^ l * A * U ^ (n + 1 - l)) =
    U ^ (n + 1) * A - A * U ^ (n + 1) := by
  rw [Finset.sum_range_succ' (fun l ↦ U ^ (n + 1 - l) * A * U ^ l) n,
    Finset.sum_range_succ' (fun l ↦ U ^ l * A * U ^ (n + 1 - l)) n]
  simp only [pow_zero, mul_one, one_mul, Nat.sub_zero, Nat.add_sub_add_right]
  have hcan : (∑ x ∈ Finset.range n, U ^ (n - x) * A * U ^ (x + 1)) -
      (∑ x ∈ Finset.range n, U ^ (x + 1) * A * U ^ (n - x)) = 0 := by
    cases n with
    | zero => simp
    | succ n'' =>
      have h := sum_range_symm_sub n'' fun a b ↦ U ^ (b + 1) * A * U ^ (a + 1)
      refine Eq.trans ?_ h
      congr 1 <;> refine Finset.sum_congr rfl fun x hx ↦ ?_ <;>
        · have hx' := Finset.mem_range.mp hx
          rw [show n'' + 1 - x = n'' - x + 1 by omega]
  rw [eq_of_sub_eq_zero hcan]; abel

private lemma sum_cyclic_general_alg {σ : Type*} [Fintype σ] (P : GappedProjector σ)
    (X Y Z : SingleParticleHilbert σ →L[ℂ] SingleParticleHilbert σ)
    (hsum : X + Y + Z = P.op)
    (hPX : P.op * X = X ∧ X * P.op = X) (hPZ : P.op * Z = Z ∧ Z * P.op = Z)
    {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    ∑ k ∈ Finset.range (m + 1),
        (X ^ (m - k) * Y * Z ^ n * X ^ k - X ^ k * Z ^ n * Y * X ^ (m - k)) +
      ∑ l ∈ Finset.range n,
        (Z ^ (n - l) * X ^ m * Y * Z ^ l - Z ^ l * Y * X ^ m * Z ^ (n - l)) =
      Z ^ n * X ^ m - X ^ m * Z ^ n := by
  have hY : Y = P.op - X - Z := by rw [sub_sub, eq_sub_iff_add_eq, ← hsum]; abel
  have hPXm := P_mul_pow_eq P hPX hm
  have hPZn := P_mul_pow_eq P hPZ hn
  obtain ⟨n', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have hS1 : ∀ k ∈ Finset.range (m + 1),
      X ^ (m - k) * Y * Z ^ (n' + 1) * X ^ k - X ^ k * Z ^ (n' + 1) * Y * X ^ (m - k) =
        (X ^ (m - k) * Z ^ (n' + 1) * X ^ k - X ^ k * Z ^ (n' + 1) * X ^ (m - k)) +
        (X ^ k * Z ^ (n' + 1) * X ^ (m - k + 1) - X ^ (m - k + 1) * Z ^ (n' + 1) * X ^ k) +
        (X ^ k * Z ^ (n' + 2) * X ^ (m - k) - X ^ (m - k) * Z ^ (n' + 2) * X ^ k) := by
    intro k _
    have e : X ^ k * Z ^ (n' + 1) * P.op = X ^ k * Z ^ (n' + 1) := by rw [mul_assoc, hPZn.2]
    have hL : X ^ (m - k) * Y * Z ^ (n' + 1) * X ^ k =
        X ^ (m - k) * Z ^ (n' + 1) * X ^ k - X ^ (m - k + 1) * Z ^ (n' + 1) * X ^ k -
          X ^ (m - k) * Z ^ (n' + 2) * X ^ k := by
      rw [hY, pow_succ X (m - k), pow_succ' Z (n' + 1)]
      simp only [mul_sub, sub_mul, mul_assoc, hPZn.1]
    have hR : X ^ k * Z ^ (n' + 1) * Y * X ^ (m - k) =
        X ^ k * Z ^ (n' + 1) * X ^ (m - k) - X ^ k * Z ^ (n' + 1) * X ^ (m - k + 1) -
          X ^ k * Z ^ (n' + 2) * X ^ (m - k) := by
      rw [hY, pow_succ' X (m - k), pow_succ Z (n' + 1)]
      simp only [mul_sub, sub_mul, e, mul_assoc]
    rw [hL, hR]; abel
  have hS2 : ∀ l ∈ Finset.range (n' + 1),
      Z ^ (n' + 1 - l) * X ^ m * Y * Z ^ l - Z ^ l * Y * X ^ m * Z ^ (n' + 1 - l) =
        (Z ^ (n' + 1 - l) * X ^ m * Z ^ l - Z ^ l * X ^ m * Z ^ (n' + 1 - l)) +
        (Z ^ l * X ^ (m + 1) * Z ^ (n' + 1 - l) - Z ^ (n' + 1 - l) * X ^ (m + 1) * Z ^ l) +
        (Z ^ (l + 1) * X ^ m * Z ^ (n' + 1 - l) - Z ^ (n' + 1 - l) * X ^ m * Z ^ (l + 1)) := by
    intro l _
    have e : Z ^ (n' + 1 - l) * X ^ m * P.op = Z ^ (n' + 1 - l) * X ^ m := by
      rw [mul_assoc, hPXm.2]
    have hL : Z ^ (n' + 1 - l) * X ^ m * Y * Z ^ l =
        Z ^ (n' + 1 - l) * X ^ m * Z ^ l - Z ^ (n' + 1 - l) * X ^ (m + 1) * Z ^ l -
          Z ^ (n' + 1 - l) * X ^ m * Z ^ (l + 1) := by
      rw [hY, pow_succ X m, pow_succ' Z l]; simp only [mul_sub, sub_mul, e, mul_assoc]
    have hR : Z ^ l * Y * X ^ m * Z ^ (n' + 1 - l) =
        Z ^ l * X ^ m * Z ^ (n' + 1 - l) - Z ^ l * X ^ (m + 1) * Z ^ (n' + 1 - l) -
          Z ^ (l + 1) * X ^ m * Z ^ (n' + 1 - l) := by
      rw [hY, pow_succ' X m, pow_succ Z l]; simp only [mul_sub, sub_mul, mul_assoc, hPXm.1]
    rw [hL, hR]; abel
  rw [Finset.sum_congr rfl hS1, Finset.sum_congr rfl hS2]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have hP1 := sum_range_symm_sub m fun a b ↦ X ^ b * Z ^ (n' + 1) * X ^ a
  have hZ1 := sum_range_symm_sub m fun a b ↦ X ^ a * Z ^ (n' + 2) * X ^ b
  have hZ2 : (∑ l ∈ Finset.range (n' + 1), Z ^ (l + 1) * X ^ m * Z ^ (n' + 1 - l)) -
      (∑ l ∈ Finset.range (n' + 1), Z ^ (n' + 1 - l) * X ^ m * Z ^ (l + 1)) = 0 := by
    have h := sum_range_symm_sub n' fun a b ↦ Z ^ (a + 1) * X ^ m * Z ^ (b + 1)
    refine Eq.trans ?_ h
    congr 1 <;> refine Finset.sum_congr rfl fun l hl ↦ ?_ <;>
      · have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
        rw [show n' + 1 - l = n' - l + 1 by omega]
  have hP2 := sum_range_pow_comm n' Z (X ^ m)
  have hX2 := congrArg Neg.neg (sum_range_pow_comm n' Z (X ^ (m + 1)))
  simp only [neg_sub] at hX2
  have hX1 : (∑ k ∈ Finset.range (m + 1), X ^ k * Z ^ (n' + 1) * X ^ (m - k + 1)) -
      (∑ k ∈ Finset.range (m + 1), X ^ (m - k + 1) * Z ^ (n' + 1) * X ^ k) =
      Z ^ (n' + 1) * X ^ (m + 1) - X ^ (m + 1) * Z ^ (n' + 1) := by
    have hshift : ∀ k ∈ Finset.range (m + 1), m - k + 1 = m + 1 - k := fun k hk ↦ by
      have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk); omega
    have eL : (∑ k ∈ Finset.range (m + 1), X ^ k * Z ^ (n' + 1) * X ^ (m - k + 1)) =
        ∑ k ∈ Finset.range (m + 1), X ^ k * Z ^ (n' + 1) * X ^ (m + 1 - k) :=
      Finset.sum_congr rfl fun k hk ↦ by rw [hshift k hk]
    have eR : (∑ k ∈ Finset.range (m + 1), X ^ (m - k + 1) * Z ^ (n' + 1) * X ^ k) =
        ∑ k ∈ Finset.range (m + 1), X ^ (m + 1 - k) * Z ^ (n' + 1) * X ^ k :=
      Finset.sum_congr rfl fun k hk ↦ by rw [hshift k hk]
    have ha := Finset.sum_range_succ (fun j ↦ X ^ j * Z ^ (n' + 1) * X ^ (m + 1 - j)) (m + 1)
    have hb := Finset.sum_range_succ (fun j ↦ X ^ (m + 1 - j) * Z ^ (n' + 1) * X ^ j) (m + 1)
    simp only [Nat.sub_self, pow_zero, mul_one, one_mul] at ha hb
    have hrefl := eq_of_sub_eq_zero
      (sum_range_symm_sub (m + 1) fun a b ↦ X ^ a * Z ^ (n' + 1) * X ^ b)
    rw [eL, eR, eq_sub_of_add_eq ha.symm, eq_sub_of_add_eq hb.symm, hrefl]; abel
  rw [← sub_eq_zero]
  have hsum_zero := congr_arg₂ (· + ·) (congr_arg₂ (· + ·) hP1 hZ1)
    (congr_arg₂ (· + ·) hZ2 (congr_arg₂ (· + ·) (sub_eq_zero.mpr hP2)
      (congr_arg₂ (· + ·) (sub_eq_zero.mpr hX1) (sub_eq_zero.mpr hX2))))
  simp only [add_zero] at hsum_zero
  rw [← hsum_zero]; abel

private lemma alphaThree_alphaTwo_rotate_rel {σ : Type*} [Fintype σ] (P : GappedProjector σ)
    (S : SectorPartition) {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    (m + n + 1 : ℂ) * alphaThree P S m n = 3 * alphaTwo P S.rotate.rotate n m := by
  let X := P.op * spatialProj S.A * P.op
  let Y := P.op * spatialProj S.B * P.op
  let Z := P.op * spatialProj S.C * P.op
  have hsum : X + Y + Z = P.op := by
    dsimp only [X, Y, Z]
    rw [show P.op * spatialProj S.A * P.op + P.op * spatialProj S.B * P.op +
        P.op * spatialProj S.C * P.op = P.op * (spatialProj S.A + spatialProj S.B +
        spatialProj S.C) * P.op by simp only [mul_add, add_mul],
      spatialProj_add_compl_of_tripartition S, mul_one, P.isIdempotent]
  have hP := hasExpDecay_gappedProjector P
  obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  obtain ⟨n', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have htc_core := isTraceClassOp_triple_sector_pow P S hm hn
  have htc_core_bwd : IsTraceClassOp (Z ^ (n' + 1) * Y * X ^ (m' + 1)) := by
    simpa only [SectorPartition.reflect_A, SectorPartition.reflect_B,
      SectorPartition.reflect_C] using isTraceClassOp_triple_sector_pow P S.reflect hn hm
  obtain ⟨htc_ZnXmY, htc_YXmZn, htr_ZnXmY⟩ := operatorTrace_ZnXmY_sub_YXmZn P S hm hn
  have hmid_dec : HasExpDecay (P.op * (Z ^ n' * X ^ m') * P.op) := (hP.mul
    (((hasExpDecay_P_spatialProj_P P S.C).pow n').mul
      ((hasExpDecay_P_spatialProj_P P S.A).pow m'))).mul hP
  have hm_dec : HasExpDecay (P.op * (X ^ m' * Z ^ n') * P.op) := (hP.mul
    (((hasExpDecay_P_spatialProj_P P S.A).pow m').mul
      ((hasExpDecay_P_spatialProj_P P S.C).pow n'))).mul hP
  have htc_B_rot : IsTraceClassOp (spatialProj S.B * P.op * (Z ^ (n' + 1) * X ^ (m' + 1))) := by
    rw [show spatialProj S.B * P.op * (Z ^ (n' + 1) * X ^ (m' + 1)) = (spatialProj S.B * P.op *
        spatialProj S.C * (P.op * (Z ^ n' * X ^ m') * P.op) * spatialProj S.A) * P.op by
      rw [pow_succ' Z n', pow_succ X m']; dsimp only [X, Z]; simp only [mul_assoc,
        P_op_mul_P_op_left]]
    have h := isTraceClassOp_spatialProj_triple_expDecay S.rotate hP hmid_dec
    simp only [SectorPartition.rotate_A, SectorPartition.rotate_B, SectorPartition.rotate_C] at h
    exact h.mul_right P.op
  have htc_rot_B : IsTraceClassOp ((X ^ (m' + 1) * Z ^ (n' + 1)) * P.op * spatialProj S.B) := by
    rw [show (X ^ (m' + 1) * Z ^ (n' + 1)) * P.op * spatialProj S.B = P.op * (spatialProj S.A *
        (P.op * (X ^ m' * Z ^ n') * P.op) * spatialProj S.C * P.op * spatialProj S.B) by
      rw [pow_succ' X m', pow_succ Z n']; dsimp only [X, Z]; simp only [mul_assoc,
        P_op_mul_P_op_left]]
    have h := isTraceClassOp_spatialProj_triple_expDecay S.rotate.reflect hm_dec hP
    simp only [SectorPartition.reflect_A, SectorPartition.reflect_B, SectorPartition.reflect_C,
      SectorPartition.rotate_A, SectorPartition.rotate_B, SectorPartition.rotate_C] at h
    exact h.mul_left P.op
  have htc_YZnXm : IsTraceClassOp (Y * Z ^ (n' + 1) * X ^ (m' + 1)) := by
    rw [show Y * Z ^ (n' + 1) * X ^ (m' + 1) = P.op * (spatialProj S.B * P.op *
      (Z ^ (n' + 1) * X ^ (m' + 1))) by dsimp only [Y]; simp only [mul_assoc]]
    exact htc_B_rot.mul_left P.op
  have htc_XmZnY : IsTraceClassOp (X ^ (m' + 1) * Z ^ (n' + 1) * Y) := by
    rw [show X ^ (m' + 1) * Z ^ (n' + 1) * Y = ((X ^ (m' + 1) * Z ^ (n' + 1)) * P.op *
      spatialProj S.B) * P.op by dsimp only [Y]; simp only [mul_assoc]]
    exact htc_rot_B.mul_right P.op
  have htr_YZnXm :
      (Y * Z ^ (n' + 1) * X ^ (m' + 1) - X ^ (m' + 1) * Z ^ (n' + 1) * Y).operatorTrace =
      (Z ^ (n' + 1) * X ^ (m' + 1) * Y - Y * X ^ (m' + 1) * Z ^ (n' + 1)).operatorTrace := by
    have h1 : (Y * Z ^ (n' + 1) * X ^ (m' + 1)).operatorTrace =
        (Z ^ (n' + 1) * X ^ (m' + 1) * Y).operatorTrace := by
      rw [mul_assoc Y]
      refine operatorTrace_P_spatialProj_P_mul_comm P S.B (Z ^ (n' + 1) * X ^ (m' + 1)) htc_B_rot ?_
      rw [show (Z ^ (n' + 1) * X ^ (m' + 1)) * P.op * spatialProj S.B = P.op * (spatialProj S.C *
          (P.op * (Z ^ n' * X ^ m') * P.op) * spatialProj S.A * P.op * spatialProj S.B) by
        rw [pow_succ' Z n', pow_succ X m']; dsimp only [X, Z]; simp only [mul_assoc,
          P_op_mul_P_op_left]]
      have h := isTraceClassOp_spatialProj_triple_expDecay S.rotate.rotate hmid_dec hP
      simp only [SectorPartition.rotate_A, SectorPartition.rotate_B, SectorPartition.rotate_C] at h
      exact h.mul_left P.op
    have h2 : (X ^ (m' + 1) * Z ^ (n' + 1) * Y).operatorTrace =
        (Y * X ^ (m' + 1) * Z ^ (n' + 1)).operatorTrace := by
      rw [mul_assoc Y]
      refine (operatorTrace_P_spatialProj_P_mul_comm P S.B (X ^ (m' + 1) * Z ^ (n' + 1)) ?_
        htc_rot_B).symm
      rw [show spatialProj S.B * P.op * (X ^ (m' + 1) * Z ^ (n' + 1)) = (spatialProj S.B * P.op *
          spatialProj S.A * (P.op * (X ^ m' * Z ^ n') * P.op) * spatialProj S.C) * P.op by
        rw [pow_succ' X m', pow_succ Z n']; dsimp only [X, Z]; simp only [mul_assoc,
          P_op_mul_P_op_left]]
      have h := isTraceClassOp_spatialProj_triple_expDecay S.reflect.rotate hP hm_dec
      simp only [SectorPartition.rotate_A, SectorPartition.rotate_B, SectorPartition.rotate_C,
        SectorPartition.reflect_A, SectorPartition.reflect_B, SectorPartition.reflect_C] at h
      exact h.mul_right P.op
    rw [operatorTrace_sub htc_YZnXm htc_XmZnY, operatorTrace_sub htc_ZnXmY htc_YXmZn, h1, h2]
  have hS1_mid : ∀ k, 1 ≤ k → k < m' + 1 → IsTraceClassOp (X ^ (m' + 1 - k) * Y * Z ^ (n' + 1)) ∧
      IsTraceClassOp (Z ^ (n' + 1) * Y * X ^ (m' + 1 - k)) := fun k _ hk ↦
    ⟨isTraceClassOp_triple_sector_pow P S (by omega) hn, (by
      simpa only [SectorPartition.reflect_A, SectorPartition.reflect_B,
        SectorPartition.reflect_C] using isTraceClassOp_triple_sector_pow P S.reflect hn
        (by omega))⟩
  have hS1_tc : ∀ k ∈ Finset.range (m' + 2),
      IsTraceClassOp (X ^ (m' + 1 - k) * Y * Z ^ (n' + 1) * X ^ k -
        X ^ k * Z ^ (n' + 1) * Y * X ^ (m' + 1 - k)) := by
    intro k hk; by_cases hk0 : k = 0
    · subst hk0; simpa using htc_core.sub htc_core_bwd
    · by_cases hkm : k = m' + 1
      · subst hkm; simpa using htc_YZnXm.sub htc_XmZnY
      · obtain ⟨h1, h2⟩ := hS1_mid k (by omega) (by have := Finset.mem_range.mp hk; omega)
        exact (h1.mul_right _).sub (h2.mul_left _)
  have hS1_tr : ∀ k ∈ Finset.range (m' + 2),
      (X ^ (m' + 1 - k) * Y * Z ^ (n' + 1) * X ^ k -
        X ^ k * Z ^ (n' + 1) * Y * X ^ (m' + 1 - k)).operatorTrace =
      (X ^ (m' + 1) * Y * Z ^ (n' + 1) - Z ^ (n' + 1) * Y * X ^ (m' + 1)).operatorTrace := by
    intro k hk; by_cases hk0 : k = 0
    · subst hk0; simp
    · by_cases hkm : k = m' + 1
      · subst hkm; simpa using htr_YZnXm.trans htr_ZnXmY
      · have hlt : k < m' + 1 := by have := Finset.mem_range.mp hk; omega
        obtain ⟨h1, h2⟩ := hS1_mid k (by omega) hlt
        have e1 : X ^ k * (X ^ (m' + 1 - k) * Y * Z ^ (n' + 1)) = X ^ (m' + 1) * Y * Z ^ (n' + 1) :=
          by rw [← mul_assoc (X ^ k), ← mul_assoc (X ^ k), ← pow_add, Nat.add_sub_cancel' hlt.le]
        have e2 : (Z ^ (n' + 1) * Y * X ^ (m' + 1 - k)) * X ^ k = Z ^ (n' + 1) * Y * X ^ (m' + 1) :=
          by rw [mul_assoc, mul_assoc, ← pow_add, Nat.sub_add_cancel hlt.le]; simp only [mul_assoc]
        dsimp only [X, Y, Z] at e1 e2
        rw [show X ^ k * Z ^ (n' + 1) * Y * X ^ (m' + 1 - k) = X ^ k * (Z ^ (n' + 1) * Y *
            X ^ (m' + 1 - k)) by simp only [mul_assoc], operatorTrace_sub (h1.mul_right _)
            (h2.mul_left _), operatorTrace_sub htc_core htc_core_bwd,
          ← operatorTrace_mul_comm h1 (X ^ k), operatorTrace_mul_comm h2 (X ^ k), e1, e2]
  have hS2_tc : ∀ l ∈ Finset.range (n' + 1),
      IsTraceClassOp (Z ^ (n' + 1 - l) * X ^ (m' + 1) * Y * Z ^ l -
        Z ^ l * Y * X ^ (m' + 1) * Z ^ (n' + 1 - l)) := fun l hl ↦
    let ⟨h1, h2, _⟩ := operatorTrace_ZnXmY_sub_YXmZn P S hm
      (by have := Finset.mem_range.mp hl; omega : 1 ≤ n' + 1 - l)
    (h1.mul_right _).sub (h2.mul_left _)
  have hS2_tr : ∀ l ∈ Finset.range (n' + 1),
      (Z ^ (n' + 1 - l) * X ^ (m' + 1) * Y * Z ^ l -
        Z ^ l * Y * X ^ (m' + 1) * Z ^ (n' + 1 - l)).operatorTrace =
      (X ^ (m' + 1) * Y * Z ^ (n' + 1) - Z ^ (n' + 1) * Y * X ^ (m' + 1)).operatorTrace := by
    intro l hl; have hlt : l < n' + 1 := Finset.mem_range.mp hl
    obtain ⟨h1, h2, _⟩ := operatorTrace_ZnXmY_sub_YXmZn P S hm (by omega : 1 ≤ n' + 1 - l)
    have e1 : Z ^ l * (Z ^ (n' + 1 - l) * X ^ (m' + 1) * Y) = Z ^ (n' + 1) * X ^ (m' + 1) * Y :=
      by rw [← mul_assoc (Z ^ l), ← mul_assoc (Z ^ l), ← pow_add, Nat.add_sub_cancel' hlt.le]
    have e2 : (Y * X ^ (m' + 1) * Z ^ (n' + 1 - l)) * Z ^ l = Y * X ^ (m' + 1) * Z ^ (n' + 1) :=
      by rw [mul_assoc, mul_assoc, ← pow_add, Nat.sub_add_cancel hlt.le]; simp only [mul_assoc]
    dsimp only [X, Y, Z] at e1 e2 ⊢
    rw [← htr_ZnXmY, show Z ^ l * Y * X ^ (m' + 1) * Z ^ (n' + 1 - l) =
        Z ^ l * (Y * X ^ (m' + 1) * Z ^ (n' + 1 - l)) by simp only [mul_assoc],
      operatorTrace_sub (h1.mul_right _) (h2.mul_left _), operatorTrace_sub htc_ZnXmY htc_YXmZn,
      ← operatorTrace_mul_comm h1 (Z ^ l), operatorTrace_mul_comm h2 (Z ^ l), e1, e2]
  have halg := sum_cyclic_general_alg P X Y Z hsum (P_mul_sectorProj P S.A)
    (P_mul_sectorProj P S.C) hm hn
  have htr_eq : ((m' + 1 + (n' + 1) + 1 : ℕ) : ℂ) *
      (X ^ (m' + 1) * Y * Z ^ (n' + 1) - Z ^ (n' + 1) * Y * X ^ (m' + 1)).operatorTrace =
      (Z ^ (n' + 1) * X ^ (m' + 1) - X ^ (m' + 1) * Z ^ (n' + 1)).operatorTrace := by
    rw [← halg, operatorTrace_add (isTraceClassOp_finset_sum _ _ hS1_tc)
        (isTraceClassOp_finset_sum _ _ hS2_tc), operatorTrace_finset_sum _ _ hS1_tc,
      operatorTrace_finset_sum _ _ hS2_tc, Finset.sum_congr rfl hS1_tr,
      Finset.sum_congr rfl hS2_tr, Finset.sum_const, Finset.sum_const, Finset.card_range,
      Finset.card_range]
    simp only [nsmul_eq_mul, Nat.cast_add, Nat.cast_one]; ring
  dsimp only [X, Y, Z] at htr_eq
  rw [alphaThree_def, alphaTwo_def]
  simp only [SectorPartition.rotate_A, SectorPartition.rotate_B, SectorPartition.rotate_C]
  rw [show (m'.succ : ℂ) + (n'.succ : ℂ) + 1 = ((m' + 1 + (n' + 1) + 1 : ℕ) : ℂ) by push_cast; ring,
    show ∀ a b c : ℂ, a * (b * c) = b * (a * c) from fun a b c ↦ by ring]
  change (12 * (Real.pi : ℂ) * Complex.I) * (((m' + 1 + (n' + 1) + 1 : ℕ) : ℂ) *
      ((P.op * spatialProj S.A * P.op) ^ (m' + 1) * (P.op * spatialProj S.B * P.op) *
        (P.op * spatialProj S.C * P.op) ^ (n' + 1) - (P.op * spatialProj S.C * P.op) ^ (n' + 1) *
        (P.op * spatialProj S.B * P.op) * (P.op * spatialProj S.A * P.op) ^ (m' + 1)).operatorTrace)
    = _
  rw [htr_eq]; ring

private lemma alphaThree_alphaTwo_row_one_rel {σ : Type*} [Fintype σ] (P : GappedProjector σ)
    (S : SectorPartition) {m : ℕ} (hm : 1 ≤ m) :
    ((m : ℂ) + 2) * alphaThree P S m 1 = 3 * alphaTwo P S m 1 := by
  let X := P.op * spatialProj S.A * P.op
  let Y := P.op * spatialProj S.B * P.op
  let Z := P.op * spatialProj S.C * P.op
  have hsum : X + Y + Z = P.op := by
    dsimp only [X, Y, Z]
    rw [show P.op * spatialProj S.A * P.op + P.op * spatialProj S.B * P.op +
        P.op * spatialProj S.C * P.op = P.op * (spatialProj S.A + spatialProj S.B +
        spatialProj S.C) * P.op by simp only [mul_add, add_mul],
      spatialProj_add_compl_of_tripartition S, mul_one, P.isIdempotent]
  have hY : Y = P.op - X - Z := by rw [sub_sub, eq_sub_iff_add_eq, ← hsum]; abel
  have hPXm : P.op * X ^ m = X ^ m ∧ X ^ m * P.op = X ^ m :=
    P_mul_pow_eq P (P_mul_sectorProj P S.A) hm
  have hZX_eq : Z * X ^ m - X ^ m * Z = X ^ m * Y - Y * X ^ m := by
    have hpow : X ^ m * X = X * X ^ m := by rw [← pow_succ, pow_succ']
    rw [hY]; simp only [mul_sub, sub_mul, hPXm.1, hPXm.2, hpow]; abel
  have hrot := alphaThree_alphaTwo_rotate_rel P S hm le_rfl
  rw [alphaTwo_def] at hrot
  simp only [SectorPartition.rotate_A, SectorPartition.rotate_B, SectorPartition.rotate_C,
    pow_one, Nat.cast_one] at hrot
  have hZX' := congrArg ContinuousLinearMap.operatorTrace hZX_eq
  rw [alphaTwo_def, pow_one]; dsimp only [X, Y, Z] at hZX'; rw [hZX'] at hrot
  linear_combination hrot

private lemma binom_alt_div_succ (m : ℕ) :
    ∑ j ∈ Finset.Icc 1 m, ((m.choose j : ℂ) * (-1 : ℂ) ^ j) / ((j : ℂ) + 1) =
      -(m : ℂ) / ((m : ℂ) + 1) := by
  have hm1 : ((m : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
  apply mul_left_cancel₀ hm1
  rw [Finset.mul_sum, mul_div_cancel₀ _ hm1]
  have hterm : ∀ j ∈ Finset.Icc 1 m,
      ((m : ℂ) + 1) * (((m.choose j : ℂ) * (-1 : ℂ) ^ j) / ((j : ℂ) + 1)) =
        ((m + 1).choose (j + 1) : ℂ) * (-1 : ℂ) ^ j := fun j _ ↦ by
    have hj1 : ((j : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero j
    have hC : ((m : ℂ) + 1) * (m.choose j : ℂ) = ((m + 1).choose (j + 1) : ℂ) * ((j : ℂ) + 1) :=
      by exact_mod_cast Nat.add_one_mul_choose_eq m j
    field_simp [hj1]; rw [hC]; ring
  rw [Finset.sum_congr rfl hterm, ← Finset.Ico_succ_right_eq_Icc, Finset.sum_Ico_eq_sum_range]
  simp only [Order.succ_eq_add_one, Nat.add_sub_cancel]
  have halt : (∑ k ∈ Finset.range (m + 2), ((-1 : ℂ) ^ k * ((m + 1).choose k : ℂ))) = 0 := by
    exact_mod_cast Int.alternating_sum_range_choose_of_ne (Nat.succ_ne_zero m)
  rw [Finset.sum_range_succ', Finset.sum_range_succ'] at halt
  simp only [zero_add, pow_zero, pow_one, one_mul, Nat.choose_zero_right, Nat.choose_one_right,
    Nat.cast_add, Nat.cast_one, neg_one_mul] at halt
  have hshift : (∑ x ∈ Finset.range m, (-1 : ℂ) ^ (x + 2) * ((m + 1).choose (x + 2) : ℂ)) =
      (m : ℂ) := by
    change (∑ k ∈ Finset.range m, (-1 : ℂ) ^ (k + 1 + 1) * ((m + 1).choose (k + 1 + 1) : ℂ)) = _
    linear_combination halt
  rw [show ∑ k ∈ Finset.range m, ((m + 1).choose (1 + k + 1) : ℂ) * (-1 : ℂ) ^ (1 + k) =
      -∑ k ∈ Finset.range m, (-1 : ℂ) ^ (k + 2) * ((m + 1).choose (k + 2) : ℂ) by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by
      rw [show 1 + k + 1 = k + 2 by omega, show k + 2 = (1 + k) + 1 by omega,
        pow_succ (-1 : ℂ) (1 + k)]; ring, hshift]

private lemma binom_alt_div_succ_mul (m : ℕ) (hm : 1 ≤ m) :
    ∑ j ∈ Finset.Icc 1 m,
        (((m - 1).choose (j - 1) : ℂ) * (-1 : ℂ) ^ (j - 1)) / (((j : ℂ) + 1) * ((j : ℂ) + 2)) =
      1 / (((m : ℂ) + 1) * ((m : ℂ) + 2)) := by
  obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  have hm0 : ((m' : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m'
  have hm1 : ((m' : ℂ) + 2) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (m' + 1)
  have hm2 : ((m' : ℂ) + 3) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (m' + 2)
  apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero hm0 hm1) hm2)
  rw [Finset.mul_sum, ← Finset.Ico_succ_right_eq_Icc, Finset.sum_Ico_eq_sum_range]
  simp only [Nat.succ_eq_add_one, Order.succ_eq_add_one, Nat.add_sub_cancel,
    Nat.add_sub_cancel_left]
  have hterm : ∀ k ∈ Finset.range (m' + 1),
      ((m' : ℂ) + 1) * ((m' : ℂ) + 2) * ((m' : ℂ) + 3) * (((m'.choose k : ℂ) * (-1 : ℂ) ^ k) /
          ((((1 + k : ℕ) : ℂ) + 1) * (((1 + k : ℕ) : ℂ) + 2))) =
      ((m' : ℂ) + 3) * (((m' + 2).choose (k + 2) : ℂ) * (-1 : ℂ) ^ k) -
        2 * (((m' + 3).choose (k + 3) : ℂ) * (-1 : ℂ) ^ k) := fun k _ ↦ by
    have hk2 : ((k : ℂ) + 2) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (k + 1)
    have hk3 : ((k : ℂ) + 3) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (k + 2)
    have hC1 : ((m' : ℂ) + 1) * (m'.choose k : ℂ) =
        ((m' + 1).choose (k + 1) : ℂ) * ((k : ℂ) + 1) := by
      exact_mod_cast Nat.add_one_mul_choose_eq m' k
    have hC2 : ((m' : ℂ) + 2) * ((m' + 1).choose (k + 1) : ℂ) =
        ((m' + 2).choose (k + 2) : ℂ) * ((k : ℂ) + 2) := by
      exact_mod_cast Nat.add_one_mul_choose_eq (m' + 1) (k + 1)
    have hC3 : ((m' : ℂ) + 3) * ((m' + 2).choose (k + 2) : ℂ) =
        ((m' + 3).choose (k + 3) : ℂ) * ((k : ℂ) + 3) := by
      exact_mod_cast Nat.add_one_mul_choose_eq (m' + 2) (k + 2)
    have h1 : ((m' : ℂ) + 2) * ((m' : ℂ) + 1) * (m'.choose k : ℂ) =
        ((m' + 2).choose (k + 2) : ℂ) * ((k : ℂ) + 1) * ((k : ℂ) + 2) := by
      linear_combination ((m' : ℂ) + 2) * hC1 + ((k : ℂ) + 1) * hC2
    have hcore : ((m' : ℂ) + 1) * ((m' : ℂ) + 2) * ((m' : ℂ) + 3) * (m'.choose k : ℂ) /
        (((k : ℂ) + 2) * ((k : ℂ) + 3)) =
        ((m' : ℂ) + 3) * ((m' + 2).choose (k + 2) : ℂ) - 2 * ((m' + 3).choose (k + 3) : ℂ) := by
      field_simp [hk2, hk3]; linear_combination ((m' : ℂ) + 3) * h1 - 2 * ((k : ℂ) + 2) * hC3
    rw [show (((1 + k : ℕ) : ℂ) + 1) = (k : ℂ) + 2 by push_cast; ring,
      show (((1 + k : ℕ) : ℂ) + 2) = (k : ℂ) + 3 by push_cast; ring]
    calc ((m' : ℂ) + 1) * ((m' : ℂ) + 2) * ((m' : ℂ) + 3) *
          ((m'.choose k : ℂ) * (-1 : ℂ) ^ k / (((k : ℂ) + 2) * ((k : ℂ) + 3)))
        = (((m' : ℂ) + 1) * ((m' : ℂ) + 2) * ((m' : ℂ) + 3) * (m'.choose k : ℂ) /
            (((k : ℂ) + 2) * ((k : ℂ) + 3))) * (-1 : ℂ) ^ k := by ring
      _ = _ := by rw [hcore]; ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have halt2 : (∑ k ∈ Finset.range (m' + 3), ((-1 : ℂ) ^ k * ((m' + 2).choose k : ℂ))) = 0 := by
    exact_mod_cast Int.alternating_sum_range_choose_of_ne (Nat.succ_ne_zero (m' + 1))
  have halt3 : (∑ k ∈ Finset.range (m' + 4), ((-1 : ℂ) ^ k * ((m' + 3).choose k : ℂ))) = 0 := by
    exact_mod_cast Int.alternating_sum_range_choose_of_ne (Nat.succ_ne_zero (m' + 2))
  rw [Finset.sum_range_succ', Finset.sum_range_succ'] at halt2
  rw [Finset.sum_range_succ', Finset.sum_range_succ', Finset.sum_range_succ'] at halt3
  simp only [zero_add, pow_zero, pow_one, one_mul, Nat.choose_zero_right, Nat.choose_one_right,
    Nat.cast_add, Nat.cast_one, neg_one_mul] at halt2 halt3
  have hsum2 : (∑ k ∈ Finset.range (m' + 1), ((m' + 2).choose (k + 2) : ℂ) * (-1 : ℂ) ^ k) =
      (m' : ℂ) + 1 := by
    rw [show ∑ k ∈ Finset.range (m' + 1), ((m' + 2).choose (k + 2) : ℂ) * (-1 : ℂ) ^ k =
        ∑ k ∈ Finset.range (m' + 1), (-1 : ℂ) ^ (k + 1 + 1) * ((m' + 2).choose (k + 1 + 1) : ℂ)
      from Finset.sum_congr rfl fun k _ ↦ by
        rw [show k + 1 + 1 = k + 2 by omega, pow_add, mul_comm]; simp]
    linear_combination halt2
  have hch2 : (2 : ℂ) * ((m' + 3).choose 2 : ℂ) = ((m' : ℂ) + 3) * ((m' : ℂ) + 2) := by
    have h1 := Nat.choose_succ_right_eq (m' + 3) 1; simp only [Nat.choose_one_right] at h1
    exact_mod_cast (by rw [mul_comm]; exact h1 : 2 * (m' + 3).choose 2 = (m' + 3) * (m' + 2))
  have hsum3 : (2 : ℂ) *
      (∑ k ∈ Finset.range (m' + 1), ((m' + 3).choose (k + 3) : ℂ) * (-1 : ℂ) ^ k) =
      ((m' : ℂ) + 3) * ((m' : ℂ) + 2) - 2 * ((m' : ℂ) + 2) := by
    rw [show ∑ k ∈ Finset.range (m' + 1), ((m' + 3).choose (k + 3) : ℂ) * (-1 : ℂ) ^ k =
        -∑ k ∈ Finset.range (m' + 1),
          (-1 : ℂ) ^ (k + 1 + 1 + 1) * ((m' + 3).choose (k + 1 + 1 + 1) : ℂ) by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ by
        rw [show k + 1 + 1 + 1 = k + 3 by omega, pow_add]; ring]
    rw [show (1 : ℕ) + 1 = 2 by rfl, show (-1 : ℂ) ^ 2 = 1 by norm_num, one_mul] at halt3
    linear_combination -2 * halt3 + hch2
  rw [hsum2, hsum3, show ((m' : ℂ) + 3) * ((m' : ℂ) + 1) -
      (((m' : ℂ) + 3) * ((m' : ℂ) + 2) - 2 * ((m' : ℂ) + 2)) = (m' : ℂ) + 1 by ring]
  push_cast
  rw [show (m' : ℂ) + 1 + 1 = (m' : ℂ) + 2 by ring, show (m' : ℂ) + 1 + 2 = (m' : ℂ) + 3 by ring]
  field_simp [hm1, hm2]

private lemma alphaTwo_row_one_closed {σ : Type*} [Fintype σ] (P : GappedProjector σ) :
    ∀ m : ℕ, 1 ≤ m → ∀ S : SectorPartition,
      alphaTwo P S m 1 = (2 / ((m : ℂ) + 1)) * realSpaceChern P S := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro hm S; by_cases hm1 : m = 1
    · subst hm1; rw [alphaTwo_one_one P S]; norm_num
    · have hm2 : 2 ≤ m := by omega
      have hsub : m - 1 + 1 = m := by omega
      have hdiff : ∀ T : SectorPartition,
          alphaTwo P T m 1 - (-1 : ℂ) ^ m * alphaTwo P T.rotate.rotate m 1 =
            ((2 - (-1 : ℂ) ^ m * 2) / ((m : ℂ) + 1)) * realSpaceChern P T := by
        intro T; have hrel := alphaTwo_ofSector_rel P T le_rfl hm
        rw [Finset.Icc_self, Finset.sum_singleton, Nat.choose_self, Nat.cast_one, pow_one,
          one_mul, neg_one_mul, neg_neg] at hrel
        have hsplit : ∑ j ∈ Finset.Icc 1 m,
            ((m.choose j : ℂ) * (-1 : ℂ) ^ j) * alphaTwo P T.rotate.rotate j 1 =
            (∑ j ∈ Finset.Icc 1 (m - 1), ((m.choose j : ℂ) * (-1 : ℂ) ^ j) *
              alphaTwo P T.rotate.rotate j 1) + (-1 : ℂ) ^ m * alphaTwo P T.rotate.rotate m 1 := by
          conv_lhs => rw [← hsub, Finset.sum_Icc_succ_top (by omega : 1 ≤ m - 1 + 1)]
          rw [hsub, Nat.choose_self, Nat.cast_one, one_mul]
        have hih_sum : ∑ j ∈ Finset.Icc 1 (m - 1),
            ((m.choose j : ℂ) * (-1 : ℂ) ^ j) * alphaTwo P T.rotate.rotate j 1 =
            (∑ j ∈ Finset.Icc 1 (m - 1), ((m.choose j : ℂ) * (-1 : ℂ) ^ j) / ((j : ℂ) + 1)) *
              (2 * realSpaceChern P T) := by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j hj ↦ ?_
          have hj_mem := Finset.mem_Icc.mp hj
          rw [ih j (by have := hj_mem.2; omega) hj_mem.1 T.rotate.rotate, realSpaceChern_cyclic,
            realSpaceChern_cyclic]; ring
        have hbin : ∑ j ∈ Finset.Icc 1 (m - 1),
            ((m.choose j : ℂ) * (-1 : ℂ) ^ j) / ((j : ℂ) + 1) =
            -(m : ℂ) / ((m : ℂ) + 1) - (-1 : ℂ) ^ m / ((m : ℂ) + 1) := by
          have hfull := binom_alt_div_succ m
          conv at hfull => lhs; rw [← hsub, Finset.sum_Icc_succ_top (by omega : 1 ≤ m - 1 + 1)]
          rw [hsub, Nat.choose_self, Nat.cast_one, one_mul] at hfull; exact eq_sub_of_add_eq hfull
        rw [hsplit, hih_sum, hbin] at hrel
        have hm1' : ((m : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
        have hcalc : alphaTwo P T m 1 - (-1 : ℂ) ^ m * alphaTwo P T.rotate.rotate m 1 =
            2 * realSpaceChern P T + (-(m : ℂ) / ((m : ℂ) + 1) -
              (-1 : ℂ) ^ m / ((m : ℂ) + 1)) * (2 * realSpaceChern P T) := by
          linear_combination -hrel
        rw [hcalc]; field_simp [hm1']; ring
      rcases Nat.even_or_odd m with heven | hodd
      · have hrot_eq : alphaTwo P S m 1 = alphaTwo P S.rotate.rotate m 1 := by
          have hd := hdiff S
          rw [heven.neg_one_pow, one_mul,
            show ((2 - (1 : ℂ) * 2) / ((m : ℂ) + 1)) * realSpaceChern P S = 0 by ring] at hd
          exact sub_eq_zero.mp hd
        have hm2' : ((m : ℂ) + 2) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (m + 1)
        have h3_symm : alphaThree P S 1 m = alphaThree P S m 1 := by
          have h1 := alphaThree_alphaTwo_rotate_rel P S le_rfl hm
          rw [Nat.cast_one, show (1 : ℂ) + (m : ℂ) + 1 = (m : ℂ) + 2 by ring, ← hrot_eq,
            ← alphaThree_alphaTwo_row_one_rel P S hm] at h1
          exact mul_left_cancel₀ hm2' h1
        have hrow := alphaThree_row_one P S hm
        have hneg_prev : (-1 : ℂ) ^ (m - 1) = -1 :=
          Odd.neg_one_pow (by obtain ⟨k, rfl⟩ := heven; exact ⟨k - 1, by omega⟩)
        conv at hrow => rhs; rw [← hsub, Finset.sum_Icc_succ_top (by omega : 1 ≤ m - 1 + 1)]
        rw [hsub, Nat.choose_self, Nat.cast_one, one_mul, hneg_prev, neg_one_mul, h3_symm] at hrow
        have hih_sum : ∑ j ∈ Finset.Icc 1 (m - 1),
            (((m - 1).choose (j - 1) : ℂ) * (-1 : ℂ) ^ (j - 1)) * alphaThree P S 1 j =
            (∑ j ∈ Finset.Icc 1 (m - 1), (((m - 1).choose (j - 1) : ℂ) * (-1 : ℂ) ^ (j - 1)) /
              (((j : ℂ) + 1) * ((j : ℂ) + 2))) * (6 * realSpaceChern P S) := by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j hj ↦ ?_
          have hj_mem := Finset.mem_Icc.mp hj
          have hj3 := alphaThree_alphaTwo_rotate_rel P S le_rfl hj_mem.1
          have hj2 := ih j (by have := hj_mem.2; omega) hj_mem.1 S.rotate.rotate
          rw [realSpaceChern_cyclic, realSpaceChern_cyclic] at hj2
          have hj2_ne : ((j : ℂ) + 2) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (j + 1)
          rw [Nat.cast_one, show (1 : ℂ) + (j : ℂ) + 1 = (j : ℂ) + 2 by ring, hj2] at hj3
          have h3j : alphaThree P S 1 j =
              (6 / (((j : ℂ) + 1) * ((j : ℂ) + 2))) * realSpaceChern P S := by
            apply mul_left_cancel₀ hj2_ne; rw [hj3]; field_simp [hj2_ne]; ring
          rw [h3j]; ring
        have hbin_sum : ∑ j ∈ Finset.Icc 1 (m - 1), (((m - 1).choose (j - 1) : ℂ) *
              (-1 : ℂ) ^ (j - 1)) / (((j : ℂ) + 1) * ((j : ℂ) + 2)) =
            2 / (((m : ℂ) + 1) * ((m : ℂ) + 2)) := by
          have hfull := binom_alt_div_succ_mul m hm
          conv at hfull => lhs; rw [← hsub, Finset.sum_Icc_succ_top (by omega : 1 ≤ m - 1 + 1)]
          rw [hsub, Nat.choose_self, Nat.cast_one, one_mul, hneg_prev] at hfull
          linear_combination hfull
        rw [hih_sum, hbin_sum] at hrow
        have ha3 : alphaThree P S m 1 =
            (6 / (((m : ℂ) + 1) * ((m : ℂ) + 2))) * realSpaceChern P S := by
          linear_combination (1 / 2 : ℂ) * hrow
        have hrel23 := alphaThree_alphaTwo_row_one_rel P S hm; rw [ha3] at hrel23
        have hm1' : ((m : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
        apply mul_left_cancel₀ (show (3 : ℂ) ≠ 0 by norm_num)
        rw [← hrel23]; field_simp [hm1', hm2']; ring
      · have hd1 := hdiff S; have hd2 := hdiff S.rotate; have hd3 := hdiff S.rotate.rotate
        have hrot3 : ∀ T : SectorPartition,
            alphaTwo P T.rotate.rotate.rotate m 1 = alphaTwo P T m 1 := fun T ↦ by
          rw [alphaTwo_def, alphaTwo_def]
          simp only [SectorPartition.rotate_A, SectorPartition.rotate_B, SectorPartition.rotate_C]
        rw [hodd.neg_one_pow] at hd1 hd2 hd3
        rw [realSpaceChern_cyclic, hrot3 S] at hd2
        rw [realSpaceChern_cyclic, realSpaceChern_cyclic, hrot3 S.rotate] at hd3
        rw [show (2 - (-1 : ℂ) * 2) / ((m : ℂ) + 1) = 4 / ((m : ℂ) + 1) by ring] at hd1 hd2 hd3
        linear_combination (1 / 2 : ℂ) * (hd1 + hd2 - hd3)

private lemma alphaThree_one_row_closed {σ : Type*} [Fintype σ] (P : GappedProjector σ)
    (S : SectorPartition) {n : ℕ} (hn : 1 ≤ n) :
    alphaThree P S 1 n = (6 / (((n : ℂ) + 1) * ((n : ℂ) + 2))) * realSpaceChern P S := by
  have h1 := alphaThree_alphaTwo_rotate_rel P S le_rfl hn
  have h2 := alphaTwo_row_one_closed P n hn S.rotate.rotate
  rw [realSpaceChern_cyclic, realSpaceChern_cyclic] at h2
  have hn2 : ((n : ℂ) + 2) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (n + 1)
  rw [Nat.cast_one, show (1 : ℂ) + (n : ℂ) + 1 = (n : ℂ) + 2 by ring, h2] at h1
  apply mul_left_cancel₀ hn2; rw [h1]; field_simp [hn2]; ring

/-- Closed-form formula for the three-sector generalized Chern invariant (Eqs. 2.8, A.1):
$\alpha_3(m, n) = \frac{6 m! n!}{(m + n + 1)!} \nu(P)$ for all $m, n \ge 1$. -/
theorem alphaThree_eq {σ : Type*} [Fintype σ] (P : GappedProjector σ)
    (S : SectorPartition) {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    alphaThree P S m n =
      ((6 * m.factorial * n.factorial : ℝ) / ((m + n + 1).factorial : ℝ) : ℂ) *
        realSpaceChern P S := by
  induction m generalizing n with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero =>
      rw [zero_add, alphaThree_one_row_closed P S hn]
      have hfac : ((1 + n + 1).factorial : ℂ) =
          (((n : ℂ) + 1) * ((n : ℂ) + 2)) * (n.factorial : ℂ) := by
        rw [show 1 + n + 1 = (n + 1) + 1 by omega, Nat.factorial_succ, Nat.factorial_succ]
        push_cast; ring
      push_cast; rw [Nat.factorial_one, hfac]
      field_simp [show ((n : ℂ) + 1) ≠ 0 by exact_mod_cast Nat.succ_ne_zero n,
        show ((n : ℂ) + 2) ≠ 0 by exact_mod_cast Nat.succ_ne_zero (n + 1),
        show (n.factorial : ℂ) ≠ 0 by exact_mod_cast Nat.factorial_ne_zero n]; ring
    | succ m =>
      have hm1 : 1 ≤ m + 1 := Nat.succ_pos m
      rw [alphaThree_rec_aux P S (by omega : 1 < m + 2) hn, show m + 2 - 1 = m + 1 by omega,
        ih hm1 hn, ih hm1 (by omega : 1 ≤ n + 1)]
      have hfac1 : ((m + 1 + 1 + n + 1).factorial : ℂ) =
          ((m + 1 + n + 1).factorial : ℂ) * ((m : ℂ) + n + 3) := by
        rw [show m + 1 + 1 + n + 1 = (m + 1 + n + 1) + 1 by omega, Nat.factorial_succ]
        push_cast; ring
      rw [show m + 1 + (n + 1) + 1 = m + 1 + 1 + n + 1 by omega]
      push_cast; rw [hfac1, Nat.factorial_succ (m + 1), Nat.factorial_succ n]; push_cast
      field_simp [show ((m + 1 + n + 1).factorial : ℂ) ≠ 0 by
        exact_mod_cast Nat.factorial_ne_zero _,
        show ((m : ℂ) + n + 3) ≠ 0 by exact_mod_cast Nat.succ_ne_zero (m + n + 2)]; ring

/-- Closed-form formula for the two-sector commutator invariant (Eqs. 2.9, A.2):
$\alpha_2(m, n) = \frac{2 m! n!}{(m + n)!} \nu(P)$ for all $m, n \ge 1$. -/
theorem alphaTwo_eq {σ : Type*} [Fintype σ] (P : GappedProjector σ)
    (S : SectorPartition) {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    alphaTwo P S m n =
      ((2 * m.factorial * n.factorial : ℝ) / ((m + n).factorial : ℝ) : ℂ) *
        realSpaceChern P S := by
  have hrel := alphaThree_alphaTwo_rotate_rel P S.rotate hn hm
  have hrot3 : alphaTwo P S.rotate.rotate.rotate m n = alphaTwo P S m n := by
    rw [alphaTwo_def, alphaTwo_def]
    simp only [SectorPartition.rotate_A, SectorPartition.rotate_B, SectorPartition.rotate_C]
  rw [hrot3, alphaThree_eq P S.rotate hn hm, realSpaceChern_cyclic] at hrel
  have hfac : ((n + m + 1).factorial : ℂ) = (n + m + 1 : ℂ) * ((m + n).factorial : ℂ) := by
    rw [add_comm n m, Nat.factorial_succ]; push_cast; ring
  push_cast at hrel ⊢; rw [hfac] at hrel
  apply mul_left_cancel₀ (show (3 : ℂ) ≠ 0 by norm_num); rw [← hrel]
  field_simp [show (n + m + 1 : ℂ) ≠ 0 by exact_mod_cast Nat.succ_ne_zero (n + m),
    show ((m + n).factorial : ℂ) ≠ 0 by exact_mod_cast Nat.factorial_ne_zero _]; ring

/-- Recurrence relation for $\alpha_3(m, n)$ (Eq. A.6):
$\alpha_3(m, n) = \alpha_3(m - 1, n) - \alpha_3(m - 1, n + 1)$ for all $m \ge 1$ and $n \ge 1$. -/
theorem alphaThree_rec {σ : Type*} [Fintype σ] (P : GappedProjector σ)
    (S : SectorPartition) {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    alphaThree P S m n = alphaThree P S (m - 1) n - alphaThree P S (m - 1) (n + 1) := by
  rcases lt_or_eq_of_le hm with hm1 | rfl
  · exact alphaThree_rec_aux P S hm1 hn
  · have h0 : ∀ k : ℕ, 1 ≤ k → alphaThree P S 0 k = (6 / ((k : ℂ) + 1)) * realSpaceChern P S :=
      fun k hk ↦ by
        have hA2 : alphaThree P S 0 k = 3 * alphaTwo P S.rotate 1 k := by
          rw [alphaThree_def, alphaTwo_def, SectorPartition.rotate_A, SectorPartition.rotate_B]
          simp only [pow_zero, pow_one, one_mul, mul_one]; ring
        rw [hA2, alphaTwo_eq P S.rotate le_rfl hk, realSpaceChern_cyclic]
        have hs : (3 : ℂ) * ((2 * (1 : ℕ).factorial * k.factorial : ℝ) /
            ((1 + k).factorial : ℝ) : ℂ) = (6 / ((k : ℂ) + 1)) := by
          have hr : (3 : ℝ) * (2 * ((1 : ℕ).factorial : ℝ) * k.factorial /
              ((1 + k).factorial : ℝ)) = 6 / ((k : ℝ) + 1) := by
            rw [Nat.factorial_one, add_comm 1 k, Nat.factorial_succ]; push_cast; field_simp; ring
          simpa using congrArg Complex.ofReal hr
        rw [← mul_assoc, hs]
    rw [Nat.sub_self, alphaThree_eq P S le_rfl hn, h0 n hn, h0 (n + 1) (by omega)]
    have hs : ((6 * (1 : ℕ).factorial * n.factorial : ℝ) / ((1 + n + 1).factorial : ℝ) : ℂ) =
        6 / ((n : ℂ) + 1) - 6 / (((n + 1 : ℕ) : ℂ) + 1) := by
      have hr : (6 * ((1 : ℕ).factorial : ℝ) * n.factorial / ((1 + n + 1).factorial : ℝ)) =
          6 / ((n : ℝ) + 1) - 6 / ((n : ℝ) + 1 + 1) := by
        rw [Nat.factorial_one, show 1 + n + 1 = (n + 1) + 1 by omega,
          Nat.factorial_succ, Nat.factorial_succ]; push_cast; field_simp; ring
      simpa using congrArg Complex.ofReal hr
    rw [hs, sub_mul]

/-- Coupling relation between the three-sector and two-sector invariants (Eq. A.11):
$(m + n + 1) \alpha_3(m, n) = 3 \alpha_2(m, n)$ for all $m, n \ge 1$. -/
theorem alphaThree_alphaTwo_rel {σ : Type*} [Fintype σ] (P : GappedProjector σ)
    (S : SectorPartition) {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    (m + n + 1 : ℂ) * alphaThree P S m n = 3 * alphaTwo P S m n := by
  rw [alphaThree_eq P S hm hn, alphaTwo_eq P S hm hn]
  have hfac : ((m + n + 1).factorial : ℂ) = (m + n + 1 : ℂ) * ((m + n).factorial : ℂ) := by
    rw [Nat.factorial_succ]; push_cast; ring
  have h1 : (m + n + 1 : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (m + n)
  have h2 : ((m + n).factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  push_cast; rw [hfac]; field_simp [h1, h2]; ring

/-- Symmetric boundary expansion for $\alpha_3(m, 1)$ in terms of $\alpha_3(j, 1)$ (Eq. A.7). -/
theorem alphaThree_row_one_symm {σ : Type*} [Fintype σ] (P : GappedProjector σ)
    (S : SectorPartition) {m : ℕ} (hm : 1 ≤ m) :
    alphaThree P S m 1 =
      ∑ j ∈ Finset.Icc 1 m,
        (((m - 1).choose (j - 1) : ℂ) * (-1 : ℂ) ^ (j - 1)) * alphaThree P S j 1 := by
  rw [alphaThree_row_one P S hm]; refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj1 := (Finset.mem_Icc.mp hj).1
  rw [alphaThree_eq P S le_rfl hj1, alphaThree_eq P S hj1 le_rfl]
  simp only [Nat.factorial_one, add_comm 1 j]; push_cast; ring

/-- Coupled four-quadrant sum identity for $\alpha_2$ (Eq. A.9, derived via
`GenFourQuadrantPartition.ofSector S`). -/
theorem alphaTwo_two_chern_sum {σ : Type*} [Fintype σ] (P : GappedProjector σ)
    (S : SectorPartition) {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    2 * realSpaceChern P S =
      -(∑ j ∈ Finset.Icc 1 m, ((m.choose j : ℂ) * (-1 : ℂ) ^ j) * alphaTwo P S j n) -
        ∑ j ∈ Finset.Icc 1 n, ((n.choose j : ℂ) * (-1 : ℂ) ^ j) * alphaTwo P S m j := by
  have h := alphaTwo_ofSector_rel P S hm hn
  have h1 : ∑ j ∈ Finset.Icc 1 m, ((m.choose j : ℂ) * (-1 : ℂ) ^ j) * alphaTwo P S n j =
      ∑ j ∈ Finset.Icc 1 m, ((m.choose j : ℂ) * (-1 : ℂ) ^ j) * alphaTwo P S j n := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [alphaTwo_eq P S hn (Finset.mem_Icc.mp hj).1, alphaTwo_eq P S (Finset.mem_Icc.mp hj).1 hn]
    simp only [mul_comm (n.factorial : ℝ) (j.factorial : ℝ), add_comm n j, mul_assoc]
  have h2 : ∑ j ∈ Finset.Icc 1 n, ((n.choose j : ℂ) * (-1 : ℂ) ^ j) *
      alphaTwo P S.rotate.rotate j m =
      ∑ j ∈ Finset.Icc 1 n, ((n.choose j : ℂ) * (-1 : ℂ) ^ j) * alphaTwo P S m j := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [alphaTwo_eq P S.rotate.rotate (Finset.mem_Icc.mp hj).1 hm,
      alphaTwo_eq P S hm (Finset.mem_Icc.mp hj).1, realSpaceChern_cyclic, realSpaceChern_cyclic]
    simp only [mul_comm (j.factorial : ℝ) (m.factorial : ℝ), add_comm j m, mul_assoc]
  rwa [h1, h2] at h

/-- Odd-degree linear recurrence for $\alpha_2(m, 1)$ (Eq. A.10). -/
theorem alphaTwo_row_one {σ : Type*} [Fintype σ] (P : GappedProjector σ)
    (S : SectorPartition) {m : ℕ} (hm : 1 ≤ m) :
    (1 + (-1 : ℂ) ^ (m + 1)) * alphaTwo P S m 1 =
      2 * realSpaceChern P S -
        ∑ j ∈ Finset.Icc 1 (m - 1),
          ((m.choose j : ℂ) * (-1 : ℂ) ^ (j + 1)) * alphaTwo P S j 1 := by
  have h := alphaTwo_two_chern_sum P S hm le_rfl
  rw [Finset.Icc_self, Finset.sum_singleton, Nat.choose_self, Nat.cast_one, pow_one,
    one_mul, neg_one_mul, sub_neg_eq_add] at h
  have hsub : m - 1 + 1 = m := by omega
  conv at h => rhs; lhs; arg 1; rw [← hsub, Finset.sum_Icc_succ_top (by omega : 1 ≤ m - 1 + 1)]
  rw [hsub, Nat.choose_self, Nat.cast_one, one_mul, neg_add] at h
  have hpow : (-1 : ℂ) ^ (m + 1) = -((-1 : ℂ) ^ m) := by rw [pow_succ]; ring
  have hsum : -(∑ j ∈ Finset.Icc 1 (m - 1), ((m.choose j : ℂ) * (-1 : ℂ) ^ j) * alphaTwo P S j 1) =
      ∑ j ∈ Finset.Icc 1 (m - 1), ((m.choose j : ℂ) * (-1 : ℂ) ^ (j + 1)) * alphaTwo P S j 1 := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [pow_succ (-1 : ℂ) j]; ring
  rw [hpow]; linear_combination -h - hsum

/-- Even-degree linear recurrence for $\alpha_2(m, 1)$ (Eq. A.12). -/
theorem alphaTwo_row_one_even {σ : Type*} [Fintype σ] (P : GappedProjector σ)
    (S : SectorPartition) {m : ℕ} (hm : 1 ≤ m) :
    (1 + (-1 : ℂ) ^ m) * (alphaTwo P S m 1 / ((m : ℂ) + 2)) =
      ∑ j ∈ Finset.Icc 1 (m - 1),
        (((m - 1).choose (j - 1) : ℂ) * (-1 : ℂ) ^ (j - 1)) *
          (alphaTwo P S j 1 / ((j : ℂ) + 2)) := by
  have hrow := alphaThree_row_one_symm P S hm
  have hsub : m - 1 + 1 = m := by omega
  conv at hrow => rhs; rw [← hsub, Finset.sum_Icc_succ_top (by omega : 1 ≤ m - 1 + 1)]
  rw [hsub, Nat.choose_self, Nat.cast_one, one_mul] at hrow
  have h3_div : ∀ k, 1 ≤ k → alphaThree P S k 1 = 3 * (alphaTwo P S k 1 / ((k : ℂ) + 2)) :=
    fun k hk ↦ by
      have hk2 : ((k : ℂ) + 2) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (k + 1)
      apply mul_left_cancel₀ hk2; rw [alphaThree_alphaTwo_row_one_rel P S hk]; field_simp [hk2]
  have hj_eq : ∀ j ∈ Finset.Icc 1 (m - 1),
      (((m - 1).choose (j - 1) : ℂ) * (-1 : ℂ) ^ (j - 1)) * alphaThree P S j 1 =
        3 * ((((m - 1).choose (j - 1) : ℂ) * (-1 : ℂ) ^ (j - 1)) *
          (alphaTwo P S j 1 / ((j : ℂ) + 2))) := fun j hj ↦ by
    rw [h3_div j (Finset.mem_Icc.mp hj).1]; ring
  rw [h3_div m hm, Finset.sum_congr rfl hj_eq, ← Finset.mul_sum] at hrow
  have hpow : (-1 : ℂ) ^ m = -((-1 : ℂ) ^ (m - 1)) := by
    conv_lhs => rw [← hsub]
    rw [pow_succ]; ring
  rw [hpow]; linear_combination (1 / 3 : ℂ) * hrow

/-- Topological invariance of $\alpha_3(m, n)$ under finite boundary site reassignment. -/
theorem alphaThree_finite_reassignment {σ : Type*} [Fintype σ] (P : GappedProjector σ)
    (S S' : SectorPartition) {D : Set (ℤ × ℤ)} (hD : D.Finite) (hDB : D ⊆ S.B)
    (hA' : S'.A = S.A ∪ D) (hB' : S'.B = S.B \ D) (hC' : S'.C = S.C)
    {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    alphaThree P S' m n = alphaThree P S m n := by
  rw [alphaThree_eq P S' hm hn, alphaThree_eq P S hm hn,
    realSpaceChern_finite_reassignment P S S' hD hDB hA' hB' hC']

/-- Topological invariance of $\alpha_2(m, n)$ under finite boundary site reassignment. -/
theorem alphaTwo_finite_reassignment {σ : Type*} [Fintype σ] (P : GappedProjector σ)
    (S S' : SectorPartition) {D : Set (ℤ × ℤ)} (hD : D.Finite) (hDB : D ⊆ S.B)
    (hA' : S'.A = S.A ∪ D) (hB' : S'.B = S.B \ D) (hC' : S'.C = S.C)
    {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    alphaTwo P S' m n = alphaTwo P S m n := by
  rw [alphaTwo_eq P S' hm hn, alphaTwo_eq P S hm hn,
    realSpaceChern_finite_reassignment P S S' hD hDB hA' hB' hC']
end ClosedForms
end Papers.arxiv_2211_04510
