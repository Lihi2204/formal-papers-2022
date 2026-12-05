module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stephen Simons,
   "Touching multifunctions on a Hilbert space", arXiv:2203.00106 (2022-02-28),
   https://arxiv.org/abs/2203.00106. Original paper copyright (c) 2022 Stephen Simons,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Optimization.MonotoneOperator.SumTheorem
public import PaperLib.Optimization.VariationalAnalysis.ProximalAverage
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps

/-!
# Very Unmonotone and Touching Multifunctions on a Hilbert Space

Formalization of Section 2 (`\label{Nonlinear}`) of Stephen Simons,
*Touching multifunctions on a Hilbert space* (`arXiv:2203.00106`, `2022-02-28`,
`main.tex`), developing $\mu$-unmonotone operators, touching pairs of
multifunctions, touching of maximally monotone operators via Rockafellar's full-domain
sum theorem and Minty's theorem, bounded linear specializations, fixed points of $M \circ T$,
and subdifferential applications.

## Main declarations

- `Papers.arxiv_2203_00106.IsMuUnmonotone`, `Papers.arxiv_2203_00106.isMuUnmonotone_def`,
  `Papers.arxiv_2203_00106.isMuUnmonotone_iff`, `Papers.arxiv_2203_00106.isMuUnmonotone_iff_norm_sq`
- `Papers.arxiv_2203_00106.IsMuUnmonotone.isSetMonotone_neg_sub_smul`
- `Papers.arxiv_2203_00106.IsMaximalMonotone.exists_zero_mem_opAdd_smul`
- `Papers.arxiv_2203_00106.Touch`, `Papers.arxiv_2203_00106.touch_def`,
  `Papers.arxiv_2203_00106.touch_iff`,
  `Papers.arxiv_2203_00106.touch_iff_exists_pair`,
  `Papers.arxiv_2203_00106.touch_iff_existsUnique`,
  `Papers.arxiv_2203_00106.Touch.symm`, `Papers.arxiv_2203_00106.touch_comm`
- `Papers.arxiv_2203_00106.IsMuUnmonotone.touch_of_isMaximalMonotone`
- `Papers.arxiv_2203_00106.touch_ofFun_continuousLinearMap`
- `Papers.arxiv_2203_00106.existsUnique_fixedPt_comp_of_isMaximalMonotone`
- `Papers.arxiv_2203_00106.isMaximalMonotone_subdifferential_of_inGamma0`
- `Papers.arxiv_2203_00106.exists_pair_graph_subdifferential_inter_eq_singleton`
- Non-vacuity and sharpness witnesses:
  `Papers.arxiv_2203_00106.exists_skewNegative_isMuUnmonotone_and_touch`,
  `Papers.arxiv_2203_00106.not_isMuUnmonotone_ofFun_id`,
  `Papers.arxiv_2203_00106.exists_not_touch_of_nontrivial`,
  `Papers.arxiv_2203_00106.exists_witness_subdifferential_touch`

## Source correspondence

Anchored to `main.tex`, Section 2 (`\label{Nonlinear}`):
- Definition 1 (`\label{unmonotone}`): `Papers.arxiv_2203_00106.IsMuUnmonotone`
- Lemma 2 (`\label{C-}`): `Papers.arxiv_2203_00106.IsMuUnmonotone.isSetMonotone_neg_sub_smul`
- Fact 3 (`\label{SUMS}`): `MonotoneOperator.IsMaximalMonotone.opAdd_of_effectiveDomain_eq_univ`
  (imported from `PaperLib.Optimization.MonotoneOperator.SumTheorem`)
- Fact 4 (`\label{MintyThm}`): `IsMaximalMonotone.exists_zero_mem_opAdd_smul`
- Definition 5 (`\label{touching}`): `Papers.arxiv_2203_00106.Touch`
- Theorem 6 (`\label{MQthm}`): `Papers.arxiv_2203_00106.IsMuUnmonotone.touch_of_isMaximalMonotone`
- Fact 7 (`\label{single}`): `MonotoneOperator.isMaximalMonotone_ofFun_of_continuous`
  (imported from `PaperLib.Optimization.MonotoneOperator.MaximalMonotone`)
- Corollary 8 (`\label{Q}`): `Papers.arxiv_2203_00106.touch_ofFun_continuousLinearMap`
- Lemma 9 (`\label{fpt}`): `Papers.arxiv_2203_00106.existsUnique_fixedPt_comp_of_isMaximalMonotone`
- Fact 10 (`\label{SUBDIFF}`): `isMaximalMonotone_subdifferential_of_inGamma0`
- Corollary 11 (`\label{BW3.1}`):
  `Papers.arxiv_2203_00106.exists_pair_graph_subdifferential_inter_eq_singleton`
  (generalizes the paper statement by omitting the unused assumption $f \in \Gamma_0(X)$)
-/

@[expose] public section

open Set MonotoneOperator
open scoped InnerProductSpace

namespace Papers.arxiv_2203_00106

section UnmonotoneAndTouching

/-- A set-valued operator $Q : Y \to \mathcal{P}(Y)$ on a real inner product space is
*$\mu$-unmonotone* if
$\langle y_1 - y_2, q_1 - q_2 \rangle + \mu \|(y_1 - y_2, q_1 - q_2)\|^2 \le 0$ for all
$(y_1, q_1), (y_2, q_2) \in \mathrm{gra}(Q)$, where $Y \times Y$ carries the $L^2$-product
norm. -/
def IsMuUnmonotone {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    (μ : ℝ) (Q : Y → Set Y) : Prop :=
  ∀ ⦃y₁ q₁ y₂ q₂ : Y⦄, (y₁, q₁) ∈ graph Q → (y₂, q₂) ∈ graph Q →
    ⟪y₁ - y₂, q₁ - q₂⟫_ℝ + μ * ‖WithLp.toLp 2 (y₁ - y₂, q₁ - q₂)‖ ^ 2 ≤ 0

/-- Definitional unfolding of `Papers.arxiv_2203_00106.IsMuUnmonotone`. -/
theorem isMuUnmonotone_def {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    (μ : ℝ) (Q : Y → Set Y) :
    IsMuUnmonotone μ Q ↔
      ∀ ⦃y₁ q₁ y₂ q₂ : Y⦄, (y₁, q₁) ∈ graph Q → (y₂, q₂) ∈ graph Q →
        ⟪y₁ - y₂, q₁ - q₂⟫_ℝ + μ * ‖WithLp.toLp 2 (y₁ - y₂, q₁ - q₂)‖ ^ 2 ≤ 0 :=
  Iff.rfl

/-- Membership characterization of `Papers.arxiv_2203_00106.IsMuUnmonotone`. -/
@[simp, grind =]
theorem isMuUnmonotone_iff {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    {μ : ℝ} {Q : Y → Set Y} :
    IsMuUnmonotone μ Q ↔
      ∀ ⦃y₁ q₁ y₂ q₂ : Y⦄, q₁ ∈ Q y₁ → q₂ ∈ Q y₂ →
        ⟪y₁ - y₂, q₁ - q₂⟫_ℝ + μ * ‖WithLp.toLp 2 (y₁ - y₂, q₁ - q₂)‖ ^ 2 ≤ 0 := by
  simp [isMuUnmonotone_def]

/-- Expanded norm-square form of `Papers.arxiv_2203_00106.IsMuUnmonotone`. -/
theorem isMuUnmonotone_iff_norm_sq {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    {μ : ℝ} {Q : Y → Set Y} :
    IsMuUnmonotone μ Q ↔
      ∀ ⦃y₁ q₁ y₂ q₂ : Y⦄, q₁ ∈ Q y₁ → q₂ ∈ Q y₂ →
        ⟪y₁ - y₂, q₁ - q₂⟫_ℝ + μ * (‖y₁ - y₂‖ ^ 2 + ‖q₁ - q₂‖ ^ 2) ≤ 0 := by
  simp only [isMuUnmonotone_iff, WithLp.prod_norm_sq_eq_of_L2, WithLp.toLp_fst, WithLp.toLp_snd]

/-- If $\mu > 0$ and $Q : Y \to \mathcal{P}(Y)$ is $\mu$-unmonotone on a real inner product
space, then $-Q - \mu \mathrm{Id}_Y$ is monotone. -/
theorem IsMuUnmonotone.isSetMonotone_neg_sub_smul {Y : Type*} [NormedAddCommGroup Y]
    [InnerProductSpace ℝ Y] {μ : ℝ} (hμ : 0 < μ) {Q : Y → Set Y} (hQ : IsMuUnmonotone μ Q) :
    IsSetMonotone (opAdd (opSmul (-1 : ℝ) Q) (ofFun fun y ↦ -(μ • y))) := by
  rw [isSetMonotone_iff]
  rintro y₁ y₂ w₁ w₂ ⟨_, ⟨q₁, hq₁, rfl⟩, _, hw₁_fun, rfl⟩
    ⟨_, ⟨q₂, hq₂, rfl⟩, _, hw₂_fun, rfl⟩
  rw [mem_ofFun_iff] at hw₁_fun hw₂_fun
  subst hw₁_fun
  subst hw₂_fun
  simp only [neg_one_smul]
  have hQ_ineq := (isMuUnmonotone_iff.mp hQ) hq₁ hq₂
  have hprod_sq : ‖WithLp.toLp 2 (y₁ - y₂, q₁ - q₂)‖ ^ 2 = ‖y₁ - y₂‖ ^ 2 + ‖q₁ - q₂‖ ^ 2 :=
    WithLp.prod_norm_sq_eq_of_L2 _
  have hy_le : ‖y₁ - y₂‖ ^ 2 ≤ ‖WithLp.toLp 2 (y₁ - y₂, q₁ - q₂)‖ ^ 2 := by
    rw [hprod_sq]
    exact le_add_of_nonneg_right (sq_nonneg _)
  have hmu_le : μ * ‖y₁ - y₂‖ ^ 2 ≤ μ * ‖WithLp.toLp 2 (y₁ - y₂, q₁ - q₂)‖ ^ 2 :=
    mul_le_mul_of_nonneg_left hy_le hμ.le
  have hexp :
      ⟪y₁ - y₂, (-q₁ + -(μ • y₁)) - (-q₂ + -(μ • y₂))⟫_ℝ =
        -⟪y₁ - y₂, q₁ - q₂⟫_ℝ - μ * ‖y₁ - y₂‖ ^ 2 := by
    rw [show (-q₁ + -(μ • y₁)) - (-q₂ + -(μ • y₂)) = -(q₁ - q₂) - μ • (y₁ - y₂) by
      rw [smul_sub]; abel]
    rw [inner_sub_right, inner_neg_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
  rw [hexp]
  linarith

/-- Scaled Minty theorem: if $N : Y \to \mathcal{P}(Y)$ is maximally monotone on a real Hilbert
space $Y$ and $\mu > 0$, then there exists $y \in Y$ such that $0 \in \mu y + N(y)$. -/
theorem IsMaximalMonotone.exists_zero_mem_opAdd_smul {Y : Type*} [NormedAddCommGroup Y]
    [InnerProductSpace ℝ Y] [CompleteSpace Y] {N : Y → Set Y} (hN : IsMaximalMonotone N)
    {μ : ℝ} (hμ : 0 < μ) :
    ∃ y : Y, (0 : Y) ∈ opAdd (ofFun fun z ↦ μ • z) N y := by
  obtain ⟨y, hy⟩ := (hN.opSmul (inv_pos.mpr hμ)).surjective_id_add (0 : Y)
  rw [zero_sub, mem_opSmul_iff] at hy
  obtain ⟨u, hu, heq⟩ := hy
  refine ⟨y, μ • y, rfl, u, hu, ?_⟩
  have hu_eq : u = -(μ • y) := by
    calc u = μ • (μ⁻¹ • u) := (smul_inv_smul₀ hμ.ne' u).symm
      _ = μ • (-y) := by rw [heq]
      _ = -(μ • y) := smul_neg μ y
  rw [hu_eq, add_neg_cancel]

/-- Two multifunctions $M, Q : \alpha \to \mathcal{P}(\beta)$ *touch* if the intersection of
their graphs $\mathrm{gra}(M) \cap \mathrm{gra}(Q)$ is a singleton in $\alpha \times \beta$. -/
def Touch {α β : Type*} (M Q : α → Set β) : Prop :=
  ∃ p : α × β, graph M ∩ graph Q = {p}

/-- Definitional unfolding of `Papers.arxiv_2203_00106.Touch`. -/
theorem touch_def {α β : Type*} (M Q : α → Set β) :
    Touch M Q ↔ ∃ p : α × β, graph M ∩ graph Q = {p} :=
  Iff.rfl

/-- Characterization of `Papers.arxiv_2203_00106.Touch`. -/
@[simp, grind =]
theorem touch_iff {α β : Type*} {M Q : α → Set β} :
    Touch M Q ↔ ∃ p : α × β, graph M ∩ graph Q = {p} :=
  Iff.rfl

/-- Pairwise singleton characterization of `Papers.arxiv_2203_00106.Touch`. -/
theorem touch_iff_exists_pair {α β : Type*} {M Q : α → Set β} :
    Touch M Q ↔ ∃ d : α, ∃ e : β, graph M ∩ graph Q = {(d, e)} :=
  ⟨fun ⟨p, hp⟩ ↦ ⟨p.1, p.2, hp⟩, fun ⟨d, e, hde⟩ ↦ ⟨(d, e), hde⟩⟩

/-- Unique-intersection characterization of `Papers.arxiv_2203_00106.Touch`. -/
theorem touch_iff_existsUnique {α β : Type*} {M Q : α → Set β} :
    Touch M Q ↔ ∃! p : α × β, p.2 ∈ M p.1 ∧ p.2 ∈ Q p.1 := by
  simp only [touch_iff, Set.ext_iff, Set.mem_inter_iff, mem_graph_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨p, hp⟩
    exact ⟨p, (hp p).mpr rfl, fun q hq ↦ (hp q).mp hq⟩
  · rintro ⟨p, hp, huniq⟩
    exact ⟨p, fun q ↦ ⟨fun hq ↦ huniq q hq, fun hqp ↦ hqp ▸ hp⟩⟩

/-- Touching is symmetric in the two multifunctions. -/
theorem Touch.symm {α β : Type*} {M Q : α → Set β} (h : Touch M Q) : Touch Q M := by
  obtain ⟨p, hp⟩ := h
  exact ⟨p, by rwa [Set.inter_comm]⟩

/-- Symmetry equivalence for `Papers.arxiv_2203_00106.Touch`. -/
theorem touch_comm {α β : Type*} (M Q : α → Set β) : Touch M Q ↔ Touch Q M :=
  ⟨Touch.symm, Touch.symm⟩

/-- If $\mu > 0$, $Q : Y \to \mathcal{P}(Y)$ is $\mu$-unmonotone with full effective domain
$\mathrm{dom}(Q) = Y$, and $-Q - \mu \mathrm{Id}_Y$ is maximally monotone on a real Hilbert
space $Y$, then $Q$ touches every maximally monotone multifunction on $Y$. -/
theorem IsMuUnmonotone.touch_of_isMaximalMonotone {Y : Type*} [NormedAddCommGroup Y]
    [InnerProductSpace ℝ Y] [CompleteSpace Y] {μ : ℝ} (hμ : 0 < μ) {Q : Y → Set Y}
    (hQ : IsMuUnmonotone μ Q) (hdom : effectiveDomain Q = Set.univ)
    (hneg : IsMaximalMonotone (opAdd (opSmul (-1 : ℝ) Q) (ofFun fun y ↦ -(μ • y))))
    {M : Y → Set Y} (hM : IsMaximalMonotone M) : Touch M Q := by
  let N : Y → Set Y := opAdd (opSmul (-1 : ℝ) Q) (ofFun fun y ↦ -(μ • y))
  have hdomN : effectiveDomain N = Set.univ := by
    dsimp only [N]
    rw [effectiveDomain_opAdd, effectiveDomain_opSmul, effectiveDomain_ofFun, hdom,
      Set.inter_univ]
  have hsum : IsMaximalMonotone (opAdd N M) :=
    hneg.opAdd_of_effectiveDomain_eq_univ hM hdomN
  obtain ⟨y, hy⟩ := IsMaximalMonotone.exists_zero_mem_opAdd_smul hsum hμ
  rw [mem_opAdd_iff] at hy
  obtain ⟨_, hzy, w, hw, hsum0⟩ := hy
  rw [mem_ofFun_iff] at hzy
  subst hzy
  rw [mem_opAdd_iff] at hw
  obtain ⟨u, hu, v, hv, rfl⟩ := hw
  dsimp only [N] at hu
  rw [mem_opAdd_iff] at hu
  obtain ⟨_, ⟨q, hq, rfl⟩, _, hmu_fun, rfl⟩ := hu
  rw [mem_ofFun_iff] at hmu_fun
  subst hmu_fun
  simp only [neg_one_smul] at hsum0
  have hv_eq : v = q := by
    have h0 : q - v = 0 := by
      calc q - v = -(μ • y + (-q + -(μ • y) + v)) := by abel
        _ = -0 := by rw [hsum0]
        _ = 0 := neg_zero
    exact (sub_eq_zero.mp h0).symm
  have hqM : q ∈ M y := hv_eq ▸ hv
  rw [touch_iff_existsUnique]
  refine ⟨(y, q), ⟨hqM, hq⟩, ?_⟩
  rintro ⟨y', q'⟩ ⟨hq'M, hq'⟩
  have hM_ineq : 0 ≤ ⟪y' - y, q' - q⟫_ℝ := hM.isSetMonotone hq'M hqM
  have hQ_ineq := (isMuUnmonotone_iff.mp hQ) hq' hq
  have hprod_sq_le : μ * ‖WithLp.toLp 2 (y' - y, q' - q)‖ ^ 2 ≤ 0 := by linarith
  have hprod_sq_zero : ‖WithLp.toLp 2 (y' - y, q' - q)‖ ^ 2 = 0 := by
    have h1 : ‖WithLp.toLp 2 (y' - y, q' - q)‖ ^ 2 ≤ 0 :=
      nonpos_of_mul_nonpos_right hprod_sq_le hμ
    exact le_antisymm h1 (sq_nonneg _)
  have hnorm_zero : ‖WithLp.toLp 2 (y' - y, q' - q)‖ = 0 := sq_eq_zero_iff.mp hprod_sq_zero
  have hpair_zero : WithLp.toLp 2 (y' - y, q' - q) = 0 := norm_eq_zero.mp hnorm_zero
  have hy_eq : y' - y = 0 := congrArg (fun p ↦ p.ofLp.1) hpair_zero
  have hq_eq : q' - q = 0 := congrArg (fun p ↦ p.ofLp.2) hpair_zero
  exact Prod.ext (sub_eq_zero.mp hy_eq) (sub_eq_zero.mp hq_eq)

end UnmonotoneAndTouching

section LinearAndSubdifferentialApplications

/-- If $Q : Y \to_L Y$ is a bounded linear operator on a real Hilbert space $Y$ and $\lambda > 0$
satisfies $\langle y, Q y \rangle + \lambda \|y\|^2 \le 0$ for all $y \in Y$, then `ofFun Q`
touches every maximally monotone multifunction on $Y$. -/
theorem touch_ofFun_continuousLinearMap {Y : Type*} [NormedAddCommGroup Y]
    [InnerProductSpace ℝ Y] [CompleteSpace Y] {Q : Y →L[ℝ] Y} {lam : ℝ} (hlam : 0 < lam)
    (hle : ∀ y : Y, ⟪y, Q y⟫_ℝ + lam * ‖y‖ ^ 2 ≤ 0)
    {M : Y → Set Y} (hM : IsMaximalMonotone M) : Touch M (ofFun Q) := by
  let μ : ℝ := lam / (1 + ‖Q‖ ^ 2)
  have hden_pos : 0 < 1 + ‖Q‖ ^ 2 := by positivity
  have hμ_pos : 0 < μ := div_pos hlam hden_pos
  have hQ_unm : IsMuUnmonotone μ (ofFun Q) := by
    rw [isMuUnmonotone_iff_norm_sq]
    intro y₁ q₁ y₂ q₂ hq₁ hq₂
    rw [mem_ofFun_iff] at hq₁ hq₂
    subst hq₁
    subst hq₂
    rw [← map_sub]
    have hnorm : ‖Q (y₁ - y₂)‖ ^ 2 ≤ ‖Q‖ ^ 2 * ‖y₁ - y₂‖ ^ 2 := by
      have h1 := Q.le_opNorm (y₁ - y₂)
      have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
      rwa [mul_pow] at h2
    have hsum_norm :
        μ * (‖y₁ - y₂‖ ^ 2 + ‖Q (y₁ - y₂)‖ ^ 2) ≤ lam * ‖y₁ - y₂‖ ^ 2 := by
      have hle1 : ‖y₁ - y₂‖ ^ 2 + ‖Q (y₁ - y₂)‖ ^ 2 ≤ (1 + ‖Q‖ ^ 2) * ‖y₁ - y₂‖ ^ 2 := by
        linarith
      calc μ * (‖y₁ - y₂‖ ^ 2 + ‖Q (y₁ - y₂)‖ ^ 2)
          ≤ μ * ((1 + ‖Q‖ ^ 2) * ‖y₁ - y₂‖ ^ 2) := mul_le_mul_of_nonneg_left hle1 hμ_pos.le
        _ = lam * ‖y₁ - y₂‖ ^ 2 := by
            dsimp only [μ]
            field_simp [hden_pos.ne']
    linarith [hle (y₁ - y₂)]
  have hmono_neg :
      IsSetMonotone (opAdd (opSmul (-1 : ℝ) (ofFun Q)) (ofFun fun y ↦ -(μ • y))) :=
    hQ_unm.isSetMonotone_neg_sub_smul hμ_pos
  have hneg_eq :
      opAdd (opSmul (-1 : ℝ) (ofFun Q)) (ofFun fun y ↦ -(μ • y)) =
        ofFun (fun y : Y ↦ -(1 : ℝ) • Q y + -(μ • y)) := by
    rw [opSmul_ofFun, opAdd_ofFun]
  have hB_mono : IsMonotoneOperator (fun y : Y ↦ -(1 : ℝ) • Q y + -(μ • y)) := by
    rw [← isSetMonotone_ofFun_iff, ← hneg_eq]
    exact hmono_neg
  have hB_cont : Continuous (fun y : Y ↦ -(1 : ℝ) • Q y + -(μ • y)) :=
    ((Q.continuous.const_smul (-1 : ℝ)).add (continuous_const.smul continuous_id).neg)
  have hneg_max :
      IsMaximalMonotone (opAdd (opSmul (-1 : ℝ) (ofFun Q)) (ofFun fun y ↦ -(μ • y))) := by
    rw [hneg_eq]
    exact isMaximalMonotone_ofFun_of_continuous hB_mono hB_cont
  exact hQ_unm.touch_of_isMaximalMonotone hμ_pos (effectiveDomain_ofFun Q) hneg_max hM

/-- If $T : Y \to_L Y$ is a bijective bounded linear operator on a real Hilbert space $Y$ and
$\lambda > 0$ satisfies $\langle x, T x \rangle + \lambda \|T x\|^2 \le 0$ for all $x \in Y$,
then for every maximally monotone operator $M : Y \to \mathcal{P}(Y)$ the composition
$y \mapsto M(T y)$ has a unique fixed point. -/
theorem existsUnique_fixedPt_comp_of_isMaximalMonotone {Y : Type*} [NormedAddCommGroup Y]
    [InnerProductSpace ℝ Y] [CompleteSpace Y] {T : Y →L[ℝ] Y} (hT : Function.Bijective T)
    {lam : ℝ} (hlam : 0 < lam) (hle : ∀ x : Y, ⟪x, T x⟫_ℝ + lam * ‖T x‖ ^ 2 ≤ 0)
    {M : Y → Set Y} (hM : IsMaximalMonotone M) : ∃! y : Y, y ∈ M (T y) := by
  let e : Y ≃L[ℝ] Y :=
    ContinuousLinearEquiv.ofBijective T (LinearMap.ker_eq_bot.mpr hT.1)
      (LinearMap.range_eq_top.mpr hT.2)
  let Q : Y →L[ℝ] Y := e.symm.toContinuousLinearMap
  have hTQ : ∀ y : Y, T (Q y) = y := fun y ↦ e.apply_symm_apply y
  have hQT : ∀ x : Y, Q (T x) = x := fun x ↦ e.symm_apply_apply x
  have hQ_le : ∀ y : Y, ⟪y, Q y⟫_ℝ + lam * ‖y‖ ^ 2 ≤ 0 := fun y ↦ by
    have hsub := hle (Q y)
    rw [hTQ y, real_inner_comm] at hsub
    exact hsub
  obtain ⟨d, e_pt, htouch⟩ :=
    touch_iff_exists_pair.mp (touch_ofFun_continuousLinearMap hlam hQ_le hM)
  have hmem_pair : (d, e_pt) ∈ graph M ∩ graph (ofFun Q) := by
    rw [htouch]
    rfl
  rw [Set.mem_inter_iff, mem_graph_iff, mem_graph_iff, mem_ofFun_iff] at hmem_pair
  dsimp only at hmem_pair
  rcases hmem_pair with ⟨he_Md, he_Qd⟩
  have hd_eq : d = T e_pt := by
    calc d = T (Q d) := (hTQ d).symm
      _ = T e_pt := by rw [he_Qd]
  refine ⟨e_pt, by dsimp only; rw [← hd_eq]; exact he_Md, fun y hy ↦ ?_⟩
  have hpair_in : (T y, y) ∈ graph M ∩ graph (ofFun Q) :=
    ⟨hy, (mem_graph_iff.trans mem_ofFun_iff).mpr (hQT y).symm⟩
  rw [htouch, Set.mem_singleton_iff, Prod.mk.injEq] at hpair_in
  exact hpair_in.2

/-- For every $g \in \Gamma_0(Y)$ on a real Hilbert space $Y$, the subdifferential $\partial g$
is maximally monotone. -/
theorem isMaximalMonotone_subdifferential_of_inGamma0 {Y : Type*} [NormedAddCommGroup Y]
    [InnerProductSpace ℝ Y] [CompleteSpace Y] {g : Y → EReal}
    (hg : VariationalAnalysis.InGamma0 g) :
    IsMaximalMonotone (TauCeti.subdifferential (innerₗ Y) g) :=
  isMaximalMonotone_subdifferential hg.isProperPotential hg.convex_epigraph hg.lowerSemicontinuous

/-- If $Y$ is a closed subspace of a real Hilbert space $X$, $Q : X \to_L Y$ satisfies
$\langle y, Q y \rangle + \frac{1}{2}\|y\|^2 = 0$ for all $y \in Y$, and
$f : X \to \overline{\mathbb{R}}$ satisfies $f^*|_Y \in \Gamma_0(Y)$, then there exists
$(d, e) \in Y \times Y$ such that
$\mathrm{gra}(\partial(f^*|_Y)) \cap \mathrm{gra}(Q|_Y) = \{(d, e)\}$. This holds without
assuming $f \in \Gamma_0(X)$. -/
theorem exists_pair_graph_subdifferential_inter_eq_singleton {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] [CompleteSpace X] (Y : Submodule ℝ X) (hY : IsClosed (Y : Set X))
    {Q : X →L[ℝ] Y} (hle : ∀ y : Y, ⟪y, Q (y : X)⟫_ℝ + (1 / 2 : ℝ) * ‖y‖ ^ 2 = 0)
    {f : X → EReal}
    (hfY : VariationalAnalysis.InGamma0
      (fun y : Y ↦ TauCeti.fenchelConjugate (innerₗ X) f (y : X))) :
    ∃ d e : Y,
      graph (TauCeti.subdifferential (innerₗ Y)
        (fun y : Y ↦ TauCeti.fenchelConjugate (innerₗ X) f (y : X))) ∩
          graph (ofFun (Q.comp Y.subtypeL)) = {(d, e)} := by
  have : CompleteSpace Y := hY.completeSpace_coe
  have hM := isMaximalMonotone_subdifferential_of_inGamma0 hfY
  exact touch_iff_exists_pair.mp <|
    touch_ofFun_continuousLinearMap (Q := Q.comp Y.subtypeL) (by norm_num)
      (fun y ↦ (hle y).le) hM

end LinearAndSubdifferentialApplications

section Witnesses

/-- Non-symmetric intended-domain witness on $\mathbb{R}^2$: for the operator
$Q(a, b) = (-a - b, a - b)$, `ofFun Q` is $(1/3)$-unmonotone, touches every maximally monotone
operator, and touches the shifted quadratic subdifferential $\partial q(\cdot - (3, 1))$ at the
nonzero pair $((1, 1), (-2, 0))$. -/
theorem exists_skewNegative_isMuUnmonotone_and_touch :
    ∃ Q : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2),
      IsMuUnmonotone (1 / 3 : ℝ) (ofFun Q) ∧
        (∀ M : EuclideanSpace ℝ (Fin 2) → Set (EuclideanSpace ℝ (Fin 2)),
          IsMaximalMonotone M → Touch M (ofFun Q)) ∧
        graph (TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin 2)))
          (fun x ↦ VariationalAnalysis.halfNormSq (x - WithLp.toLp 2 ![3, 1]))) ∩
            graph (ofFun Q) = {(WithLp.toLp 2 ![1, 1], WithLp.toLp 2 ![-2, 0])} := by
  let Qlm : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    { toFun := fun p ↦ WithLp.toLp 2 ![-p 0 - p 1, p 0 - p 1]
      map_add' := fun p q ↦ by
        ext i
        fin_cases i <;> simp <;> ring
      map_smul' := fun c p ↦ by
        ext i
        fin_cases i <;> simp <;> ring }
  let Q : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    Qlm.toContinuousLinearMap
  have hQ_eval : ∀ p : EuclideanSpace ℝ (Fin 2),
      Q p 0 = -p 0 - p 1 ∧ Q p 1 = p 0 - p 1 := fun p ↦ by
    change Qlm p 0 = -p 0 - p 1 ∧ Qlm p 1 = p 0 - p 1
    simp [Qlm]
  have hinner_fin2 : ∀ u v : EuclideanSpace ℝ (Fin 2), ⟪u, v⟫_ℝ = u 0 * v 0 + u 1 * v 1 :=
    fun u v ↦ by
      rw [PiLp.inner_apply, Fin.sum_univ_two]
      simp only [RCLike.inner_apply, conj_trivial]
      ring
  have hnorm_fin2 : ∀ u : EuclideanSpace ℝ (Fin 2), ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 := fun u ↦ by
    rw [← real_inner_self_eq_norm_sq, hinner_fin2]
    ring
  have hQ_inner : ∀ u : EuclideanSpace ℝ (Fin 2), ⟪u, Q u⟫_ℝ = -(‖u‖ ^ 2) := fun u ↦ by
    obtain ⟨h0, h1⟩ := hQ_eval u
    rw [hinner_fin2, hnorm_fin2, h0, h1]
    ring
  have hQ_norm : ∀ u : EuclideanSpace ℝ (Fin 2), ‖Q u‖ ^ 2 = 2 * ‖u‖ ^ 2 := fun u ↦ by
    obtain ⟨h0, h1⟩ := hQ_eval u
    rw [hnorm_fin2, hnorm_fin2, h0, h1]
    ring
  have hQ_unm : IsMuUnmonotone (1 / 3 : ℝ) (ofFun Q) := by
    rw [isMuUnmonotone_iff_norm_sq]
    intro y₁ q₁ y₂ q₂ hq₁ hq₂
    rw [mem_ofFun_iff] at hq₁ hq₂
    subst hq₁
    subst hq₂
    rw [← map_sub, hQ_inner, hQ_norm]
    linarith
  have hQ_touch : ∀ M : EuclideanSpace ℝ (Fin 2) → Set (EuclideanSpace ℝ (Fin 2)),
      IsMaximalMonotone M → Touch M (ofFun Q) := fun M hM ↦
    touch_ofFun_continuousLinearMap (Q := Q) (lam := 1) zero_lt_one
      (fun y ↦ by rw [hQ_inner y, one_mul, neg_add_cancel]) hM
  let c : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![3, 1]
  let f : EuclideanSpace ℝ (Fin 2) → EReal := fun x ↦ VariationalAnalysis.halfNormSq (x - c)
  have hf : VariationalAnalysis.InGamma0 f := VariationalAnalysis.inGamma0_halfNormSq.comp_sub c
  have hsub_eq : ∀ x g : EuclideanSpace ℝ (Fin 2),
      g ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin 2))) f x ↔ g = x - c := by
    intro x g
    rw [TauCeti.mem_subdifferential_iff]
    constructor
    · rintro ⟨-, -, hall⟩
      have hmin : ∀ z : EuclideanSpace ℝ (Fin 2),
          (2 : ℝ)⁻¹ * ‖x - c‖ ^ 2 + ⟪z - x, g⟫_ℝ ≤ (2 : ℝ)⁻¹ * ‖z - c‖ ^ 2 := fun z ↦ by
        have hz := hall z
        simpa only [f, VariationalAnalysis.halfNormSq_apply, innerₗ_apply_apply,
          ← EReal.coe_add, EReal.coe_le_coe_iff] using hz
      have htest := hmin (x + (g - (x - c)))
      have hrew : (x + (g - (x - c))) - c = (x - c) + (g - (x - c)) := by abel
      rw [hrew, add_sub_cancel_left, norm_add_sq_real] at htest
      have hid : ⟪g - (x - c), g⟫_ℝ - ⟪x - c, g - (x - c)⟫_ℝ = ‖g - (x - c)‖ ^ 2 := by
        calc ⟪g - (x - c), g⟫_ℝ - ⟪x - c, g - (x - c)⟫_ℝ
            = ⟪g - (x - c), g⟫_ℝ - ⟪g - (x - c), x - c⟫_ℝ := by
              rw [real_inner_comm (x - c) (g - (x - c))]
          _ = ⟪g - (x - c), g - (x - c)⟫_ℝ := (inner_sub_right _ _ _).symm
          _ = ‖g - (x - c)‖ ^ 2 := real_inner_self_eq_norm_sq _
      have hsq : ‖g - (x - c)‖ ^ 2 ≤ 0 := by linarith
      exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _))))
    · rintro rfl
      refine ⟨VariationalAnalysis.halfNormSq_ne_bot _, VariationalAnalysis.halfNormSq_ne_top _,
        fun z ↦ ?_⟩
      simp only [f, VariationalAnalysis.halfNormSq_apply, innerₗ_apply_apply, ← EReal.coe_add,
        EReal.coe_le_coe_iff]
      have hrew : z - c = (x - c) + (z - x) := by abel
      rw [hrew, norm_add_sq_real, real_inner_comm (x - c) (z - x)]
      have hnn : 0 ≤ (2 : ℝ)⁻¹ * ‖z - x‖ ^ 2 := by positivity
      linarith
  have hM_max : IsMaximalMonotone (TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin 2))) f) :=
    isMaximalMonotone_subdifferential_of_inGamma0 hf
  have htouch_ex := hQ_touch _ hM_max
  obtain ⟨d, e, hde⟩ := touch_iff_exists_pair.mp htouch_ex
  have hp : (WithLp.toLp 2 ![1, 1], WithLp.toLp 2 ![-2, 0]) ∈
      graph (TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin 2))) f) ∩ graph (ofFun Q) := by
    rw [Set.mem_inter_iff, mem_graph_iff, mem_graph_iff, mem_ofFun_iff, hsub_eq]
    dsimp only
    constructor
    · ext i
      fin_cases i
      · simp [c]; norm_num
      · simp [c]
    · ext i
      fin_cases i
      · change (-2 : ℝ) = Q (WithLp.toLp 2 ![1, 1]) 0
        rw [(hQ_eval _).1]; simp; norm_num
      · change (0 : ℝ) = Q (WithLp.toLp 2 ![1, 1]) 1
        rw [(hQ_eval _).2]; simp
  have hde_eq : (WithLp.toLp 2 ![1, 1], WithLp.toLp 2 ![-2, 0]) = (d, e) := by
    rwa [hde, Set.mem_singleton_iff] at hp
  refine ⟨Q, hQ_unm, hQ_touch, ?_⟩
  simpa [f, c, hde_eq] using hde

/-- Sharpness witness for `IsMuUnmonotone`: on any nontrivial real inner product space $Y$ and any
$\mu > 0$, `ofFun id` is not $\mu$-unmonotone. -/
theorem not_isMuUnmonotone_ofFun_id (Y : Type*) [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    [Nontrivial Y] {μ : ℝ} (hμ : 0 < μ) : ¬ IsMuUnmonotone μ (ofFun (id : Y → Y)) := by
  intro hQ
  obtain ⟨v, hv⟩ := exists_ne (0 : Y)
  have hineq := (isMuUnmonotone_iff_norm_sq.mp hQ) (y₁ := v) (q₁ := v) (y₂ := 0) (q₂ := 0) rfl rfl
  simp only [sub_zero, real_inner_self_eq_norm_sq] at hineq
  have hv_pos : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv)
  have hpos : 0 < ‖v‖ ^ 2 + μ * (‖v‖ ^ 2 + ‖v‖ ^ 2) := by positivity
  linarith

/-- Sharpness witnesses for `Touch`: on any nontrivial real inner product space $Y$, there exist
maximally monotone operators whose graphs fail to touch (for example `ofFun id` with itself, and
the constant operators `ofFun 0` and `ofFun (fun _ ↦ v)` for $v \ne 0$). -/
theorem exists_not_touch_of_nontrivial (Y : Type*) [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    [Nontrivial Y] :
    ¬ Touch (ofFun (id : Y → Y)) (ofFun id) ∧
      ∃ M Q : Y → Set Y, IsMaximalMonotone M ∧ IsMaximalMonotone Q ∧ ¬ Touch M Q := by
  obtain ⟨v, hv⟩ := exists_ne (0 : Y)
  refine ⟨fun ⟨p, hp⟩ ↦ ?_, ofFun (0 : Y → Y), ofFun (fun _ ↦ v), isMaximalMonotone_zero,
    isMaximalMonotone_ofFun_of_continuous (fun _ _ ↦ by simp) continuous_const, fun ⟨p, hp⟩ ↦ ?_⟩
  · have h0 : ((0 : Y), (0 : Y)) ∈ graph (ofFun (id : Y → Y)) ∩ graph (ofFun id) := ⟨rfl, rfl⟩
    have hv' : (v, v) ∈ graph (ofFun (id : Y → Y)) ∩ graph (ofFun id) := ⟨rfl, rfl⟩
    rw [hp, Set.mem_singleton_iff] at h0 hv'
    exact hv (congrArg Prod.fst (hv'.trans h0.symm))
  · have hp_mem : p ∈ graph (ofFun (0 : Y → Y)) ∩ graph (ofFun fun _ : Y ↦ v) := by
      rw [hp]
      rfl
    rw [Set.mem_inter_iff, mem_graph_iff, mem_graph_iff, mem_ofFun_iff, mem_ofFun_iff] at hp_mem
    exact hv ((hp_mem.2.symm.trans hp_mem.1).trans (Pi.zero_apply p.1))

private lemma witness_subdiff_quad_conj_aux :
    let Y : Submodule ℝ (EuclideanSpace ℝ (Fin 2)) :=
      { carrier := {p | p 1 = 0}
        zero_mem' := by simp
        add_mem' := fun {a b} ha hb ↦ by
          simp only [Set.mem_ofPred_eq, PiLp.add_apply] at ha hb ⊢
          linarith
        smul_mem' := fun c {a} ha ↦ by
          simp only [Set.mem_ofPred_eq, PiLp.smul_apply, smul_eq_mul] at ha ⊢
          simp [ha] }
    let c : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
    let f : EuclideanSpace ℝ (Fin 2) → EReal := fun x ↦ VariationalAnalysis.halfNormSq (x - c)
    (∀ y : EuclideanSpace ℝ (Fin 2),
      TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin 2))) f y =
        ((⟪c, y⟫_ℝ + (2 : ℝ)⁻¹ * ‖y‖ ^ 2 : ℝ) : EReal)) ∧
    VariationalAnalysis.InGamma0
      (fun y : Y ↦ TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin 2))) f (y : _)) := by
  intro Y c f
  have : CompleteSpace Y :=
    (isClosed_eq (EuclideanSpace.proj 1).continuous continuous_const).completeSpace_coe
  have hinner_fin2 : ∀ u v : EuclideanSpace ℝ (Fin 2), ⟪u, v⟫_ℝ = u 0 * v 0 + u 1 * v 1 :=
    fun u v ↦ by
      rw [PiLp.inner_apply, Fin.sum_univ_two]
      simp only [RCLike.inner_apply, conj_trivial]
      ring
  have hf_star : ∀ y : EuclideanSpace ℝ (Fin 2),
      TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin 2))) f y =
        ((⟪c, y⟫_ℝ + (2 : ℝ)⁻¹ * ‖y‖ ^ 2 : ℝ) : EReal) := by
    intro y
    refine le_antisymm (TauCeti.fenchelConjugate_le (innerₗ _) fun x ↦ ?_) ?_
    · rw [innerₗ_apply_apply, show f x = VariationalAnalysis.halfNormSq (x - c) from rfl,
        VariationalAnalysis.halfNormSq_apply, ← EReal.coe_sub, EReal.coe_le_coe_iff]
      have hsq : 0 ≤ (2 : ℝ)⁻¹ * ‖(x - c) - y‖ ^ 2 := by positivity
      rw [norm_sub_sq_real, inner_sub_left] at hsq
      linarith
    · have hsub := TauCeti.sub_le_fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin 2))) f (y + c) y
      refine le_trans ?_ hsub
      rw [innerₗ_apply_apply, show f (y + c) = VariationalAnalysis.halfNormSq y by simp [f],
        VariationalAnalysis.halfNormSq_apply, ← EReal.coe_sub, EReal.coe_le_coe_iff,
        inner_add_left, real_inner_self_eq_norm_sq]
      linarith
  have hfY : VariationalAnalysis.InGamma0
      (fun y : Y ↦ TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin 2))) f (y : _)) := by
    let cY : Y := ⟨WithLp.toLp 2 ![1, 0], show (WithLp.toLp 2 ![1, 0] :
      EuclideanSpace ℝ (Fin 2)) 1 = 0 by simp⟩
    have hcY_eq : ∀ y : Y,
        TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin 2))) f (y : _) =
          VariationalAnalysis.halfNormSq y + ((⟪y, cY⟫_ℝ + (0 : ℝ) : ℝ) : EReal) := by
      intro y
      rw [hf_star, VariationalAnalysis.halfNormSq_apply, ← EReal.coe_add, EReal.coe_eq_coe_iff]
      have hy1 : (y : EuclideanSpace ℝ (Fin 2)) 1 = 0 := y.2
      rw [Submodule.coe_inner, hinner_fin2, hinner_fin2]
      have hny : ‖y‖ ^ 2 = ‖(y : EuclideanSpace ℝ (Fin 2))‖ ^ 2 := rfl
      rw [hny, ← real_inner_self_eq_norm_sq, hinner_fin2, hy1]
      have hc0 : c 0 = 1 := by simp [c]
      have hcY0 : (cY : EuclideanSpace ℝ (Fin 2)) 0 = 1 := by simp [cY]
      have hcY1 : (cY : EuclideanSpace ℝ (Fin 2)) 1 = 0 := cY.2
      rw [hc0, hcY0, hcY1]
      ring
    have hfun : (fun y : Y ↦
        TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin 2))) f (y : _)) =
        fun y : Y ↦ VariationalAnalysis.halfNormSq y + ((⟪y, cY⟫_ℝ + (0 : ℝ) : ℝ) : EReal) :=
      funext hcY_eq
    rw [hfun]
    exact VariationalAnalysis.inGamma0_halfNormSq.add_affine cY 0
  exact ⟨hf_star, hfY⟩

/-- Non-degenerate intended-domain witness on $X = \mathbb{R}^2$ with proper closed subspace
$Y = \{x \mid x_1 = 0\}$, linear map $Q(x_0, x_1) = (-x_0 / 2, 0)$, and shifted quadratic
$f(x) = \frac{1}{2}\|x - (1, 1)\|^2$, yielding the nonzero touching pair $((-2/3, 0), (1/3, 0))$. -/
theorem exists_witness_subdifferential_touch :
    ∃ (Y : Submodule ℝ (EuclideanSpace ℝ (Fin 2)))
      (Q : EuclideanSpace ℝ (Fin 2) →L[ℝ] Y) (f : EuclideanSpace ℝ (Fin 2) → EReal),
      IsClosed (Y : Set (EuclideanSpace ℝ (Fin 2))) ∧
      (∀ y : Y, ⟪y, Q (y : EuclideanSpace ℝ (Fin 2))⟫_ℝ + (1 / 2 : ℝ) * ‖y‖ ^ 2 = 0) ∧
        VariationalAnalysis.InGamma0 f ∧
        VariationalAnalysis.InGamma0
          (fun y : Y ↦ TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin 2))) f (y : _)) ∧
        ∃ d e : Y, d ≠ 0 ∧ e ≠ 0 ∧
          graph (TauCeti.subdifferential (innerₗ Y)
            (fun y : Y ↦ TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin 2))) f (y : _))) ∩
              graph (ofFun (Q.comp Y.subtypeL)) = {(d, e)} := by
  let Y : Submodule ℝ (EuclideanSpace ℝ (Fin 2)) :=
    { carrier := {p | p 1 = 0}
      zero_mem' := by simp
      add_mem' := fun {a b} ha hb ↦ by
        simp only [Set.mem_ofPred_eq, PiLp.add_apply] at ha hb ⊢
        linarith
      smul_mem' := fun c {a} ha ↦ by
        simp only [Set.mem_ofPred_eq, PiLp.smul_apply, smul_eq_mul] at ha ⊢
        simp [ha] }
  have hY : IsClosed (Y : Set (EuclideanSpace ℝ (Fin 2))) :=
    isClosed_eq (EuclideanSpace.proj 1).continuous continuous_const
  have : CompleteSpace Y := hY.completeSpace_coe
  let Qlm : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] Y :=
    { toFun := fun x ↦ ⟨WithLp.toLp 2 ![-(x 0) / 2, 0], show (WithLp.toLp 2 ![-(x 0) / 2, 0] :
          EuclideanSpace ℝ (Fin 2)) 1 = 0 by simp⟩
      map_add' := fun a b ↦ by
        ext i
        fin_cases i
        · simp; ring
        · simp
      map_smul' := fun r a ↦ by
        ext i
        fin_cases i
        · simp; ring
        · simp }
  let Q : EuclideanSpace ℝ (Fin 2) →L[ℝ] Y := Qlm.toContinuousLinearMap
  have hQ_eval : ∀ x : EuclideanSpace ℝ (Fin 2),
      ((Q x : EuclideanSpace ℝ (Fin 2)) 0 = -(x 0) / 2) ∧
        ((Q x : EuclideanSpace ℝ (Fin 2)) 1 = 0) := fun x ↦ by
    change ((Qlm x : EuclideanSpace ℝ (Fin 2)) 0 = -(x 0) / 2) ∧
      ((Qlm x : EuclideanSpace ℝ (Fin 2)) 1 = 0)
    simp [Qlm]
  have hinner_fin2 : ∀ u v : EuclideanSpace ℝ (Fin 2), ⟪u, v⟫_ℝ = u 0 * v 0 + u 1 * v 1 :=
    fun u v ↦ by
      rw [PiLp.inner_apply, Fin.sum_univ_two]
      simp only [RCLike.inner_apply, conj_trivial]
      ring
  have hQ_eq : ∀ y : Y, ⟪y, Q (y : EuclideanSpace ℝ (Fin 2))⟫_ℝ + (1 / 2 : ℝ) * ‖y‖ ^ 2 = 0 := by
    intro y
    have hy1 : (y : EuclideanSpace ℝ (Fin 2)) 1 = 0 := y.2
    rw [Submodule.coe_inner, hinner_fin2, ← real_inner_self_eq_norm_sq, Submodule.coe_inner,
      hinner_fin2, (hQ_eval _).1, (hQ_eval _).2, hy1]
    ring
  let c : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
  let f : EuclideanSpace ℝ (Fin 2) → EReal := fun x ↦ VariationalAnalysis.halfNormSq (x - c)
  have hf : VariationalAnalysis.InGamma0 f := VariationalAnalysis.inGamma0_halfNormSq.comp_sub c
  obtain ⟨hf_star, hfY⟩ := witness_subdiff_quad_conj_aux
  obtain ⟨d, e, hde⟩ := exists_pair_graph_subdifferential_inter_eq_singleton Y hY hQ_eq hfY
  let d₀ : Y := ⟨WithLp.toLp 2 ![-(2 / 3 : ℝ), 0], show (WithLp.toLp 2 ![-(2 / 3 : ℝ), 0] :
    EuclideanSpace ℝ (Fin 2)) 1 = 0 by simp⟩
  let e₀ : Y := ⟨WithLp.toLp 2 ![(1 / 3 : ℝ), 0], show (WithLp.toLp 2 ![(1 / 3 : ℝ), 0] :
    EuclideanSpace ℝ (Fin 2)) 1 = 0 by simp⟩
  have hd₀_ne : d₀ ≠ 0 := fun h ↦ by
    have h0 := congrArg (fun z : Y ↦ (z : EuclideanSpace ℝ (Fin 2)) 0) h
    simp [d₀] at h0
  have he₀_ne : e₀ ≠ 0 := fun h ↦ by
    have h0 := congrArg (fun z : Y ↦ (z : EuclideanSpace ℝ (Fin 2)) 0) h
    simp [e₀] at h0
  have hmem_pair : (d₀, e₀) ∈
      graph (TauCeti.subdifferential (innerₗ Y)
        (fun y : Y ↦ TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin 2))) f (y : _))) ∩
          graph (ofFun (Q.comp Y.subtypeL)) := by
    rw [Set.mem_inter_iff, mem_graph_iff, mem_graph_iff, mem_ofFun_iff]
    dsimp only
    constructor
    · rw [TauCeti.mem_subdifferential_iff]
      refine ⟨?_, ?_, fun y' ↦ ?_⟩
      · rw [hf_star]; exact EReal.coe_ne_bot _
      · rw [hf_star]; exact EReal.coe_ne_top _
      · rw [hf_star, hf_star, innerₗ_apply_apply, Submodule.coe_inner,
          ← EReal.coe_add, EReal.coe_le_coe_iff]
        have hy'1 : (y' : EuclideanSpace ℝ (Fin 2)) 1 = 0 := y'.2
        have hd1 : (d₀ : EuclideanSpace ℝ (Fin 2)) 1 = 0 := d₀.2
        have hnd : ‖(d₀ : EuclideanSpace ℝ (Fin 2))‖ ^ 2 =
            (d₀ : EuclideanSpace ℝ (Fin 2)) 0 ^ 2 := by
          rw [← real_inner_self_eq_norm_sq, hinner_fin2, hd1]; ring
        have hny' : ‖(y' : EuclideanSpace ℝ (Fin 2))‖ ^ 2 =
            (y' : EuclideanSpace ℝ (Fin 2)) 0 ^ 2 := by
          rw [← real_inner_self_eq_norm_sq, hinner_fin2, hy'1]; ring
        rw [hinner_fin2, hinner_fin2, hinner_fin2, Submodule.coe_sub, PiLp.sub_apply,
          PiLp.sub_apply, hnd, hny', hy'1, hd1]
        have hd0 : (d₀ : EuclideanSpace ℝ (Fin 2)) 0 = -(2 / 3 : ℝ) := by simp [d₀]
        have he0 : (e₀ : EuclideanSpace ℝ (Fin 2)) 0 = (1 / 3 : ℝ) := by simp [e₀]
        have he1 : (e₀ : EuclideanSpace ℝ (Fin 2)) 1 = 0 := e₀.2
        have hc0 : c 0 = 1 := by simp [c]
        have hc1 : c 1 = 1 := by simp [c]
        rw [hd0, he0, he1, hc0, hc1]
        nlinarith [sq_nonneg ((y' : EuclideanSpace ℝ (Fin 2)) 0 + 2 / 3)]
    · ext i
      fin_cases i
      · change (e₀ : EuclideanSpace ℝ (Fin 2)) 0 =
          (Q (d₀ : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2)) 0
        rw [(hQ_eval _).1]
        simp [d₀, e₀]
        norm_num
      · change (e₀ : EuclideanSpace ℝ (Fin 2)) 1 =
          (Q (d₀ : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2)) 1
        rw [(hQ_eval _).2]
        simp [e₀]
  have hpair_eq : (d₀, e₀) = (d, e) := by rwa [hde, Set.mem_singleton_iff] at hmem_pair
  have hd_eq : d = d₀ := (congrArg Prod.fst hpair_eq).symm
  have he_eq : e = e₀ := (congrArg Prod.snd hpair_eq).symm
  exact ⟨Y, Q, f, hY, hQ_eq, hf, hfY, d, e, hd_eq ▸ hd₀_ne, he_eq ▸ he₀_ne, hde⟩

end Witnesses

end Papers.arxiv_2203_00106
