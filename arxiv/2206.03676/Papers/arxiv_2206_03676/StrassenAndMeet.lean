module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ya-Jing Ma, Feng Wang, Xian-Yuan Wu,
   Kai-Yuan Cai, "Minimal Joint Entropy and Order-Preserving Couplings", arXiv:2206.03676 (v1),
   https://arxiv.org/abs/2206.03676. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Coupling.MonotoneCoupling
public import Papers.arxiv_2206_03676.Defs

import TauCeti.Analysis.Convex.Majorization
import TauCeti.Data.Matrix.Scaling.Basic

/-!
# Order-Preserving Coupling Existence, Attainment, and Meet Distribution

Formalization of nonemptiness of the order-preserving coupling set $\mathcal{O}(\mathbf{p},
\mathbf{q})$ via Strassen's theorem, existence and attainment of minimum-entropy couplings for
optimization problems `(1.6)` and `(1.6')`, and the greatest lower bound distribution
$\mathbf{p} \wedge \mathbf{q}$ from Ya-Jing Ma, Feng Wang, Xian-Yuan Wu, and Kai-Yuan Cai,
*Minimal Joint Entropy and Order-Preserving Couplings* (`arXiv:2206.03676v1`).

## Main declarations

- `cumDist_le_of_isIsoentropy`, `cumDist_permDist_revPerm_le`,
  `cumDist_permDist_revPerm_le_cumDist`, `isStochasticallyDominated_permDist_revPerm`,
  `orderPreservingCouplingSet_nonempty`:
  cumulative distribution bounds, stochastic dominance against the reversed marginal, and
  nonemptiness of $\mathcal{O}(\mathbf{p}, \mathbf{q})$ via Strassen's theorem.
- `isCompact_toRealMatrix_image_couplingSet`,
  `isCompact_toRealMatrix_image_isoentropyCouplingSet`, `exists_isMinOn_couplingSet`,
  `isMinOn_couplingSet_iff_eq_sInf`, `exists_isMinOn_isoentropyCouplingSet`,
  `isMinOn_isoentropyCouplingSet_iff_eq_sInf`:
  compactness and attainment of minimum joint Shannon entropy over $\mathcal{C}(\mathbf{p},
  \mathbf{q})$ and $\mathcal{C}_e(\mathbf{p}, \mathbf{q})$.
- `meetMass`, `meetMass_nonneg`, `sum_filter_le_meetMass`, `sum_meetMass_eq_one`,
  `sum_ofReal_meetMass`, `meetIsoentropy`, `meetDist`, `meetDist_apply`,
  `toReal_meetDist_apply`, `cumDist_meetDist`, `meetDist_comm`, `cumDist_meetDist_le_left`,
  `cumDist_meetDist_le_right`, `isIsoentropy_meetDist`,
  `entropy_meetDist_le_of_mem_isoentropyCouplingSet`, `entropy_meetDist_le_sInf`:
  the greatest lower bound distribution $\mathbf{p} \wedge \mathbf{q}$, its cumulative
  distribution identity, isoentropy preservation, and the entropy lower bound over
  $\mathcal{C}_e(\mathbf{p}, \mathbf{q})$.

## Source correspondence

In `main.tex` (`arXiv:2206.03676v1`):
- Optimization problems `(1.6)` and `(1.6')`, compactness and attainment:
  `exists_isMinOn_couplingSet`, `isMinOn_couplingSet_iff_eq_sInf`,
  `exists_isMinOn_isoentropyCouplingSet`, `isMinOn_isoentropyCouplingSet_iff_eq_sInf`.
- Remark 1.2 and lower bound in Eq. `(1.7)`:
  `meetDist`, `cumDist_meetDist`, `isIsoentropy_meetDist`,
  `entropy_meetDist_le_of_mem_isoentropyCouplingSet`, `entropy_meetDist_le_sInf`.
- Proposition 1.3:
  `cumDist_le_of_isIsoentropy`, `cumDist_permDist_revPerm_le`,
  `cumDist_permDist_revPerm_le_cumDist`, `isStochasticallyDominated_permDist_revPerm`,
  `orderPreservingCouplingSet_nonempty`.

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory InformationTheory

namespace Papers.arxiv_2206_03676

section PropositionOne

private lemma filter_le_eq_map_castLE {n : ℕ} (i : Fin n) :
    (Finset.univ.filter fun k : Fin n ↦ k ≤ i) =
      Finset.univ.map (Fin.castLEEmb (Nat.succ_le_of_lt i.isLt)) := by
  ext k
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
    Fin.castLEEmb_apply, Fin.ext_iff, Fin.le_def]
  exact ⟨fun hk ↦ ⟨⟨k.val, Nat.lt_succ_of_le hk⟩, rfl⟩,
    fun ⟨j, hj⟩ ↦ hj ▸ Nat.le_of_lt_succ j.isLt⟩

private lemma card_filter_le_fin {n : ℕ} (i : Fin n) :
    (Finset.univ.filter fun k : Fin n ↦ k ≤ i).card = i.val + 1 := by
  rw [filter_le_eq_map_castLE, Finset.card_map, Finset.card_fin]

private lemma card_filter_not_le_fin {n : ℕ} (i : Fin n) :
    (Finset.univ.filter fun k : Fin n ↦ ¬ k ≤ i).card = n - (i.val + 1) := by
  have h := Finset.card_filter_add_card_filter_not
    (s := Finset.univ) (fun k : Fin n ↦ k ≤ i)
  rw [card_filter_le_fin, Finset.card_univ, Fintype.card_fin] at h
  omega

/-- For an isoentropy distribution $\mathbf{p}$ on $\mathrm{Fin}\,n$ ($n \ne 0$), its cumulative
distribution dominates the uniform cumulative distribution: $(i + 1) / n \le F_{\mathbf{p}}(i)$. -/
theorem cumDist_le_of_isIsoentropy {n : ℕ} [NeZero n] {p : PMF (Fin n)}
    (hp : IsIsoentropy p) (i : Fin n) :
    (i.val + 1 : ℝ) / n ≤ cumDist p i := by
  let s₁ := Finset.univ.filter fun k : Fin n ↦ k ≤ i
  let s₂ := Finset.univ.filter fun k : Fin n ↦ ¬ k ≤ i
  have hsplit : cumDist p i + ∑ k ∈ s₂, (p k).toReal = 1 := by
    rw [cumDist_def]
    exact (Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : Fin n ↦ k ≤ i)
      fun k ↦ (p k).toReal).trans p.sum_toReal_eq_one
  have hanti : Antitone fun k : Fin n ↦ (p k).toReal := (isIsoentropy_iff_toReal p).1 hp
  have hs₁ : (i.val + 1 : ℝ) * (p i).toReal ≤ cumDist p i := by
    rw [cumDist_def]
    have hle : (s₁.card : ℝ) * (p i).toReal ≤ ∑ k ∈ s₁, (p k).toReal := by
      simpa only [nsmul_eq_mul] using Finset.card_nsmul_le_sum s₁
        (fun k ↦ (p k).toReal) (p i).toReal fun k hk ↦ hanti (Finset.mem_filter.1 hk).2
    rwa [card_filter_le_fin, Nat.cast_add, Nat.cast_one] at hle
  have hs₂ : ∑ k ∈ s₂, (p k).toReal ≤ (n - (i.val + 1) : ℝ) * (p i).toReal := by
    have hle : ∑ k ∈ s₂, (p k).toReal ≤ (s₂.card : ℝ) * (p i).toReal := by
      simpa only [nsmul_eq_mul] using Finset.sum_le_card_nsmul s₂
        (fun k ↦ (p k).toReal) (p i).toReal fun k hk ↦
          hanti (le_of_not_ge (Finset.mem_filter.1 hk).2)
    rwa [card_filter_not_le_fin, Nat.cast_sub (Nat.succ_le_of_lt i.isLt),
      Nat.cast_succ] at hle
  set a : ℝ := (i.val : ℝ) + 1
  set b : ℝ := (n : ℝ) - a
  have ha : 0 ≤ a := by positivity
  have hle_n : a ≤ n := by
    have hlt : (i.val : ℝ) + 1 ≤ n := by exact_mod_cast Nat.succ_le_of_lt i.isLt
    exact hlt
  have hb : 0 ≤ b := sub_nonneg.2 hle_n
  have hmul₁ : b * (a * (p i).toReal) ≤ b * cumDist p i :=
    mul_le_mul_of_nonneg_left hs₁ hb
  have hmul₂ : a * (1 - cumDist p i) ≤ a * (b * (p i).toReal) :=
    mul_le_mul_of_nonneg_left (by linarith) ha
  have hprod : (n : ℝ) * cumDist p i ≥ a := by nlinarith
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 (NeZero.pos n)
  exact (div_le_iff₀ hn_pos).2 (by linarith)

/-- For an isoentropy distribution $\mathbf{q}$ on $\mathrm{Fin}\,n$ ($n \ne 0$), the cumulative
distribution of its reversal $\tilde{\mathbf{q}}$ is bounded above by the uniform cumulative
distribution: $F_{\tilde{\mathbf{q}}}(i) \le (i + 1) / n$. -/
theorem cumDist_permDist_revPerm_le {n : ℕ} [NeZero n] {q : PMF (Fin n)}
    (hq : IsIsoentropy q) (i : Fin n) :
    cumDist (permDist Fin.revPerm q) i ≤ (i.val + 1 : ℝ) / n := by
  let r := permDist Fin.revPerm q
  let s₁ := Finset.univ.filter fun k : Fin n ↦ k ≤ i
  let s₂ := Finset.univ.filter fun k : Fin n ↦ ¬ k ≤ i
  have hsplit : cumDist r i + ∑ k ∈ s₂, (r k).toReal = 1 := by
    rw [cumDist_def]
    exact (Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : Fin n ↦ k ≤ i)
      fun k ↦ (r k).toReal).trans r.sum_toReal_eq_one
  have hmono : Monotone fun k : Fin n ↦ (r k).toReal := fun j k hjk ↦ by
    simp only [r, permDist_apply, Fin.revPerm_apply]
    exact (isIsoentropy_iff_toReal q).1 hq (Fin.rev_le_rev.2 hjk)
  have hs₁ : cumDist r i ≤ (i.val + 1 : ℝ) * (r i).toReal := by
    rw [cumDist_def]
    have hle : ∑ k ∈ s₁, (r k).toReal ≤ (s₁.card : ℝ) * (r i).toReal := by
      simpa only [nsmul_eq_mul] using Finset.sum_le_card_nsmul s₁
        (fun k ↦ (r k).toReal) (r i).toReal fun k hk ↦ hmono (Finset.mem_filter.1 hk).2
    rwa [card_filter_le_fin, Nat.cast_add, Nat.cast_one] at hle
  have hs₂ : (n - (i.val + 1) : ℝ) * (r i).toReal ≤ ∑ k ∈ s₂, (r k).toReal := by
    have hle : (s₂.card : ℝ) * (r i).toReal ≤ ∑ k ∈ s₂, (r k).toReal := by
      simpa only [nsmul_eq_mul] using Finset.card_nsmul_le_sum s₂
        (fun k ↦ (r k).toReal) (r i).toReal fun k hk ↦
          hmono (le_of_not_ge (Finset.mem_filter.1 hk).2)
    rwa [card_filter_not_le_fin, Nat.cast_sub (Nat.succ_le_of_lt i.isLt),
      Nat.cast_succ] at hle
  set a : ℝ := (i.val : ℝ) + 1
  set b : ℝ := (n : ℝ) - a
  have ha : 0 ≤ a := by positivity
  have hle_n : a ≤ n := by
    have hlt : (i.val : ℝ) + 1 ≤ n := by exact_mod_cast Nat.succ_le_of_lt i.isLt
    exact hlt
  have hb : 0 ≤ b := sub_nonneg.2 hle_n
  have hmul₁ : b * cumDist r i ≤ b * (a * (r i).toReal) :=
    mul_le_mul_of_nonneg_left hs₁ hb
  have hmul₂ : a * (b * (r i).toReal) ≤ a * (1 - cumDist r i) :=
    mul_le_mul_of_nonneg_left (by linarith) ha
  have hprod : (n : ℝ) * cumDist r i ≤ a := by nlinarith
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 (NeZero.pos n)
  exact (le_div_iff₀ hn_pos).2 (by linarith)

/-- For isoentropy distributions $\mathbf{p}, \mathbf{q}$ on $\mathrm{Fin}\,n$, the reversed
marginal $\tilde{\mathbf{q}}$ satisfies $F_{\tilde{\mathbf{q}}}(i) \le F_{\mathbf{p}}(i)$ for all
$i : \mathrm{Fin}\,n$. -/
theorem cumDist_permDist_revPerm_le_cumDist {n : ℕ} {p q : PMF (Fin n)}
    (hp : IsIsoentropy p) (hq : IsIsoentropy q) (i : Fin n) :
    cumDist (permDist Fin.revPerm q) i ≤ cumDist p i := by
  have _ : NeZero n := ⟨i.pos.ne'⟩
  exact (cumDist_permDist_revPerm_le hq i).trans (cumDist_le_of_isIsoentropy hp i)

/-- For isoentropy distributions $\mathbf{p}, \mathbf{q}$ on $\mathrm{Fin}\,n$, $\mathbf{p}$ is
first-order stochastically dominated by the reversed distribution $\tilde{\mathbf{q}}$. -/
theorem isStochasticallyDominated_permDist_revPerm {n : ℕ} {p q : PMF (Fin n)}
    (hp : IsIsoentropy p) (hq : IsIsoentropy q) :
    ProbabilityTheory.IsStochasticallyDominated p.toMeasure (permDist Fin.revPerm q).toMeasure := by
  refine ProbabilityTheory.isStochasticallyDominated_iff_lowerSet.2 ⟨by simp, ?_⟩
  intro L _ hL_lower
  let s : Finset (Fin n) := L.toFinite.toFinset
  have hLs : (s : Set (Fin n)) = L := L.toFinite.coe_toFinset
  rcases s.eq_empty_or_nonempty with hs_empty | hs_ne
  · have hL_empty : L = ∅ := by rw [← hLs, hs_empty, Finset.coe_empty]
    rw [hL_empty, MeasureTheory.measure_empty]
    exact bot_le
  · let i₀ : Fin n := s.max' hs_ne
    have hs_eq : s = Finset.univ.filter fun k : Fin n ↦ k ≤ i₀ := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun hk ↦ Finset.le_max' s k hk, fun hk ↦ ?_⟩
      have hi₀L : i₀ ∈ L := (L.toFinite.mem_toFinset).1 (s.max'_mem hs_ne)
      exact (L.toFinite.mem_toFinset).2 (hL_lower hk hi₀L)
    have hmeas_eq : ∀ r : PMF (Fin n), (r.toMeasure L).toReal = cumDist r i₀ := fun r ↦ by
      rw [← hLs, PMF.toMeasure_apply_finset, hs_eq,
        ENNReal.toReal_sum fun k _ ↦ r.apply_ne_top k, ← cumDist_def]
    have hle_real : ((permDist Fin.revPerm q).toMeasure L).toReal ≤ (p.toMeasure L).toReal := by
      rw [hmeas_eq (permDist Fin.revPerm q), hmeas_eq p]
      exact cumDist_permDist_revPerm_le_cumDist hp hq i₀
    exact (ENNReal.toReal_le_toReal (MeasureTheory.measure_ne_top _ _)
      (MeasureTheory.measure_ne_top _ _)).1 hle_real

/-- For any $n$ and any isoentropy distributions $\mathbf{p}, \mathbf{q} \in
\bar{\mathcal{P}}_n$, the set $\mathcal{O}(\mathbf{p}, \mathbf{q})$ of order-preserving couplings
is nonempty. -/
theorem orderPreservingCouplingSet_nonempty {n : ℕ}
    {p q : PMF (Fin n)} (hp : IsIsoentropy p) (hq : IsIsoentropy q) :
    (OrderPreservingCouplingSet p q).Nonempty := by
  obtain ⟨A, hA⟩ :=
    (ProbabilityTheory.exists_transportMatrix_monotone_iff_isStochasticallyDominated
      p (permDist Fin.revPerm q)).2 (isStochasticallyDominated_permDist_revPerm hp hq)
  let P_sub := (couplingSetEquivTransportMatrix p (permDist Fin.revPerm q)).symm A
  refine ⟨P_sub.1, (mem_orderPreservingCouplingSet_iff p q P_sub.1).2 ⟨?_, ?_⟩⟩
  · have hmem := (mem_couplingSet_iff p (permDist Fin.revPerm q) P_sub.1).1 P_sub.2
    exact (mem_isoentropyCouplingSet_iff p q P_sub.1).2
      ⟨1, Fin.revPerm, by rw [permDist_one]; exact hmem.1, hmem.2⟩
  · rw [isOrderPreserving_iff]
    intro i j hj
    by_contra hne
    have hAne : A i j ≠ 0 := by
      rwa [← couplingSetEquivTransportMatrix_symm_apply p (permDist Fin.revPerm q) A (i, j)]
    exact hj.not_ge (hA i j hAne)

end PropositionOne

section CompactnessAndAttainment

private lemma continuous_matrixEntropy {n : ℕ} :
    Continuous (matrixEntropy (n := n)) := by
  change Continuous fun A : Matrix (Fin n) (Fin n) ℝ ↦ matrixEntropy A
  simp_rw [matrixEntropy_eq_sum_negMulLog]
  fun_prop

private lemma toRealMatrix_image_couplingSet {n : ℕ} (p q : PMF (Fin n)) :
    toRealMatrix '' CouplingSet p q =
      {M : Matrix (Fin n) (Fin n) ℝ | (∀ i j, 0 ≤ M i j) ∧
        Matrix.HasMarginals M (fun i ↦ (p i).toReal) (fun j ↦ (q j).toReal)} := by
  ext M
  constructor
  · rintro ⟨P, hP, rfl⟩
    rw [mem_couplingSet_iff] at hP
    refine ⟨fun i j ↦ toRealMatrix_nonneg P i j, (Matrix.hasMarginals_def _ _ _).2 ⟨?_, ?_⟩⟩
    · intro i
      simp_rw [toRealMatrix_apply]
      rw [← ENNReal.toReal_sum fun j _ ↦ P.apply_ne_top (i, j),
        ← PMF.map_fst_apply_fintype P i, hP.1]
    · intro j
      simp_rw [toRealMatrix_apply]
      rw [← ENNReal.toReal_sum fun i _ ↦ P.apply_ne_top (i, j),
        ← PMF.map_snd_apply_fintype P j, hP.2]
  · rintro ⟨hM0, hMarg⟩
    let f : Fin n × Fin n → ℝ := fun z ↦ M z.1 z.2
    have hf : f ∈ TauCeti.RealPlans p q :=
      ⟨fun z ↦ hM0 z.1 z.2, (Matrix.hasMarginals_def _ _ _).1 hMarg |>.1,
        (Matrix.hasMarginals_def _ _ _).1 hMarg |>.2⟩
    let P_sub := (couplingSetEquivTransportMatrix p q).symm (TauCeti.TransportMatrix.ofRealFun hf)
    refine ⟨P_sub.1, P_sub.2, Matrix.ext fun i j ↦ ?_⟩
    rw [toRealMatrix_apply, couplingSetEquivTransportMatrix_symm_apply,
      TauCeti.TransportMatrix.ofRealFun_apply, ENNReal.toReal_ofReal (hM0 i j)]

/-- The image of $\mathcal{C}(\mathbf{p}, \mathbf{q})$ in $\mathbb{R}^{n \times n}$ is compact. -/
theorem isCompact_toRealMatrix_image_couplingSet {n : ℕ} (p q : PMF (Fin n)) :
    IsCompact (toRealMatrix '' CouplingSet p q) := by
  rw [toRealMatrix_image_couplingSet]
  exact Matrix.isCompact_setOf_nonneg_hasMarginals _ _

/-- The image of $\mathcal{C}_e(\mathbf{p}, \mathbf{q})$ in $\mathbb{R}^{n \times n}$ is
compact (`main.tex` line 201). -/
theorem isCompact_toRealMatrix_image_isoentropyCouplingSet {n : ℕ} (p q : PMF (Fin n)) :
    IsCompact (toRealMatrix '' IsoentropyCouplingSet p q) := by
  have hunion : toRealMatrix '' IsoentropyCouplingSet p q =
      ⋃ (σ : Equiv.Perm (Fin n)) (σ' : Equiv.Perm (Fin n)),
        toRealMatrix '' CouplingSet (permDist σ p) (permDist σ' q) := by
    ext M
    simp only [Set.mem_image, mem_isoentropyCouplingSet_iff, mem_couplingSet_iff, Set.mem_iUnion]
    aesop
  rw [hunion]
  exact isCompact_iUnion fun σ ↦ isCompact_iUnion fun σ' ↦
    isCompact_toRealMatrix_image_couplingSet (permDist σ p) (permDist σ' q)

/-- The minimum joint Shannon entropy over $\mathcal{C}(\mathbf{p}, \mathbf{q})$ is attained by
some coupling $\tilde{P} \in \mathcal{C}(\mathbf{p}, \mathbf{q})$. -/
theorem exists_isMinOn_couplingSet {n : ℕ} (p q : PMF (Fin n)) :
    ∃ P ∈ CouplingSet p q, ∀ Q ∈ CouplingSet p q,
      InformationTheory.pmfShannonEntropyReal P ≤ InformationTheory.pmfShannonEntropyReal Q := by
  have hcomp : IsCompact (toRealMatrix '' CouplingSet p q) :=
    isCompact_toRealMatrix_image_couplingSet p q
  have hne : (toRealMatrix '' CouplingSet p q).Nonempty :=
    ⟨toRealMatrix (PMF.prod p q), PMF.prod p q, prod_mem_couplingSet p q, rfl⟩
  obtain ⟨M, hMS, hMmin⟩ := hcomp.exists_isMinOn hne continuous_matrixEntropy.continuousOn
  obtain ⟨P, hP, rfl⟩ := hMS
  refine ⟨P, hP, fun Q hQ ↦ ?_⟩
  have hQS : toRealMatrix Q ∈ toRealMatrix '' CouplingSet p q := ⟨Q, hQ, rfl⟩
  rw [← matrixEntropy_toRealMatrix P, ← matrixEntropy_toRealMatrix Q]
  exact hMmin hQS

private lemma isMinOn_iff_eq_sInf_of_nonneg {α : Type*} {f : α → ℝ}
    (hf : ∀ x, 0 ≤ f x) {S : Set α} {x : α} (hx : x ∈ S) :
    (∀ y ∈ S, f x ≤ f y) ↔ f x = sInf (f '' S) := by
  refine ⟨fun h ↦ le_antisymm ?_ ?_, fun h y hy ↦ ?_⟩
  · exact le_csInf (Set.Nonempty.image f ⟨x, hx⟩) fun _ ⟨y, hy, hyEq⟩ ↦ hyEq ▸ h y hy
  · exact csInf_le ⟨0, fun _ ⟨y, _, hyEq⟩ ↦ hyEq ▸ hf y⟩ (Set.mem_image_of_mem f hx)
  · rw [h]
    exact csInf_le ⟨0, fun _ ⟨z, _, hzEq⟩ ↦ hzEq ▸ hf z⟩ (Set.mem_image_of_mem f hy)

/-- A coupling $P \in \mathcal{C}(\mathbf{p}, \mathbf{q})$ minimizes joint Shannon entropy on
$\mathcal{C}(\mathbf{p}, \mathbf{q})$ if and only if $H(P) = \inf_{Q \in \mathcal{C}(\mathbf{p},
\mathbf{q})} H(Q)$. -/
theorem isMinOn_couplingSet_iff_eq_sInf {n : ℕ} {p q : PMF (Fin n)}
    {P : PMF (Fin n × Fin n)} (hP : P ∈ CouplingSet p q) :
    (∀ Q ∈ CouplingSet p q,
      InformationTheory.pmfShannonEntropyReal P ≤ InformationTheory.pmfShannonEntropyReal Q) ↔
    InformationTheory.pmfShannonEntropyReal P =
      sInf (InformationTheory.pmfShannonEntropyReal '' CouplingSet p q) :=
  isMinOn_iff_eq_sInf_of_nonneg InformationTheory.pmfShannonEntropyReal_nonneg hP

/-- The minimum joint Shannon entropy over $\mathcal{C}_e(\mathbf{p}, \mathbf{q})$ is attained by
some isoentropy coupling $\hat{P} \in \mathcal{C}_e(\mathbf{p}, \mathbf{q})$. -/
theorem exists_isMinOn_isoentropyCouplingSet {n : ℕ} (p q : PMF (Fin n)) :
    ∃ P ∈ IsoentropyCouplingSet p q, ∀ Q ∈ IsoentropyCouplingSet p q,
      InformationTheory.pmfShannonEntropyReal P ≤ InformationTheory.pmfShannonEntropyReal Q := by
  obtain ⟨P, hP, hmin⟩ := exists_isMinOn_couplingSet p q
  refine ⟨P, couplingSet_subset_isoentropyCouplingSet p q hP, fun Q hQ ↦ ?_⟩
  obtain ⟨⟨R, hR⟩, hQuot⟩ :=
    couplingToIsoentropyQuotient_surjective p q (Quotient.mk _ ⟨Q, hQ⟩)
  rw [couplingToIsoentropyQuotient_apply] at hQuot
  exact (hmin R hR).trans_eq (entropy_eq_of_matrixPermEquiv (Quotient.exact hQuot))

/-- A coupling $P \in \mathcal{C}_e(\mathbf{p}, \mathbf{q})$ minimizes joint Shannon entropy on
$\mathcal{C}_e(\mathbf{p}, \mathbf{q})$ if and only if $H(P) = \inf_{Q \in \mathcal{C}_e(
\mathbf{p}, \mathbf{q})} H(Q)$. -/
theorem isMinOn_isoentropyCouplingSet_iff_eq_sInf {n : ℕ} {p q : PMF (Fin n)}
    {P : PMF (Fin n × Fin n)} (hP : P ∈ IsoentropyCouplingSet p q) :
    (∀ Q ∈ IsoentropyCouplingSet p q,
      InformationTheory.pmfShannonEntropyReal P ≤ InformationTheory.pmfShannonEntropyReal Q) ↔
    InformationTheory.pmfShannonEntropyReal P =
      sInf (InformationTheory.pmfShannonEntropyReal '' IsoentropyCouplingSet p q) :=
  isMinOn_iff_eq_sInf_of_nonneg InformationTheory.pmfShannonEntropyReal_nonneg hP

end CompactnessAndAttainment

section MeetDistribution

/-- Pointwise mass increment of the pointwise minimum cumulative distribution
$F_{\mathbf{p}} \wedge F_{\mathbf{q}}$ at index $i : \mathrm{Fin}\,n$. -/
@[nolint defsWithUnderscore]
def meetMass {n : ℕ} (p q : PMF (Fin n)) (i : Fin n) : ℝ :=
  if i.val = 0 then min (cumDist p i) (cumDist q i)
  else min (cumDist p i) (cumDist q i) -
    min (cumDist p ⟨i.val - 1, (Nat.sub_le i.val 1).trans_lt i.isLt⟩)
      (cumDist q ⟨i.val - 1, (Nat.sub_le i.val 1).trans_lt i.isLt⟩)

private lemma meetMass_zero {n : ℕ} (p q : PMF (Fin n)) (h0 : 0 < n) :
    meetMass p q ⟨0, h0⟩ = min (cumDist p ⟨0, h0⟩) (cumDist q ⟨0, h0⟩) := by
  rw [meetMass]
  exact ite_eq_left rfl

private lemma meetMass_succ {n : ℕ} (p q : PMF (Fin n)) {k : ℕ} (hk : k + 1 < n) :
    meetMass p q ⟨k + 1, hk⟩ =
      min (cumDist p ⟨k + 1, hk⟩) (cumDist q ⟨k + 1, hk⟩) -
        min (cumDist p ⟨k, Nat.lt_of_succ_lt hk⟩) (cumDist q ⟨k, Nat.lt_of_succ_lt hk⟩) := by
  rw [meetMass]
  exact ite_eq_right (Nat.succ_ne_zero k)

/-- Every mass increment `meetMass p q i` is nonnegative. -/
theorem meetMass_nonneg {n : ℕ} (p q : PMF (Fin n)) (i : Fin n) : 0 ≤ meetMass p q i := by
  rw [meetMass]
  split_ifs with h
  · exact le_min (cumDist_nonneg p i) (cumDist_nonneg q i)
  · let i' : Fin n := ⟨i.val - 1, (Nat.sub_le i.val 1).trans_lt i.isLt⟩
    have hi' : i' ≤ i := Fin.le_def.2 (Nat.sub_le i.val 1)
    exact sub_nonneg.2 (min_le_min (cumDist_mono p hi') (cumDist_mono q hi'))

/-- Partial sums of `meetMass p q` telescope to `min (cumDist p i) (cumDist q i)`. -/
theorem sum_filter_le_meetMass {n : ℕ} (p q : PMF (Fin n)) (i : Fin n) :
    (∑ k : Fin n with k ≤ i, meetMass p q k) = min (cumDist p i) (cumDist q i) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero i.pos.ne'
  induction i using Fin.induction with
  | zero =>
    have hfilter : (Finset.univ.filter fun k : Fin (m + 1) ↦ k ≤ 0) = {0} := by
      ext k
      simp
    rw [hfilter, Finset.sum_singleton]
    exact meetMass_zero p q (Nat.succ_pos m)
  | succ k ih =>
    have hfilter : (Finset.univ.filter fun j : Fin (m + 1) ↦ j ≤ k.succ) =
        insert k.succ (Finset.univ.filter fun j : Fin (m + 1) ↦ j ≤ k.castSucc) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.ext_iff, Fin.le_def, Fin.val_succ, Fin.val_castSucc]
      omega
    have hk_not : k.succ ∉ Finset.univ.filter fun j : Fin (m + 1) ↦ j ≤ k.castSucc := by
      simp [Fin.le_def]
    rw [hfilter, Finset.sum_insert hk_not, ih]
    have hsucc : meetMass p q k.succ =
        min (cumDist p k.succ) (cumDist q k.succ) -
          min (cumDist p k.castSucc) (cumDist q k.castSucc) :=
      meetMass_succ p q k.succ.isLt
    rw [hsucc, sub_add_cancel]

/-- The mass increments `meetMass p q` sum to `1` over `Fin n`. -/
theorem sum_meetMass_eq_one {n : ℕ} (p q : PMF (Fin n)) :
    ∑ i : Fin n, meetMass p q i = 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · obtain ⟨x, _⟩ := p.support_nonempty
    exact x.elim0
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    have huniv : (Finset.univ : Finset (Fin (m + 1))) =
        Finset.univ.filter fun k : Fin (m + 1) ↦ k ≤ Fin.last m := by
      ext k
      simp [Fin.le_last]
    rw [huniv, sum_filter_le_meetMass, cumDist_fin_last, cumDist_fin_last, min_self]

/-- The extended-real mass increments `ENNReal.ofReal (meetMass p q i)` sum to `1` over
`Fin n`. -/
theorem sum_ofReal_meetMass {n : ℕ} (p q : PMF (Fin n)) :
    ∑ i : Fin n, ENNReal.ofReal (meetMass p q i) = 1 := by
  rw [← ENNReal.ofReal_sum_of_nonneg fun i _ ↦ meetMass_nonneg p q i,
    sum_meetMass_eq_one, ENNReal.ofReal_one]

private lemma cumDist_zero_eq {n : ℕ} (p : PMF (Fin n)) (h0 : 0 < n) :
    cumDist p ⟨0, h0⟩ = (p ⟨0, h0⟩).toReal := by
  have hfilter : (Finset.univ.filter fun k : Fin n ↦ k ≤ ⟨0, h0⟩) = {⟨0, h0⟩} := by
    ext k
    simp [Fin.ext_iff, Fin.le_def]
  rw [cumDist_def, hfilter, Finset.sum_singleton]

private lemma cumDist_succ_sub {n : ℕ} (p : PMF (Fin n)) {k : ℕ} (hk : k + 1 < n) :
    cumDist p ⟨k + 1, hk⟩ - cumDist p ⟨k, Nat.lt_of_succ_lt hk⟩ = (p ⟨k + 1, hk⟩).toReal := by
  let i : Fin n := ⟨k + 1, hk⟩
  let j : Fin n := ⟨k, Nat.lt_of_succ_lt hk⟩
  have hfilter : (Finset.univ.filter fun l : Fin n ↦ l ≤ i) =
      insert i (Finset.univ.filter fun l : Fin n ↦ l ≤ j) := by
    ext l
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Fin.ext_iff, Fin.le_def, i, j]
    omega
  have hnot : i ∉ Finset.univ.filter fun l : Fin n ↦ l ≤ j := by
    simp [Fin.le_def, i, j]
  rw [cumDist_def, cumDist_def, hfilter, Finset.sum_insert hnot]
  ring

private lemma antitone_meetMass {n : ℕ} {p q : PMF (Fin n)}
    (hp : IsIsoentropy p) (hq : IsIsoentropy q) :
    Antitone (meetMass p q) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · intro i
    exact i.elim0
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  refine Fin.monotone_iff_le_succ (f := fun i : Fin (m + 1) ↦
    OrderDual.toDual (meetMass p q i)) |>.2 fun k ↦ ?_
  change meetMass p q k.succ ≤ meetMass p q k.castSucc
  have hk_lt : k.val + 1 < m + 1 := k.succ.isLt
  have hsucc_eq : k.succ = ⟨k.val + 1, hk_lt⟩ := rfl
  have hcast_eq₀ : k.castSucc = ⟨k.val, Nat.lt_of_succ_lt hk_lt⟩ := rfl
  have hsucc : meetMass p q k.succ =
      min (cumDist p k.succ) (cumDist q k.succ) -
        min (cumDist p k.castSucc) (cumDist q k.castSucc) :=
    meetMass_succ p q hk_lt
  rw [hsucc]
  have hp_anti := (isIsoentropy_iff_toReal p).1 hp
  have hq_anti := (isIsoentropy_iff_toReal q).1 hq
  rcases Nat.eq_zero_or_pos k.val with hk0 | hkpos
  · have hk_eq : k.castSucc = ⟨0, Nat.succ_pos m⟩ := Fin.ext hk0
    have hzero : meetMass p q k.castSucc =
        min (cumDist p k.castSucc) (cumDist q k.castSucc) := by
      rw [hk_eq]
      exact meetMass_zero p q (Nat.succ_pos m)
    rw [hzero]
    have hp1 : cumDist p k.succ ≤ 2 * cumDist p k.castSucc := by
      have hsub := cumDist_succ_sub p hk_lt
      rw [← hsucc_eq, ← hcast_eq₀] at hsub
      have hle : (p k.succ).toReal ≤ (p k.castSucc).toReal := hp_anti (Fin.castSucc_le_succ k)
      have hz : cumDist p k.castSucc = (p k.castSucc).toReal := by
        rw [hk_eq]
        exact cumDist_zero_eq p (Nat.succ_pos m)
      linarith
    have hq1 : cumDist q k.succ ≤ 2 * cumDist q k.castSucc := by
      have hsub := cumDist_succ_sub q hk_lt
      rw [← hsucc_eq, ← hcast_eq₀] at hsub
      have hle : (q k.succ).toReal ≤ (q k.castSucc).toReal := hq_anti (Fin.castSucc_le_succ k)
      have hz : cumDist q k.castSucc = (q k.castSucc).toReal := by
        rw [hk_eq]
        exact cumDist_zero_eq q (Nat.succ_pos m)
      linarith
    rcases le_total (cumDist p k.castSucc) (cumDist q k.castSucc) with hpq | hpq
    · rw [min_eq_left hpq]
      linarith [min_le_left (cumDist p k.succ) (cumDist q k.succ)]
    · rw [min_eq_right hpq]
      linarith [min_le_right (cumDist p k.succ) (cumDist q k.succ)]
  · obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hkpos.ne'
    have hj_lt : j + 1 < m + 1 := by omega
    let prev : Fin (m + 1) := ⟨j, Nat.lt_of_succ_lt hj_lt⟩
    have hcast_eq : k.castSucc = ⟨j + 1, hj_lt⟩ := Fin.ext hj
    have hcast : meetMass p q k.castSucc =
        min (cumDist p k.castSucc) (cumDist q k.castSucc) -
          min (cumDist p prev) (cumDist q prev) := by
      rw [hcast_eq]
      exact meetMass_succ p q hj_lt
    rw [hcast]
    have hp_conc : cumDist p k.succ + cumDist p prev ≤ 2 * cumDist p k.castSucc := by
      have h1 := cumDist_succ_sub p hk_lt
      rw [← hsucc_eq, ← hcast_eq₀] at h1
      have h2 := cumDist_succ_sub p hj_lt
      rw [← hcast_eq] at h2
      have hle : (p k.succ).toReal ≤ (p k.castSucc).toReal := hp_anti (Fin.castSucc_le_succ k)
      linarith
    have hq_conc : cumDist q k.succ + cumDist q prev ≤ 2 * cumDist q k.castSucc := by
      have h1 := cumDist_succ_sub q hk_lt
      rw [← hsucc_eq, ← hcast_eq₀] at h1
      have h2 := cumDist_succ_sub q hj_lt
      rw [← hcast_eq] at h2
      have hle : (q k.succ).toReal ≤ (q k.castSucc).toReal := hq_anti (Fin.castSucc_le_succ k)
      linarith
    rcases le_total (cumDist p k.castSucc) (cumDist q k.castSucc) with hpq | hpq
    · rw [min_eq_left hpq]
      linarith [min_le_left (cumDist p k.succ) (cumDist q k.succ),
        min_le_left (cumDist p prev) (cumDist q prev)]
    · rw [min_eq_right hpq]
      linarith [min_le_right (cumDist p k.succ) (cumDist q k.succ),
        min_le_right (cumDist p prev) (cumDist q prev)]

/-- Meet operation on the subtype of isoentropy distributions $\bar{\mathcal{P}}_n$, bundling
the probability mass function $\mathbf{p} \wedge \mathbf{q}$ with its isoentropy proof. -/
@[nolint defsWithUnderscore]
def meetIsoentropy {n : ℕ} (p q : PMF (Fin n))
    (hp : IsIsoentropy p) (hq : IsIsoentropy q) :
    {r : PMF (Fin n) // IsIsoentropy r} :=
  ⟨PMF.ofFintype (fun i ↦ ENNReal.ofReal (meetMass p q i)) (sum_ofReal_meetMass p q), by
    rw [isIsoentropy_iff_toReal]
    intro i j hij
    simp only [PMF.ofFintype_apply, ENNReal.toReal_ofReal (meetMass_nonneg p q _)]
    exact antitone_meetMass hp hq hij⟩

/-- Greatest lower bound distribution $\mathbf{p} \wedge \mathbf{q}$ of two isoentropy
distributions $\mathbf{p}, \mathbf{q} \in \bar{\mathcal{P}}_n$, characterized by the cumulative
distribution function $F_{\mathbf{p} \wedge \mathbf{q}} = F_{\mathbf{p}} \wedge F_{\mathbf{q}}$. -/
@[nolint defsWithUnderscore]
def meetDist {n : ℕ} (p q : PMF (Fin n)) (hp : IsIsoentropy p) (hq : IsIsoentropy q) :
    PMF (Fin n) :=
  (meetIsoentropy p q hp hq).1

/-- Pointwise probability mass of `meetDist p q hp hq` at index `i`. -/
@[simp, grind =]
theorem meetDist_apply {n : ℕ} (p q : PMF (Fin n))
    (hp : IsIsoentropy p) (hq : IsIsoentropy q) (i : Fin n) :
    meetDist p q hp hq i = ENNReal.ofReal (meetMass p q i) := by rfl

/-- Real-valued probability mass of `meetDist p q hp hq` at index `i`. -/
theorem toReal_meetDist_apply {n : ℕ} (p q : PMF (Fin n))
    (hp : IsIsoentropy p) (hq : IsIsoentropy q) (i : Fin n) :
    (meetDist p q hp hq i).toReal = meetMass p q i := by
  rw [meetDist_apply]
  exact ENNReal.toReal_ofReal (meetMass_nonneg p q i)

/-- The cumulative distribution function of `meetDist p q hp hq` equals the pointwise minimum
$F_{\mathbf{p}} \wedge F_{\mathbf{q}}$. -/
@[simp]
theorem cumDist_meetDist {n : ℕ} (p q : PMF (Fin n))
    (hp : IsIsoentropy p) (hq : IsIsoentropy q) (i : Fin n) :
    cumDist (meetDist p q hp hq) i = min (cumDist p i) (cumDist q i) := by
  rw [cumDist_def]
  have hsum : (∑ k : Fin n with k ≤ i, (meetDist p q hp hq k).toReal) =
      ∑ k : Fin n with k ≤ i, meetMass p q k :=
    Finset.sum_congr rfl fun k _ ↦ toReal_meetDist_apply p q hp hq k
  exact hsum.trans (sum_filter_le_meetMass p q i)

/-- Commutativity of the meet distribution: $\mathbf{p} \wedge \mathbf{q} =
\mathbf{q} \wedge \mathbf{p}$. -/
theorem meetDist_comm {n : ℕ} (p q : PMF (Fin n))
    (hp : IsIsoentropy p) (hq : IsIsoentropy q) :
    meetDist p q hp hq = meetDist q p hq hp := by
  ext i
  simp only [meetDist_apply, meetMass, min_comm]

/-- The cumulative distribution of $\mathbf{p} \wedge \mathbf{q}$ is pointwise at most that of
$\mathbf{p}$. -/
theorem cumDist_meetDist_le_left {n : ℕ} (p q : PMF (Fin n))
    (hp : IsIsoentropy p) (hq : IsIsoentropy q) (i : Fin n) :
    cumDist (meetDist p q hp hq) i ≤ cumDist p i := by
  rw [cumDist_meetDist]
  exact min_le_left _ _

/-- The cumulative distribution of $\mathbf{p} \wedge \mathbf{q}$ is pointwise at most that of
$\mathbf{q}$. -/
theorem cumDist_meetDist_le_right {n : ℕ} (p q : PMF (Fin n))
    (hp : IsIsoentropy p) (hq : IsIsoentropy q) (i : Fin n) :
    cumDist (meetDist p q hp hq) i ≤ cumDist q i := by
  rw [cumDist_meetDist]
  exact min_le_right _ _

/-- The meet distribution $\mathbf{p} \wedge \mathbf{q}$ of two isoentropy distributions is
isoentropy. -/
theorem isIsoentropy_meetDist {n : ℕ} (p q : PMF (Fin n))
    (hp : IsIsoentropy p) (hq : IsIsoentropy q) :
    IsIsoentropy (meetDist p q hp hq) :=
  (meetIsoentropy p q hp hq).2

private lemma sum_le_cumDist_of_card_le {n : ℕ} {w : Fin n → ℝ} (hw : Antitone w)
    (hw0 : ∀ i, 0 ≤ w i) {I : Finset (Fin n)} {k : Fin n} (hcard : I.card ≤ k.val + 1) :
    ∑ i ∈ I, w i ≤ ∑ i : Fin n with i ≤ k, w i := by
  let L : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ i ≤ k
  have hLcard : L.card = k.val + 1 := card_filter_le_fin k
  have hdiff_card : (I \ L).card ≤ (L \ I).card := by
    have h1 := Finset.card_sdiff_add_card_inter I L
    have h2 := Finset.card_sdiff_add_card_inter L I
    rw [Finset.inter_comm L I] at h2
    omega
  have h1 : ∑ i ∈ I \ L, w i ≤ ((I \ L).card : ℝ) * w k := by
    refine (Finset.sum_le_card_nsmul (I \ L) w (w k) fun i hi ↦ ?_).trans_eq (nsmul_eq_mul _ _)
    have hiL : i ∉ L := (Finset.mem_sdiff.1 hi).2
    simp only [L, Finset.mem_filter, Finset.mem_univ, true_and] at hiL
    exact hw (le_of_not_ge hiL)
  have h2 : ((I \ L).card : ℝ) * w k ≤ ((L \ I).card : ℝ) * w k :=
    mul_le_mul_of_nonneg_right (Nat.cast_le.2 hdiff_card) (hw0 k)
  have h3 : ((L \ I).card : ℝ) * w k ≤ ∑ j ∈ L \ I, w j := by
    refine (nsmul_eq_mul _ _).symm.trans_le
      (Finset.card_nsmul_le_sum (L \ I) w (w k) fun j hj ↦ ?_)
    have hjL : j ∈ L := (Finset.mem_sdiff.1 hj).1
    simp only [L, Finset.mem_filter, Finset.mem_univ, true_and] at hjL
    exact hw hjL
  have hinter : ∑ i ∈ I ∩ L, w i = ∑ j ∈ L ∩ I, w j := by
    rw [Finset.inter_comm]
  have hs1 : ∑ i ∈ I, w i = ∑ i ∈ I ∩ L, w i + ∑ i ∈ I \ L, w i := by
    rw [← Finset.sum_filter_add_sum_filter_not I (fun i ↦ i ∈ L) w]
    have hf1 : I.filter (fun i ↦ i ∈ L) = I ∩ L := by ext x; simp
    have hf2 : I.filter (fun i ↦ ¬ i ∈ L) = I \ L := by ext x; simp
    rw [hf1, hf2]
  have hs2 : ∑ j ∈ L, w j = ∑ j ∈ L ∩ I, w j + ∑ j ∈ L \ I, w j := by
    rw [← Finset.sum_filter_add_sum_filter_not L (fun j ↦ j ∈ I) w]
    have hf1 : L.filter (fun j ↦ j ∈ I) = L ∩ I := by ext x; simp
    have hf2 : L.filter (fun j ↦ ¬ j ∈ I) = L \ I := by ext x; simp
    rw [hf1, hf2]
  change ∑ i ∈ I, w i ≤ ∑ i ∈ L, w i
  linarith

/-- For any isoentropy distributions $\mathbf{p}, \mathbf{q} \in \bar{\mathcal{P}}_n$ and any
coupling $P \in \mathcal{C}_e(\mathbf{p}, \mathbf{q})$, the Shannon entropy of the meet
distribution satisfies $H(\mathbf{p} \wedge \mathbf{q}) \le H(P)$. -/
theorem entropy_meetDist_le_of_mem_isoentropyCouplingSet {n : ℕ} {p q : PMF (Fin n)}
    (hp : IsIsoentropy p) (hq : IsIsoentropy q)
    {P : PMF (Fin n × Fin n)} (hP : P ∈ IsoentropyCouplingSet p q) :
    InformationTheory.pmfShannonEntropyReal (meetDist p q hp hq) ≤
      InformationTheory.pmfShannonEntropyReal P := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · obtain ⟨z, _⟩ := P.support_nonempty
    exact z.1.elim0
  let m : ℕ := n * n - n
  have hnm : n + m = n * n := Nat.add_sub_cancel' (Nat.le_mul_self n)
  let e : Fin (n + m) ≃ Fin n × Fin n := (finCongr hnm).trans finProdFinEquiv.symm
  let r : PMF (Fin n) := meetDist p q hp hq
  let y : Fin (n + m) → ℝ := Fin.append (fun i : Fin n ↦ (r i).toReal) (0 : Fin m → ℝ)
  let v : Fin (n + m) → ℝ := fun a ↦ (P (e a)).toReal
  let σ : Equiv.Perm (Fin (n + m)) := Tuple.sortDesc v
  let d : Fin (n + m) → ℝ := v ∘ σ
  have hy0 : ∀ a, 0 ≤ y a := fun a ↦ by
    induction a using Fin.addCases with
    | left i => simp [y]
    | right j => simp [y]
  have hd : Antitone d := Tuple.antitone_sortDesc v
  have hsum_y : ∑ a, y a = 1 := by
    rw [Fin.sum_univ_add]
    simp [y, r.sum_toReal_eq_one]
  have hsum_d : ∑ a, d a = 1 := by
    dsimp only [d, Function.comp_apply]
    rw [Equiv.sum_comp σ v, e.sum_comp fun z ↦ (P z).toReal, P.sum_toReal_eq_one]
  have hsum : ∑ a, d a = ∑ a, y a := hsum_d.trans hsum_y.symm
  have hent_y : ∑ a, y a * Real.log (y a) = - InformationTheory.pmfShannonEntropyReal r := by
    rw [Fin.sum_univ_add, InformationTheory.pmfShannonEntropyReal_def]
    simp [y, Real.negMulLog]
  have hent_d : ∑ a, d a * Real.log (d a) = - InformationTheory.pmfShannonEntropyReal P := by
    dsimp only [d, Function.comp_apply]
    rw [Equiv.sum_comp σ (fun a ↦ v a * Real.log (v a)),
      e.sum_comp fun z ↦ (P z).toReal * Real.log (P z).toReal,
      InformationTheory.pmfShannonEntropyReal_def]
    simp [Real.negMulLog]
  have hle : ∀ k : ℕ, TauCeti.prefixSum k d ≤ TauCeti.prefixSum k y := by
    intro k
    rw [TauCeti.prefixSum_append_zero]
    rcases Nat.eq_zero_or_pos k with rfl | hkpos
    · simp
    rcases le_or_gt n k with hnk | hkn
    · rw [TauCeti.prefixSum_of_le hnk (fun i : Fin n ↦ (r i).toReal), r.sum_toReal_eq_one]
      calc TauCeti.prefixSum k d ≤ ∑ a, d a := by
            rw [TauCeti.prefixSum_def]
            exact Finset.sum_le_univ_sum_of_nonneg fun a ↦ ENNReal.toReal_nonneg
        _ = 1 := hsum_d
    · let k₀ : Fin n := ⟨k - 1, Nat.lt_trans (Nat.sub_lt hkpos Nat.zero_lt_one) hkn⟩
      have hk₀_val : k₀.val + 1 = k := Nat.sub_add_cancel hkpos
      have hknm : k ≤ n + m := hkn.le.trans (Nat.le_add_right n m)
      rw [TauCeti.prefixSum_eq_sum_castLE hknm d]
      let f : Fin k ↪ Fin n × Fin n :=
        ⟨fun j ↦ e (σ (Fin.castLE hknm j)),
          e.injective.comp (σ.injective.comp (Fin.castLE_injective hknm))⟩
      let S : Finset (Fin n × Fin n) := Finset.univ.map f
      have hSd : (∑ j : Fin k, d (Fin.castLE hknm j)) = ∑ z ∈ S, (P z).toReal := by
        rw [Finset.sum_map]
        rfl
      have hScard : S.card ≤ k₀.val + 1 := by
        rw [Finset.card_map, Finset.card_fin, hk₀_val]
      have hpy : TauCeti.prefixSum k (fun i : Fin n ↦ (r i).toReal) =
          min (cumDist p k₀) (cumDist q k₀) := by
        rw [← cumDist_meetDist p q hp hq k₀, TauCeti.prefixSum_def, cumDist_def]
        refine Finset.sum_congr ?_ fun _ _ ↦ rfl
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def]
        omega
      rw [hSd, hpy]
      obtain ⟨τ₁, τ₂, hfst, hsnd⟩ := (mem_isoentropyCouplingSet_iff p q P).1 hP
      refine le_min ?_ ?_
      · let I : Finset (Fin n) := (S.image Prod.fst).image τ₁
        have hIcard : I.card ≤ k₀.val + 1 :=
          Finset.card_image_le.trans (Finset.card_image_le.trans hScard)
        have hSsub : S ⊆ (S.image Prod.fst) ×ˢ Finset.univ := fun z hz ↦
          Finset.mem_product.2 ⟨Finset.mem_image_of_mem _ hz, Finset.mem_univ _⟩
        have himg : ∑ i' ∈ I, (p i').toReal =
            ∑ i ∈ S.image Prod.fst, (p (τ₁ i)).toReal :=
          Finset.sum_image fun a _ b _ hab ↦ τ₁.injective hab
        calc ∑ z ∈ S, (P z).toReal
            ≤ ∑ z ∈ (S.image Prod.fst) ×ˢ Finset.univ, (P z).toReal :=
              Finset.sum_le_sum_of_subset_of_nonneg hSsub fun _ _ _ ↦ ENNReal.toReal_nonneg
          _ = ∑ i ∈ S.image Prod.fst, ∑ j : Fin n, (P (i, j)).toReal :=
              Finset.sum_product _ _ _
          _ = ∑ i ∈ S.image Prod.fst, (p (τ₁ i)).toReal :=
              Finset.sum_congr rfl fun i _ ↦ by
                rw [← ENNReal.toReal_sum fun j _ ↦ P.apply_ne_top (i, j),
                  ← PMF.map_fst_apply_fintype P i, hfst, permDist_apply]
          _ = ∑ i' ∈ I, (p i').toReal := himg.symm
          _ ≤ ∑ i' : Fin n with i' ≤ k₀, (p i').toReal :=
              sum_le_cumDist_of_card_le ((isIsoentropy_iff_toReal p).1 hp)
                (fun _ ↦ ENNReal.toReal_nonneg) hIcard
          _ = cumDist p k₀ := (cumDist_def p k₀).symm
      · let J : Finset (Fin n) := (S.image Prod.snd).image τ₂
        have hJcard : J.card ≤ k₀.val + 1 :=
          Finset.card_image_le.trans (Finset.card_image_le.trans hScard)
        have hSsub : S ⊆ Finset.univ ×ˢ (S.image Prod.snd) := fun z hz ↦
          Finset.mem_product.2 ⟨Finset.mem_univ _, Finset.mem_image_of_mem _ hz⟩
        have himg : ∑ j' ∈ J, (q j').toReal =
            ∑ j ∈ S.image Prod.snd, (q (τ₂ j)).toReal :=
          Finset.sum_image fun a _ b _ hab ↦ τ₂.injective hab
        calc ∑ z ∈ S, (P z).toReal
            ≤ ∑ z ∈ Finset.univ ×ˢ (S.image Prod.snd), (P z).toReal :=
              Finset.sum_le_sum_of_subset_of_nonneg hSsub fun _ _ _ ↦ ENNReal.toReal_nonneg
          _ = ∑ j ∈ S.image Prod.snd, ∑ i : Fin n, (P (i, j)).toReal :=
              Finset.sum_product_right _ _ _
          _ = ∑ j ∈ S.image Prod.snd, (q (τ₂ j)).toReal :=
              Finset.sum_congr rfl fun j _ ↦ by
                rw [← ENNReal.toReal_sum fun i _ ↦ P.apply_ne_top (i, j),
                  ← PMF.map_snd_apply_fintype P j, hsnd, permDist_apply]
          _ = ∑ j' ∈ J, (q j').toReal := himg.symm
          _ ≤ ∑ j' : Fin n with j' ≤ k₀, (q j').toReal :=
              sum_le_cumDist_of_card_le ((isIsoentropy_iff_toReal q).1 hq)
                (fun _ ↦ ENNReal.toReal_nonneg) hJcard
          _ = cumDist q k₀ := (cumDist_def q k₀).symm
  let C : ℝ := ∑ a, y a * Real.log (y a)
  let K : Set (Fin (n + m) → ℝ) := {x | (∀ a, 0 ≤ x a) ∧ ∑ a, x a * Real.log (x a) ≤ C}
  have hK_conv : Convex ℝ K := by
    rintro x₁ ⟨hx₁0, hx₁sum⟩ x₂ ⟨hx₂0, hx₂sum⟩ a b ha hb hab
    refine ⟨fun i ↦ add_nonneg (mul_nonneg ha (hx₁0 i)) (mul_nonneg hb (hx₂0 i)), ?_⟩
    have hcell : ∀ i : Fin (n + m),
        (a * x₁ i + b * x₂ i) * Real.log (a * x₁ i + b * x₂ i) ≤
          a * (x₁ i * Real.log (x₁ i)) + b * (x₂ i * Real.log (x₂ i)) := fun i ↦ by
      simpa only [smul_eq_mul] using
        Real.convexOn_mul_log.2 (hx₁0 i) (hx₂0 i) ha hb hab
    calc ∑ i, (a • x₁ + b • x₂) i * Real.log ((a • x₁ + b • x₂) i)
        ≤ ∑ i, (a * (x₁ i * Real.log (x₁ i)) + b * (x₂ i * Real.log (x₂ i))) :=
          Finset.sum_le_sum fun i _ ↦ hcell i
      _ = a * (∑ i, x₁ i * Real.log (x₁ i)) + b * (∑ i, x₂ i * Real.log (x₂ i)) := by
          simp only [Finset.sum_add_distrib, Finset.mul_sum]
      _ ≤ a * C + b * C :=
          add_le_add (mul_le_mul_of_nonneg_left hx₁sum ha) (mul_le_mul_of_nonneg_left hx₂sum hb)
      _ = C := by rw [← add_mul, hab, one_mul]
  have hK_rh : ∀ x ∈ K, ∀ (i j : Fin (n + m)) (δ : ℝ),
      0 ≤ δ → δ ≤ x i - x j → TauCeti.robinHood x i j δ ∈ K := by
    intro x hx i j δ hδ hδ'
    refine hK_conv.robinHood_mem hx ⟨fun a ↦ hx.1 (Equiv.swap i j a), ?_⟩ hδ hδ'
    dsimp only [Function.comp_apply]
    rw [Equiv.sum_comp (Equiv.swap i j) fun a ↦ x a * Real.log (x a)]
    exact hx.2
  have hdK : d ∈ K := TauCeti.mem_of_prefixSum_le_of_sum_eq hK_rh ⟨hy0, le_rfl⟩ hd hle hsum
  linarith [hdK.2, hent_y, hent_d]

/-- For any isoentropy distributions $\mathbf{p}, \mathbf{q} \in \bar{\mathcal{P}}_n$, the Shannon
entropy of the meet distribution satisfies $H(\mathbf{p} \wedge \mathbf{q}) \le \inf_{P \in
\mathcal{C}_e(\mathbf{p}, \mathbf{q})} H(P)$. -/
theorem entropy_meetDist_le_sInf {n : ℕ} {p q : PMF (Fin n)}
    (hp : IsIsoentropy p) (hq : IsIsoentropy q) :
    InformationTheory.pmfShannonEntropyReal (meetDist p q hp hq) ≤
      sInf (InformationTheory.pmfShannonEntropyReal '' IsoentropyCouplingSet p q) := by
  refine le_csInf ((isoentropyCouplingSet_nonempty p q).image _) ?_
  rintro _ ⟨P, hP, rfl⟩
  exact entropy_meetDist_le_of_mem_isoentropyCouplingSet hp hq hP

end MeetDistribution

end Papers.arxiv_2206_03676

end
