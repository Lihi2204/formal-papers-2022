module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Misha Feigin, Martin Vrabec, "Bispectrality
   of $AG_2$ Calogero-Moser-Sutherland system", arXiv:2204.03677 (v1),
   https://arxiv.org/abs/2204.03677, DOI: https://doi.org/10.1007/s11040-022-09440-7. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_03677.WeylSingularitySet

/-!
# Generalised Rational Macdonald–Ruijsenaars Operators and Quasi-Invariant Ring Preservation

This module formalizes, under standard Lean axioms, the general theory of rational
Macdonald–Ruijsenaars difference operators $D = \sum_{\tau \in S} a_\tau(z) (T_\tau - 1)$
preserving the ring $\mathcal{R}^a$ of quasi-invariant entire functions on $\mathbb{C}^n$.

## Main declarations

* `SatisfiesResidueCondAt`, `isNonSingularAtHyperplane_zero_of_symm`,
  `isNonSingularAtHyperplane_of_residueCondAt`, `hasEntireApplication_diffOp_of_residueCond`:
  hyperplane non-singularity at $c = 0$ and $c \neq 0$, and global entire extension of $Dp(z)$.
* `SatisfiesOffAxiomaticsAt`, `SatisfiesOffAxiomatics`,
  `applyEntire_diffOp_shift_eq_of_offAxiomatics`,
  `applyEntire_diffOp_mem_quasiInvariantAnalyticSubring`: off-axiomatics hyperplane conditions
  2(a)–2(b), hyperplane quasi-invariance of $Dp(z)$, and preservation of $\mathcal{R}^a$.
* `hyperplaneResidue_add_weylGroup_eq_zero`, `isNonSingularAtHyperplane_weylGroup`,
  `isNonSingularAtHyperplane_orbit_of_pos_real`, `satisfiesOffAxiomatics_weylGroup`,
  `satisfiesOffAxiomaticsAt_weylGroup_iff_of_fix`: $W$-equivariance of residue cancellation and
  off-axiomatics conditions across root and shift orbits.

## Source correspondence

In `AG2RationalBispectrality.tex` (`arXiv:2204.03677v1`),
Section 3 (, lines 594–726):

* Theorem 3.2 (, lines 594–681):
  `isNonSingularAtHyperplane_zero_of_symm`, `isNonSingularAtHyperplane_of_residueCondAt`,
  `applyEntire_diffOp_shift_eq_of_offAxiomatics`,
  `applyEntire_diffOp_mem_quasiInvariantAnalyticSubring`.
* Lemma 3.3 (, lines 686–696):
  `hyperplaneResidue_add_weylGroup_eq_zero`.
* Corollary 3.4 (, lines 698–704):
  `isNonSingularAtHyperplane_weylGroup`, `isNonSingularAtHyperplane_orbit_of_pos_real`.
* Lemma 3.5 (, lines 707–721):
  `satisfiesOffAxiomatics_weylGroup`.
* Remark 3.6 (, lines 723–725):
  `satisfiesOffAxiomaticsAt_weylGroup_iff_of_fix`.

## Formalization notes

None.
-/

public section

open Filter Function Metric Set Topology

namespace Papers.arxiv_2204_03677

/-! ### 1. Hyperplane Non-Singularity, Off-Axiomatics, and Ring Preservation -/

section RingPreservation

/-- Residue-cancellation condition at $(\alpha, c)$: for all $\tau \in S$ with $(\alpha, c) \in
S_\tau$ and $\lambda = s_\alpha(\tau) - 2c\alpha \neq 0$, $\mathrm{res}_{\langle \alpha, z \rangle
= c\alpha^2}(a_\tau + a_\lambda) = 0$. -/
def SatisfiesResidueCondAt {n : ℕ} (cfg : RootConfig n) (S : Finset (Fin n → ℂ))
    (A : (Fin n → ℂ) → Finset ℕ) (a : (Fin n → ℂ) → RatFuncn n)
    (α : Fin n → ℂ) (c : ℂ) : Prop :=
  ∀ τ ∈ S, (α, c) ∈ singularitySet cfg S A τ → partnerShift α τ c ≠ 0 →
    hyperplaneResidue α (c * bilinPair α α) (a τ + a (partnerShift α τ c)) = 0

/-- At $c = 0$, residue cancellation holds automatically from $(D_2)$ and $(D_3)$. -/
theorem satisfiesResidueCondAt_zero {n : ℕ} {cfg : RootConfig n} {S : Finset (Fin n → ℂ)}
    {A : (Fin n → ℂ) → Finset ℕ} {a : (Fin n → ℂ) → RatFuncn n}
    (hD₂ : SatisfiesSingularityCond cfg S A a) (hD₃ : SatisfiesSymmetryCond cfg S a)
    {α : Fin n → ℂ} (hα : α ∈ cfg.reducedPosRoots) :
    SatisfiesResidueCondAt cfg S A a α 0 := by
  intro τ hτ hmem hlam_ne
  have hα_ni : bilinPair α α ≠ 0 :=
    cfg.nonisotropic α (cfg.posRoots_subset_roots (cfg.reducedPosRoots_subset_posRoots hα))
  have hlamS : partnerShift α τ 0 ∈ S :=
    ((mem_singularitySet.mp hmem).2.1).resolve_left hlam_ne
  have h1 := hasAtMostSimplePole_of_singularityCond hD₂ hτ hα 0
  have h2 := hasAtMostSimplePole_of_singularityCond hD₂ hlamS hα 0
  rw [zero_mul] at h1 h2 ⊢
  have hs_mem : orthoReflectEquiv α hα_ni ∈ weylGroup cfg :=
    orthoReflectEquiv_mem_weylGroup_of_mem_reducedPosRoots hα
  have hsym : a (partnerShift α τ 0) = ratMapLinearEquiv (orthoReflectEquiv α hα_ni) (a τ) := by
    rw [partnerShift_zero_right, ← orthoReflectEquiv_apply α hα_ni τ, ← hD₃ _ hs_mem τ hτ]
  rw [hyperplaneResidue_add hα_ni 0 h1 h2, hsym, hyperplaneResidue_orthoReflect_zero hα_ni,
    add_neg_cancel]

private lemma exists_clear_at_hyperplane {n : ℕ} {cfg : RootConfig n}
    {S : Finset (Fin n → ℂ)} {A : (Fin n → ℂ) → Finset ℕ} {a : (Fin n → ℂ) → RatFuncn n}
    (hD₂ : SatisfiesSingularityCond cfg S A a) {α : Fin n → ℂ} (hα : α ∈ cfg.reducedPosRoots)
    (c : ℂ) :
    ∃ (Q : MvPolynomial (Fin n) ℂ) (M : (Fin n → ℂ) → MvPolynomial (Fin n) ℂ),
      ¬ (affineLinearForm α (c * bilinPair α α) ∣ Q) ∧
      ∀ τ ∈ S,
        a τ * algebraMap (MvPolynomial (Fin n) ℂ) (RatFuncn n)
          (affineLinearForm α (c * bilinPair α α) * Q) =
          algebraMap (MvPolynomial (Fin n) ℂ) (RatFuncn n) (M τ) := by
  let dec : DecidableEq ((Fin n → ℂ) × ℂ) := Classical.decEq _
  let a₀ := c * bilinPair α α
  let H := allSingHyperplanes cfg S A
  let Q := ∏ q ∈ @Finset.erase _ dec H (α, a₀), affineLinearForm q.1 q.2
  have hα0 : α ≠ 0 := cfg.ne_zero_of_mem_posRoots (cfg.reducedPosRoots_subset_posRoots hα)
  have hprime := prime_affineLinearForm hα0 a₀
  have hndvd : ¬ (affineLinearForm α a₀ ∣ Q) := by
    dsimp only [Q]
    have hsub : @Finset.erase _ dec H (α, a₀) ⊆ H := Finset.erase_subset _ _
    have hnot : (α, a₀) ∉ @Finset.erase _ dec H (α, a₀) := Finset.notMem_erase _ _
    generalize hT : @Finset.erase _ dec H (α, a₀) = T at hsub hnot ⊢
    clear hT
    induction T using Finset.induction_on with
    | empty => exact hprime.not_dvd_one
    | insert q s hq ih =>
      rw [Finset.mem_insert, not_or] at hnot
      rw [Finset.prod_insert hq]
      refine hprime.not_dvd_mul (fun hdvd ↦ ?_)
        (ih ((Finset.subset_insert q s).trans hsub) hnot.2)
      have hq_red := mem_allSingHyperplanes_reducedPosRoots (hsub (Finset.mem_insert_self q s))
      have hq0 := cfg.ne_zero_of_mem_posRoots (cfg.reducedPosRoots_subset_posRoots hq_red)
      exact not_associated_affineLinearForm_of_mem_reducedPosRoots hα hq_red hnot.1
        (hprime.irreducible.associated_of_dvd (prime_affineLinearForm hq0 q.2).irreducible hdvd)
  have hdvd_H : (∏ q ∈ H, affineLinearForm q.1 q.2) ∣ affineLinearForm α a₀ * Q := by
    by_cases hm : (α, a₀) ∈ H
    · exact ⟨1, by
        rw [mul_one]
        exact @Finset.mul_prod_erase _ _ _ dec H (fun q ↦ affineLinearForm q.1 q.2) (α, a₀) hm⟩
    · dsimp only [Q]
      rw [@Finset.erase_eq_of_notMem _ dec (α, a₀) H hm]
      exact dvd_mul_left _ _
  obtain ⟨K, hK⟩ := hdvd_H
  choose P_H hP_H using fun τ (hτ : τ ∈ S) ↦ clear_a_of_singularityCond hD₂ hτ
  let M : (Fin n → ℂ) → MvPolynomial (Fin n) ℂ := fun τ ↦
    if hτ : τ ∈ S then P_H τ hτ * K else 0
  refine ⟨Q, M, hndvd, fun τ hτ ↦ ?_⟩
  dsimp only [a₀, H] at hK
  simp only [M, hτ, ↓reduceDIte]
  rw [hK, map_mul, ← mul_assoc, hP_H τ hτ, map_mul]

private lemma diffOp_clear_eval_sum {n : ℕ} {S : Finset (Fin n → ℂ)} (hS0 : (0 : Fin n → ℂ) ∉ S)
    {a : (Fin n → ℂ) → RatFuncn n} {Q : MvPolynomial (Fin n) ℂ}
    {M : (Fin n → ℂ) → MvPolynomial (Fin n) ℂ}
    (hM : ∀ τ ∈ S, a τ * algebraMap (MvPolynomial (Fin n) ℂ) (RatFuncn n) Q =
      algebraMap (MvPolynomial (Fin n) ℂ) (RatFuncn n) (M τ)) :
    let P_op : (Fin n → ℂ) → MvPolynomial (Fin n) ℂ := by
      classical exact fun ν ↦ if ν ∈ S then M ν else if ν = 0 then -∑ τ ∈ S, M τ else 0
    (∀ ν ∈ (diffOp S a).support,
      (diffOp S a).coeff ν * algebraMap (MvPolynomial (Fin n) ℂ) (RatFuncn n) Q =
        algebraMap (MvPolynomial (Fin n) ℂ) (RatFuncn n) (P_op ν)) ∧
    (∀ (p : (Fin n → ℂ) → ℂ) (z : Fin n → ℂ),
      ∑ ν ∈ (diffOp S a).support, MvPolynomial.eval z (P_op ν) * p (z + ν) =
        ∑ τ ∈ S, MvPolynomial.eval z (M τ) * (p (z + τ) - p z)) := by
  classical
  dsimp only
  let P_op : (Fin n → ℂ) → MvPolynomial (Fin n) ℂ := fun ν ↦
    if ν ∈ S then M ν else if ν = 0 then -∑ τ ∈ S, M τ else 0
  have hclear : ∀ ν ∈ insert (0 : Fin n → ℂ) S,
      (diffOp S a).coeff ν * algebraMap (MvPolynomial (Fin n) ℂ) (RatFuncn n) Q =
        algebraMap (MvPolynomial (Fin n) ℂ) (RatFuncn n) (P_op ν) := fun ν hν ↦ by
    rcases Finset.mem_insert.mp hν with rfl | hνS
    · simp only [P_op, hS0, ↓reduceIte, coeff_diffOp_zero hS0, neg_mul, Finset.sum_mul,
        map_neg, map_sum]
      congr 1
      exact Finset.sum_congr rfl fun τ hτ ↦ hM τ hτ
    · simp only [P_op, hνS, ↓reduceIte, coeff_diffOp_of_mem hS0 a hνS, hM ν hνS]
  refine ⟨fun ν hν ↦ hclear ν (support_diffOp_subset S a hν), fun p z ↦ ?_⟩
  have hexp : ∑ ν ∈ (diffOp S a).support, MvPolynomial.eval z (P_op ν) * p (z + ν) =
      ∑ ν ∈ insert 0 S, MvPolynomial.eval z (P_op ν) * p (z + ν) := by
    refine Finset.sum_subset (support_diffOp_subset S a) fun ν hνi hνn ↦ ?_
    have hP0 : P_op ν = 0 := IsFractionRing.injective (MvPolynomial (Fin n) ℂ) (RatFuncn n) (by
      rw [← hclear ν hνi, (diffOp S a).coeff_eq_zero_of_notMem_support hνn, zero_mul, map_zero])
    simp [hP0]
  rw [hexp, Finset.sum_insert hS0]
  simp only [P_op, hS0, ↓reduceIte, add_zero, map_neg, map_sum, neg_mul, Finset.sum_mul]
  have hS_sum : ∑ x ∈ S, MvPolynomial.eval z (if x ∈ S then M x else
        if x = 0 then -∑ τ ∈ S, M τ else 0) * p (z + x) =
      ∑ τ ∈ S, MvPolynomial.eval z (M τ) * p (z + τ) :=
    Finset.sum_congr rfl fun τ hτ ↦ by simp [hτ]
  rw [hS_sum]
  simp only [mul_sub, Finset.sum_sub_distrib]
  ring

/-- Hyperplane non-singularity of $Dp(z)$ at $\langle \alpha, z \rangle = c\alpha^2$ from
`SatisfiesResidueCondAt cfg S A a α c` and $(D_2)$ for $p \in \mathcal{R}^a$. -/
theorem isNonSingularAtHyperplane_of_residueCondAt {n : ℕ} {cfg : RootConfig n}
    {S : Finset (Fin n → ℂ)} (hS0 : (0 : Fin n → ℂ) ∉ S)
    {A : (Fin n → ℂ) → Finset ℕ} {a : (Fin n → ℂ) → RatFuncn n}
    (hD₂ : SatisfiesSingularityCond cfg S A a)
    {α : Fin n → ℂ} (hα : α ∈ cfg.reducedPosRoots) (c : ℂ)
    (hRes : SatisfiesResidueCondAt cfg S A a α c)
    {p : (Fin n → ℂ) → ℂ} (hp : p ∈ quasiInvariantAnalyticSubring cfg.reducedPosRoots A) :
    IsNonSingularAtHyperplane α (c * bilinPair α α) (diffOp S a) p := by
  classical
  have hα_ni : bilinPair α α ≠ 0 :=
    cfg.nonisotropic α (cfg.posRoots_subset_roots (cfg.reducedPosRoots_subset_posRoots hα))
  let a₀ := c * bilinPair α α
  obtain ⟨Q, M, hQ, hM⟩ := exists_clear_at_hyperplane hD₂ hα c
  obtain ⟨hclear, hsum_rw⟩ := diffOp_clear_eval_sum hS0 hM
  rw [isNonSingularAtHyperplane_iff]
  refine ⟨Q, _, hQ, hclear, fun z hz ↦ ?_⟩
  rw [hsum_rw p z]
  let T_pair := S.filter fun τ ↦ (α, c) ∈ singularitySet cfg S A τ ∧ partnerShift α τ c ≠ 0
  have hred_pair : ∑ τ ∈ S, MvPolynomial.eval z (M τ) * (p (z + τ) - p z) =
      ∑ τ ∈ T_pair, MvPolynomial.eval z (M τ) * (p (z + τ) - p z) := by
    refine (Finset.sum_subset (Finset.filter_subset _ S) fun τ hτ hnot ↦ ?_).symm
    rw [Finset.mem_filter] at hnot
    by_cases hmem : (α, c) ∈ singularitySet cfg S A τ
    · have hlam0 : partnerShift α τ c = 0 := by tauto
      have hp_eq := quasiInvariant_eval_eq_partnerShift hp hα τ c
        (mem_singularitySet.mp hmem).2.2 hz
      rw [hlam0, add_zero] at hp_eq
      simp [hp_eq]
    · have hreg := (isRegularAtHyperplane_iff_notMem_singularitySet hD₂ hτ hα c).mpr hmem
      have hres0 := (isRegularAtHyperplane_iff_hyperplaneResidue_eq_zero hα_ni a₀
        (hasAtMostSimplePole_of_singularityCond hD₂ hτ hα c)).mp hreg
      have hev0 := (hyperplaneResidue_eq_zero_iff_forall_eval_eq_zero hα_ni a₀ hQ
        (hM τ hτ)).mp hres0 z hz
      simp [hev0]
  rw [hred_pair]
  have hinv_mem : ∀ τ ∈ T_pair, partnerShift α τ c ∈ T_pair := fun τ hτ ↦ by
    obtain ⟨hτS, hmem, hlam0⟩ := Finset.mem_filter.mp hτ
    have hlamS : partnerShift α τ c ∈ S := ((mem_singularitySet.mp hmem).2.1).resolve_left hlam0
    refine Finset.mem_filter.mpr ⟨hlamS,
      (mem_singularitySet_partnerShift_iff hτS hlamS).mpr hmem, ?_⟩
    rw [partnerShift_partnerShift hα_ni]
    exact fun heq ↦ hS0 (heq ▸ hτS)
  have hbij : ∑ τ ∈ T_pair, MvPolynomial.eval z (M τ) * (p (z + τ) - p z) =
      ∑ τ ∈ T_pair, MvPolynomial.eval z (M (partnerShift α τ c)) *
        (p (z + partnerShift α τ c) - p z) :=
    Finset.sum_nbij' (fun τ ↦ partnerShift α τ c) (fun τ ↦ partnerShift α τ c)
      hinv_mem hinv_mem (fun τ _ ↦ partnerShift_partnerShift hα_ni τ c)
      (fun τ _ ↦ partnerShift_partnerShift hα_ni τ c)
      (fun τ _ ↦ by rw [partnerShift_partnerShift hα_ni])
  apply mul_left_cancel₀ (two_ne_zero' ℂ)
  rw [mul_zero, two_mul]
  calc ∑ τ ∈ T_pair, MvPolynomial.eval z (M τ) * (p (z + τ) - p z) +
        ∑ τ ∈ T_pair, MvPolynomial.eval z (M τ) * (p (z + τ) - p z)
      = ∑ τ ∈ T_pair, MvPolynomial.eval z (M τ) * (p (z + τ) - p z) +
          ∑ τ ∈ T_pair, MvPolynomial.eval z (M (partnerShift α τ c)) *
            (p (z + partnerShift α τ c) - p z) := by rw [← hbij]
    _ = ∑ τ ∈ T_pair, (MvPolynomial.eval z (M τ + M (partnerShift α τ c)) *
          (p (z + τ) - p z)) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun τ hτ ↦ ?_
        obtain ⟨_, hmem, _⟩ := Finset.mem_filter.mp hτ
        have hp_eq := quasiInvariant_eval_eq_partnerShift hp hα τ c
          (mem_singularitySet.mp hmem).2.2 hz
        rw [hp_eq, map_add, add_mul]
    _ = 0 := Finset.sum_eq_zero fun τ hτ ↦ by
        obtain ⟨hτS, hmem, hlam0⟩ := Finset.mem_filter.mp hτ
        have hlamS : partnerShift α τ c ∈ S :=
          ((mem_singularitySet.mp hmem).2.1).resolve_left hlam0
        have hclear_add : (a τ + a (partnerShift α τ c)) *
            algebraMap (MvPolynomial (Fin n) ℂ) (RatFuncn n) (affineLinearForm α a₀ * Q) =
            algebraMap (MvPolynomial (Fin n) ℂ) (RatFuncn n) (M τ + M (partnerShift α τ c)) := by
          rw [add_mul, hM τ hτS, hM _ hlamS, map_add]
        have hev0 := (hyperplaneResidue_eq_zero_iff_forall_eval_eq_zero hα_ni a₀ hQ
          hclear_add).mp (hRes τ hτS hmem hlam0) z hz
        simp [hev0]

/-- Non-singularity of $Dp(z)$ at $\langle \alpha, z \rangle = 0$ holds automatically under
$(D_2)$ and $(D_3)$ for every $\alpha \in R^r_+$ and $p \in \mathcal{R}^a$. -/
theorem isNonSingularAtHyperplane_zero_of_symm {n : ℕ} {cfg : RootConfig n}
    {S : Finset (Fin n → ℂ)} (hS0 : (0 : Fin n → ℂ) ∉ S)
    {A : (Fin n → ℂ) → Finset ℕ} {a : (Fin n → ℂ) → RatFuncn n}
    (hD₂ : SatisfiesSingularityCond cfg S A a) (hD₃ : SatisfiesSymmetryCond cfg S a)
    {α : Fin n → ℂ} (hα : α ∈ cfg.reducedPosRoots)
    {p : (Fin n → ℂ) → ℂ} (hp : p ∈ quasiInvariantAnalyticSubring cfg.reducedPosRoots A) :
    IsNonSingularAtHyperplane α 0 (diffOp S a) p := by
  simpa using isNonSingularAtHyperplane_of_residueCondAt hS0 hD₂ hα 0
    (satisfiesResidueCondAt_zero hD₂ hD₃ hα) hp

/-- Global entire application `HasEntireApplication (diffOp S a) p` once `IsNonSingularAtHyperplane`
holds at every singularity in $\bigcup_{\tau \in S} S_\tau$. -/
theorem hasEntireApplication_diffOp_of_forall_isNonSingular {n : ℕ} {cfg : RootConfig n}
    {S : Finset (Fin n → ℂ)} (hS0 : (0 : Fin n → ℂ) ∉ S)
    {A : (Fin n → ℂ) → Finset ℕ} {a : (Fin n → ℂ) → RatFuncn n}
    (hD₂ : SatisfiesSingularityCond cfg S A a) {p : (Fin n → ℂ) → ℂ}
    (hp : AnalyticOnNhd ℂ p Set.univ)
    (hns : ∀ τ ∈ S, ∀ r ∈ singularitySet cfg S A τ,
      IsNonSingularAtHyperplane r.1 (r.2 * bilinPair r.1 r.1) (diffOp S a) p) :
    HasEntireApplication (diffOp S a) p := by
  classical
  refine hasEntireApplication_of_forall_isNonSingular hp (allSingHyperplanes cfg S A)
    (fun _ hq ↦ cfg.ne_zero_of_mem_posRoots
      (cfg.reducedPosRoots_subset_posRoots (mem_allSingHyperplanes_reducedPosRoots hq)))
    (fun _ hq₁ _ hq₂ hne ↦ not_associated_affineLinearForm_of_mem_reducedPosRoots
      (mem_allSingHyperplanes_reducedPosRoots hq₁)
      (mem_allSingHyperplanes_reducedPosRoots hq₂) hne)
    (clear_diffOp_of_singularityCond hS0 hD₂)
    fun q hq ↦ ?_
  rw [mem_allSingHyperplanes] at hq
  obtain ⟨τ, hτ, r, hr, rfl⟩ := hq
  exact hns τ hτ r hr

/-- Global entire application `HasEntireApplication (diffOp S a) p` from $(D_2)$, $(D_3)$, and
`SatisfiesResidueCondAt` across all $\beta \in R^r_+$ and $c \neq 0$. -/
theorem hasEntireApplication_diffOp_of_residueCond {n : ℕ} {cfg : RootConfig n}
    {S : Finset (Fin n → ℂ)} (hS0 : (0 : Fin n → ℂ) ∉ S)
    {A : (Fin n → ℂ) → Finset ℕ} {a : (Fin n → ℂ) → RatFuncn n}
    (hD₂ : SatisfiesSingularityCond cfg S A a) (hD₃ : SatisfiesSymmetryCond cfg S a)
    (hRes : ∀ β ∈ cfg.reducedPosRoots, ∀ c : ℂ, c ≠ 0 → SatisfiesResidueCondAt cfg S A a β c)
    {p : (Fin n → ℂ) → ℂ} (hp : p ∈ quasiInvariantAnalyticSubring cfg.reducedPosRoots A) :
    HasEntireApplication (diffOp S a) p :=
  hasEntireApplication_diffOp_of_forall_isNonSingular hS0 hD₂ hp.1 fun _ _ r hr ↦ by
    have hr_red := (mem_singularitySet.mp hr).1
    by_cases hc : r.2 = 0
    · rw [hc, zero_mul]
      exact isNonSingularAtHyperplane_zero_of_symm hS0 hD₂ hD₃ hr_red hp
    · exact isNonSingularAtHyperplane_of_residueCondAt hS0 hD₂ hr_red r.2 (hRes r.1 hr_red r.2 hc)
        hp

/-- Off-axiomatics condition at a root $\alpha$ and shift $\tau \in S$: for all $t \in A_\alpha$
with $|t + \langle \tau, (2\alpha)^\vee \rangle| \notin A_\alpha \cup \{0\}$, either (a)
$a_\tau(z + t\alpha) = 0$ at $\langle \alpha, z \rangle = 0$, or (b)
$\lambda = s_\alpha(\tau) - 2t\alpha \in S$ and $a_\lambda(z + t\alpha) = a_\tau(z + t\alpha)$ at
$\langle \alpha, z \rangle = 0$. -/
def SatisfiesOffAxiomaticsAt {n : ℕ} (S : Finset (Fin n → ℂ))
    (A : (Fin n → ℂ) → Finset ℕ) (a : (Fin n → ℂ) → RatFuncn n)
    (α τ : Fin n → ℂ) : Prop :=
  ∀ t ∈ A α,
    ¬ MemSignedShifts (A α) ((t : ℂ) + bilinPair τ (coroot ((2 : ℂ) • α))) →
    (t : ℂ) + bilinPair τ (coroot ((2 : ℂ) • α)) ≠ 0 →
    (IsRegularAtHyperplane α 0 (shiftRatFunc ((t : ℂ) • α) (a τ)) ∧
      restrHyperplane α 0 (shiftRatFunc ((t : ℂ) • α) (a τ)) = 0) ∨
    (partnerShift α τ (t : ℂ) ∈ S ∧
      IsRegularAtHyperplane α 0 (shiftRatFunc ((t : ℂ) • α) (a τ)) ∧
      IsRegularAtHyperplane α 0
        (shiftRatFunc ((t : ℂ) • α) (a (partnerShift α τ (t : ℂ)))) ∧
      restrHyperplane α 0 (shiftRatFunc ((t : ℂ) • α) (a (partnerShift α τ (t : ℂ)))) =
        restrHyperplane α 0 (shiftRatFunc ((t : ℂ) • α) (a τ)))

/-- Off-axiomatics condition for $\alpha \in R^r_+$ across all $\tau \in S$. -/
def SatisfiesOffAxiomatics {n : ℕ} (S : Finset (Fin n → ℂ))
    (A : (Fin n → ℂ) → Finset ℕ) (a : (Fin n → ℂ) → RatFuncn n) (α : Fin n → ℂ) : Prop :=
  ∀ τ ∈ S, SatisfiesOffAxiomaticsAt S A a α τ

/-- Under $(D_2)$, both $a_\tau(z + t\alpha)$ and $a_\lambda(z + t\alpha)$ are automatically
regular along $\langle \alpha, z \rangle = 0$ in the off-axiomatics regime, and restriction at
$\langle \alpha, z \rangle = 0$ coincides with `restrHyperplane α (t * ⟨α, α⟩)`. -/
theorem satisfiesOffAxiomaticsAt_iff_of_singularityCond {n : ℕ} {cfg : RootConfig n}
    {S : Finset (Fin n → ℂ)} {A : (Fin n → ℂ) → Finset ℕ} {a : (Fin n → ℂ) → RatFuncn n}
    (hD₂ : SatisfiesSingularityCond cfg S A a) {α : Fin n → ℂ} (hα : α ∈ cfg.reducedPosRoots)
    {τ : Fin n → ℂ} (hτ : τ ∈ S) :
    SatisfiesOffAxiomaticsAt S A a α τ ↔
      ∀ t ∈ A α,
        ¬ MemSignedShifts (A α) ((t : ℂ) + bilinPair τ (coroot ((2 : ℂ) • α))) →
        (t : ℂ) + bilinPair τ (coroot ((2 : ℂ) • α)) ≠ 0 →
        restrHyperplane α ((t : ℂ) * bilinPair α α) (a τ) = 0 ∨
        (partnerShift α τ (t : ℂ) ∈ S ∧
          restrHyperplane α ((t : ℂ) * bilinPair α α) (a (partnerShift α τ (t : ℂ))) =
            restrHyperplane α ((t : ℂ) * bilinPair α α) (a τ)) := by
  have hα_ni : bilinPair α α ≠ 0 :=
    cfg.nonisotropic α (cfg.posRoots_subset_roots (cfg.reducedPosRoots_subset_posRoots hα))
  refine ⟨fun h t ht hns hne ↦ ?_, fun h t ht hns hne ↦ ?_⟩
  · rcases h t ht hns hne with ⟨_, h0⟩ | ⟨hlamS, _, _, heq⟩
    · rw [restrHyperplane_zero_shiftRatFunc_smul hα_ni] at h0
      exact Or.inl h0
    · rw [restrHyperplane_zero_shiftRatFunc_smul hα_ni,
        restrHyperplane_zero_shiftRatFunc_smul hα_ni] at heq
      exact Or.inr ⟨hlamS, heq⟩
  · have hreg_τ : IsRegularAtHyperplane α 0 (shiftRatFunc ((t : ℂ) • α) (a τ)) := by
      rw [isRegularAtHyperplane_zero_shiftRatFunc_smul_iff,
        isRegularAtHyperplane_iff_notMem_singularitySet hD₂ hτ hα]
      exact fun hm ↦ hns (mem_singularitySet.mp hm).2.2
    rcases h t ht hns hne with h0 | ⟨hlamS, heq⟩
    · exact Or.inl ⟨hreg_τ, by rwa [restrHyperplane_zero_shiftRatFunc_smul hα_ni]⟩
    · have hreg_lam : IsRegularAtHyperplane α 0
          (shiftRatFunc ((t : ℂ) • α) (a (partnerShift α τ (t : ℂ)))) := by
        rw [isRegularAtHyperplane_zero_shiftRatFunc_smul_iff,
          isRegularAtHyperplane_iff_notMem_singularitySet hD₂ hlamS hα]
        intro hm
        have hcor := (mem_singularitySet.mp hm).2.2
        rw [add_bilinPair_partnerShift_coroot_two_smul hα_ni, memSignedShifts_neg_iff] at hcor
        exact hns hcor
      exact Or.inr ⟨hlamS, hreg_τ, hreg_lam, by
        rwa [restrHyperplane_zero_shiftRatFunc_smul hα_ni,
          restrHyperplane_zero_shiftRatFunc_smul hα_ni]⟩

private lemma exists_entire_oneDim_div {g : ℂ → ℂ} (hg : AnalyticOnNhd ℂ g Set.univ)
    {t₀ : ℂ} (h0 : g t₀ = 0) :
    ∃ q : ℂ → ℂ, Continuous q ∧ ∀ s : ℂ, g s = (s - t₀) * q s := by
  let e₀ : Fin 1 → ℂ := fun _ ↦ 1
  have he₀ : e₀ ≠ 0 := fun h ↦ one_ne_zero (congrFun h 0)
  let G : (Fin 1 → ℂ) → ℂ := fun y ↦ g (y 0)
  have hG : AnalyticOnNhd ℂ G Set.univ := fun y _ ↦
    (hg (y 0) (mem_univ _)).comp_of_eq
      ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 1 ↦ ℂ) 0).analyticAt y) rfl
  have hvan : ∀ y : Fin 1 → ℂ, bilinPair e₀ y = t₀ → G y = 0 := fun y hy ↦ by
    have hy0 : y 0 = t₀ := by simpa [bilinPair_def, e₀] using hy
    change g (y 0) = 0
    rw [hy0, h0]
  let Q_fn := hypDiv e₀ t₀ G
  have hQ_cont : Continuous Q_fn :=
    continuous_iff_continuousAt.mpr fun y ↦
      (analyticOnNhd_hypDiv e₀ t₀ hG y (mem_univ y)).continuousAt
  refine ⟨fun s ↦ Q_fn (fun _ ↦ s), hQ_cont.comp (continuous_pi fun _ ↦ continuous_id),
    fun s ↦ ?_⟩
  have hmul := mul_hypDiv_eq_of_vanish he₀ t₀ hG hvan (fun _ ↦ s)
  have hbp : bilinPair e₀ (fun _ ↦ s) = s := by simp [bilinPair_def, e₀]
  rw [hbp] at hmul
  exact hmul.symm

private lemma eq_at_of_mul_sub_eq_of_continuous {f g : ℂ → ℂ} (hf : Continuous f)
    (hg : Continuous g) (t₀ : ℂ) (h : ∀ s : ℂ, (s - t₀) * f s = (s - t₀) * g s) :
    f t₀ = g t₀ := by
  let e₀ : Fin 1 → ℂ := fun _ ↦ 1
  have he₀ : e₀ ≠ 0 := fun hc ↦ one_ne_zero (congrFun hc 0)
  have hQ : affineLinearForm e₀ t₀ ≠ 0 := affineLinearForm_ne_zero he₀ t₀
  have hcont : Continuous fun y : Fin 1 → ℂ ↦ f (y 0) - g (y 0) :=
    (hf.comp (continuous_apply 0)).sub (hg.comp (continuous_apply 0))
  have hzero := eq_zero_of_eval_mul_eq_zero hQ hcont fun y ↦ by
    have hy : bilinPair e₀ y = y 0 := by simp [bilinPair_def, e₀]
    rw [eval_affineLinearForm, hy]
    linear_combination h (y 0)
  exact sub_eq_zero.mp (congrFun hzero (fun _ ↦ t₀))

private lemma continuous_sum_finset_complex {ι : Type} (u : Finset ι) (g : ι → ℂ → ℂ)
    (hg : ∀ i ∈ u, Continuous (g i)) : Continuous (fun s : ℂ ↦ ∑ i ∈ u, g i s) := by
  classical
  induction u using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a u ha ih =>
    have hfn : (fun s ↦ ∑ i ∈ insert a u, g i s) = fun s ↦ g a s + ∑ i ∈ u, g i s := by
      ext s; simp [Finset.sum_insert ha]
    rw [hfn]
    exact (hg a (Finset.mem_insert_self a u)).add
      (ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))

private lemma continuous_eval_poly_line {n : ℕ} (z α : Fin n → ℂ) (R : MvPolynomial (Fin n) ℂ) :
    Continuous fun s : ℂ ↦ MvPolynomial.eval (z + s • α) R := by
  have hpath : Continuous fun s : ℂ ↦ z + s • α :=
    continuous_const.add (continuous_id.smul continuous_const)
  induction R using MvPolynomial.induction_on with
  | C c =>
    have hfn : (fun s : ℂ ↦ MvPolynomial.eval (z + s • α) (MvPolynomial.C c)) = fun _ ↦ c := by
      ext s; simp
    rw [hfn]; exact continuous_const
  | add f g hf hg =>
    have hfn : (fun s : ℂ ↦ MvPolynomial.eval (z + s • α) (f + g)) =
        fun s ↦ MvPolynomial.eval (z + s • α) f + MvPolynomial.eval (z + s • α) g := by
      ext s; simp
    rw [hfn]; exact hf.add hg
  | mul_X f i hf =>
    have hfn : (fun s : ℂ ↦ MvPolynomial.eval (z + s • α) (f * MvPolynomial.X i)) =
        fun s ↦ MvPolynomial.eval (z + s • α) f * (z + s • α) i := by
      ext s; simp
    rw [hfn]; exact hf.mul ((continuous_apply i).comp hpath)

private lemma quasiInvariant_diff_along_orthoReflect {n : ℕ} {cfg : RootConfig n}
    {A : (Fin n → ℂ) → Finset ℕ} {p : (Fin n → ℂ) → ℂ}
    (hp : p ∈ quasiInvariantAnalyticSubring cfg.reducedPosRoots A)
    {α : Fin n → ℂ} (hα : α ∈ cfg.reducedPosRoots) (μ : Fin n → ℂ) (t : ℂ)
    (ht : MemSignedShifts (A α) (t + bilinPair μ (coroot ((2 : ℂ) • α))) ∨
      t + bilinPair μ (coroot ((2 : ℂ) • α)) = 0)
    {z : Fin n → ℂ} (hz : bilinPair α z = 0) :
    p (z + t • α + μ) - p (z - t • α + orthoReflect α μ) = 0 := by
  have hα_ni : bilinPair α α ≠ 0 :=
    cfg.nonisotropic α (cfg.posRoots_subset_roots (cfg.reducedPosRoots_subset_posRoots hα))
  let b := bilinPair μ (coroot ((2 : ℂ) • α))
  let δ := μ - b • α
  have hzδ : bilinPair α (z + δ) = 0 := by
    simp only [δ, b, bilinPair_add_right, bilinPair_sub_right, bilinPair_smul_right,
      bilinPair_coroot_two_smul, bilinPair_comm μ α, hz, zero_add]
    field_simp [hα_ni]; ring
  have hpos_vec : z + t • α + μ = (z + δ) + (t + b) • α := by
    ext i; simp only [δ, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
  have hneg_vec : z - t • α + orthoReflect α μ = (z + δ) - (t + b) • α := by
    ext i
    simp only [δ, b, orthoReflect_apply_eq, bilinPair_coroot_two_smul, bilinPair_comm μ α,
      Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    field_simp [hα_ni]; ring
  rw [hpos_vec, hneg_vec, sub_eq_zero]
  rcases ht with ⟨s, hs, h1 | h2⟩ | hzero
  · rw [h1]; exact hp.2 α hα s hs (z + δ) hzδ
  · rw [h2, neg_smul, sub_neg_eq_add, ← sub_eq_add_neg]
    exact (hp.2 α hα s hs (z + δ) hzδ).symm
  · rw [hzero, zero_smul, add_zero, sub_zero]

private lemma sum_reg_offAxiomatics_eq_zero {n : ℕ} {cfg : RootConfig n}
    {S : Finset (Fin n → ℂ)} {A : (Fin n → ℂ) → Finset ℕ} {a : (Fin n → ℂ) → RatFuncn n}
    (hD₂ : SatisfiesSingularityCond cfg S A a)
    {p : (Fin n → ℂ) → ℂ} (hp : p ∈ quasiInvariantAnalyticSubring cfg.reducedPosRoots A)
    {α : Fin n → ℂ} (hα : α ∈ cfg.reducedPosRoots) (hOff : SatisfiesOffAxiomatics S A a α)
    {t : ℕ} (ht : t ∈ A α) {Q₀ : MvPolynomial (Fin n) ℂ}
    (hQ₀_ndvd : ¬ (affineLinearForm α ((t : ℂ) * bilinPair α α) ∣ Q₀))
    {N₀ : (Fin n → ℂ) → MvPolynomial (Fin n) ℂ}
    (hN₀_clear : ∀ μ ∈ S, (α, (t : ℂ)) ∉ singularitySet cfg S A μ →
      a μ * algebraMap (MvPolynomial (Fin n) ℂ) (RatFuncn n) Q₀ =
        algebraMap (MvPolynomial (Fin n) ℂ) (RatFuncn n) (N₀ μ))
    {z : Fin n → ℂ} (hz : bilinPair α z = 0) :
    ∑ μ ∈ (by classical exact S.filter fun μ ↦ (α, (t : ℂ)) ∉ singularitySet cfg S A μ),
      MvPolynomial.eval (z + (t : ℂ) • α) (N₀ μ) *
        (p (z + (t : ℂ) • α + μ) - p (z - (t : ℂ) • α + orthoReflect α μ)) = 0 := by
  classical
  have hα_ni : bilinPair α α ≠ 0 :=
    cfg.nonisotropic α (cfg.posRoots_subset_roots (cfg.reducedPosRoots_subset_posRoots hα))
  have hα0 : α ≠ 0 := ne_zero_of_bilinPair_self_ne_zero hα_ni
  have hQ₀_ne : Q₀ ≠ 0 := fun h0 ↦ hQ₀_ndvd (h0 ▸ dvd_zero _)
  let a_t := (t : ℂ) * bilinPair α α
  have hzt : bilinPair α (z + (t : ℂ) • α) = a_t := by
    simp [a_t, bilinPair_add_right, bilinPair_smul_right, hz]
  let S_reg := S.filter fun μ ↦ (α, (t : ℂ)) ∉ singularitySet cfg S A μ
  let S_b := S_reg.filter fun μ ↦
    ¬ MemSignedShifts (A α) ((t : ℂ) + bilinPair μ (coroot ((2 : ℂ) • α))) ∧
    (t : ℂ) + bilinPair μ (coroot ((2 : ℂ) • α)) ≠ 0 ∧
    restrHyperplane α a_t (a μ) ≠ 0
  have hred : ∑ μ ∈ S_reg, MvPolynomial.eval (z + (t : ℂ) • α) (N₀ μ) *
        (p (z + (t : ℂ) • α + μ) - p (z - (t : ℂ) • α + orthoReflect α μ)) =
      ∑ μ ∈ S_b, MvPolynomial.eval (z + (t : ℂ) • α) (N₀ μ) *
        (p (z + (t : ℂ) • α + μ) - p (z - (t : ℂ) • α + orthoReflect α μ)) := by
    refine (Finset.sum_subset (Finset.filter_subset _ S_reg) fun μ hμ hnot ↦ ?_).symm
    obtain ⟨hμS, hμreg⟩ := Finset.mem_filter.mp hμ
    rw [Finset.mem_filter] at hnot
    by_cases hcond : ¬ MemSignedShifts (A α) ((t : ℂ) + bilinPair μ (coroot ((2 : ℂ) • α))) ∧
        (t : ℂ) + bilinPair μ (coroot ((2 : ℂ) • α)) ≠ 0
    · have hr0 : restrHyperplane α a_t (a μ) = 0 := by tauto
      have ha_eq : a μ = algebraMap _ _ (N₀ μ) / algebraMap _ _ Q₀ :=
        (eq_div_iff ((map_ne_zero_iff _
          (IsFractionRing.injective (MvPolynomial (Fin n) ℂ) (RatFuncn n))).mpr hQ₀_ne)).mpr
          (hN₀_clear μ hμS hμreg)
      rw [ha_eq, restrHyperplane_div_eq_zero_iff hα_ni a_t hQ₀_ndvd,
        affineLinearForm_dvd_iff_forall_eval_eq_zero hα0 a_t] at hr0
      simp [hr0 (z + (t : ℂ) • α) hzt]
    · have hor : MemSignedShifts (A α) ((t : ℂ) + bilinPair μ (coroot ((2 : ℂ) • α))) ∨
          (t : ℂ) + bilinPair μ (coroot ((2 : ℂ) • α)) = 0 := by tauto
      rw [quasiInvariant_diff_along_orthoReflect hp hα μ (t : ℂ) hor hz, mul_zero]
  rw [hred]
  have hinv : ∀ μ ∈ S_b, partnerShift α μ (t : ℂ) ∈ S_b ∧
      MvPolynomial.eval (z + (t : ℂ) • α) (N₀ (partnerShift α μ (t : ℂ))) =
        MvPolynomial.eval (z + (t : ℂ) • α) (N₀ μ) := by
    intro μ hμ
    obtain ⟨hμreg, hns, hne0, hrne0⟩ := Finset.mem_filter.mp hμ
    obtain ⟨hμS, hμnot⟩ := Finset.mem_filter.mp hμreg
    have hoff_μ := (satisfiesOffAxiomaticsAt_iff_of_singularityCond hD₂ hα hμS).mp
      (hOff μ hμS) t ht hns hne0
    obtain ⟨hlamS, hreq⟩ := hoff_μ.resolve_left hrne0
    have hlam_not : (α, (t : ℂ)) ∉ singularitySet cfg S A (partnerShift α μ (t : ℂ)) := by
      intro hm
      have hcor := (mem_singularitySet.mp hm).2.2
      rw [add_bilinPair_partnerShift_coroot_two_smul hα_ni, memSignedShifts_neg_iff] at hcor
      exact hns hcor
    have hns_lam : ¬ MemSignedShifts (A α)
        ((t : ℂ) + bilinPair (partnerShift α μ (t : ℂ)) (coroot ((2 : ℂ) • α))) := by
      rwa [add_bilinPair_partnerShift_coroot_two_smul hα_ni, memSignedShifts_neg_iff]
    have hne0_lam : (t : ℂ) + bilinPair (partnerShift α μ (t : ℂ)) (coroot ((2 : ℂ) • α)) ≠ 0 := by
      rw [add_bilinPair_partnerShift_coroot_two_smul hα_ni]
      exact neg_ne_zero.mpr hne0
    refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hlamS, hlam_not⟩, hns_lam, hne0_lam,
      by rwa [hreq]⟩, ?_⟩
    have ha_lam : a (partnerShift α μ (t : ℂ)) =
        algebraMap _ _ (N₀ (partnerShift α μ (t : ℂ))) / algebraMap _ _ Q₀ :=
      (eq_div_iff ((map_ne_zero_iff _
        (IsFractionRing.injective (MvPolynomial (Fin n) ℂ) (RatFuncn n))).mpr hQ₀_ne)).mpr
        (hN₀_clear _ hlamS hlam_not)
    have ha_μ : a μ = algebraMap _ _ (N₀ μ) / algebraMap _ _ Q₀ :=
      (eq_div_iff ((map_ne_zero_iff _
        (IsFractionRing.injective (MvPolynomial (Fin n) ℂ) (RatFuncn n))).mpr hQ₀_ne)).mpr
        (hN₀_clear μ hμS hμnot)
    have hdiff0 : restrHyperplane α a_t (a (partnerShift α μ (t : ℂ)) - a μ) = 0 := by
      rw [restrHyperplane_sub hα_ni a_t
        ((isRegularAtHyperplane_iff_notMem_singularitySet hD₂ hlamS hα _).mpr hlam_not)
        ((isRegularAtHyperplane_iff_notMem_singularitySet hD₂ hμS hα _).mpr hμnot), hreq,
        sub_self]
    have hsub_eq : a (partnerShift α μ (t : ℂ)) - a μ =
        algebraMap _ _ (N₀ (partnerShift α μ (t : ℂ)) - N₀ μ) / algebraMap _ _ Q₀ := by
      rw [ha_lam, ha_μ, map_sub, sub_div]
    rw [hsub_eq, restrHyperplane_div_eq_zero_iff hα_ni a_t hQ₀_ndvd,
      affineLinearForm_dvd_iff_forall_eval_eq_zero hα0 a_t] at hdiff0
    have hev := hdiff0 (z + (t : ℂ) • α) hzt
    rw [map_sub, sub_eq_zero] at hev
    exact hev
  have hbij : ∑ μ ∈ S_b, MvPolynomial.eval (z + (t : ℂ) • α) (N₀ μ) *
        (p (z + (t : ℂ) • α + μ) - p (z - (t : ℂ) • α + orthoReflect α μ)) =
      ∑ μ ∈ S_b, MvPolynomial.eval (z + (t : ℂ) • α) (N₀ (partnerShift α μ (t : ℂ))) *
        (p (z + (t : ℂ) • α + partnerShift α μ (t : ℂ)) -
          p (z - (t : ℂ) • α + orthoReflect α (partnerShift α μ (t : ℂ)))) :=
    Finset.sum_nbij' (fun μ ↦ partnerShift α μ (t : ℂ)) (fun μ ↦ partnerShift α μ (t : ℂ))
      (fun μ hμ ↦ (hinv μ hμ).1) (fun μ hμ ↦ (hinv μ hμ).1)
      (fun μ _ ↦ partnerShift_partnerShift hα_ni μ (t : ℂ))
      (fun μ _ ↦ partnerShift_partnerShift hα_ni μ (t : ℂ))
      (fun μ _ ↦ by rw [partnerShift_partnerShift hα_ni])
  apply mul_left_cancel₀ (two_ne_zero' ℂ)
  rw [mul_zero, two_mul]
  calc ∑ μ ∈ S_b, MvPolynomial.eval (z + (t : ℂ) • α) (N₀ μ) *
          (p (z + (t : ℂ) • α + μ) - p (z - (t : ℂ) • α + orthoReflect α μ)) +
        ∑ μ ∈ S_b, MvPolynomial.eval (z + (t : ℂ) • α) (N₀ μ) *
          (p (z + (t : ℂ) • α + μ) - p (z - (t : ℂ) • α + orthoReflect α μ))
      = ∑ μ ∈ S_b, MvPolynomial.eval (z + (t : ℂ) • α) (N₀ μ) *
          (p (z + (t : ℂ) • α + μ) - p (z - (t : ℂ) • α + orthoReflect α μ)) +
        ∑ μ ∈ S_b, MvPolynomial.eval (z + (t : ℂ) • α) (N₀ (partnerShift α μ (t : ℂ))) *
          (p (z + (t : ℂ) • α + partnerShift α μ (t : ℂ)) -
            p (z - (t : ℂ) • α + orthoReflect α (partnerShift α μ (t : ℂ)))) := by rw [← hbij]
    _ = 0 := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_eq_zero fun μ hμ ↦ ?_
        have heqN := (hinv μ hμ).2
        have hv1 : z + (t : ℂ) • α + partnerShift α μ (t : ℂ) =
            z - (t : ℂ) • α + orthoReflect α μ := by
          ext i
          simp only [partnerShift_def, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
          ring
        have hv2 : z - (t : ℂ) • α + orthoReflect α (partnerShift α μ (t : ℂ)) =
            z + (t : ℂ) • α + μ := by
          rw [partnerShift_def, orthoReflect_sub, orthoReflect_orthoReflect hα_ni,
            orthoReflect_smul, orthoReflect_self hα_ni, smul_neg, sub_neg_eq_add]
          ext i; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
        rw [heqN, hv1, hv2]; ring

/-- Hyperplane quasi-invariance of $Dp(z)$ along $\alpha \in R^r_+$ when `HasEntireApplication
(diffOp S a) p`, `SatisfiesResidueCondAt` for $\alpha$ ($c \neq 0$), and `SatisfiesOffAxiomatics`
for $\alpha$ hold. -/
theorem applyEntire_diffOp_shift_eq_of_offAxiomatics_of_entire {n : ℕ} {cfg : RootConfig n}
    {S : Finset (Fin n → ℂ)} (hS : IsWeylInvariantShifts cfg S)
    {A : (Fin n → ℂ) → Finset ℕ} {a : (Fin n → ℂ) → RatFuncn n}
    (hD₂ : SatisfiesSingularityCond cfg S A a) (hD₃ : SatisfiesSymmetryCond cfg S a)
    {p : (Fin n → ℂ) → ℂ} (hp : p ∈ quasiInvariantAnalyticSubring cfg.reducedPosRoots A)
    (hEnt : HasEntireApplication (diffOp S a) p)
    {α : Fin n → ℂ} (hα : α ∈ cfg.reducedPosRoots)
    (hRes : ∀ c : ℂ, c ≠ 0 → SatisfiesResidueCondAt cfg S A a α c)
    (hOff : SatisfiesOffAxiomatics S A a α)
    {t : ℕ} (ht : t ∈ A α) {z₀ : Fin n → ℂ} (hz₀ : bilinPair α z₀ = 0) :
    applyEntire (diffOp S a) p (z₀ + (t : ℂ) • α) =
      applyEntire (diffOp S a) p (z₀ - (t : ℂ) • α) := by
  classical
  by_cases ht0 : (t : ℂ) = 0
  · simp [ht0]
  have hα_ni : bilinPair α α ≠ 0 :=
    cfg.nonisotropic α (cfg.posRoots_subset_roots (cfg.reducedPosRoots_subset_posRoots hα))
  have hα0 : α ≠ 0 := ne_zero_of_bilinPair_self_ne_zero hα_ni
  let a_t : ℂ := (t : ℂ) * bilinPair α α
  let L : MvPolynomial (Fin n) ℂ := affineLinearForm α a_t
  obtain ⟨Q₀, M₀, hQ₀_ndvd, hM₀⟩ := exists_clear_at_hyperplane hD₂ hα (t : ℂ)
  have hQ₀_ne : Q₀ ≠ 0 := fun h0 ↦ hQ₀_ndvd (h0 ▸ dvd_zero L)
  have hLQ₀_ne : L * Q₀ ≠ 0 := mul_ne_zero (affineLinearForm_ne_zero hα0 a_t) hQ₀_ne
  let Dp := applyEntire (diffOp S a) p
  have hDp_spec := (isEntireExtension_iff _ _ _).mp (applyEntire_spec hEnt)
  have hp_anal : AnalyticOnNhd ℂ p Set.univ := hp.1
  have hp_cont : Continuous p :=
    continuous_iff_continuousAt.mpr fun w ↦ (hp_anal w (mem_univ w)).continuousAt
  have hDp_cont : Continuous Dp :=
    continuous_iff_continuousAt.mpr fun w ↦ (hDp_spec.1 w (mem_univ w)).continuousAt
  -- Step 1: Cleared evaluation identities for `Dp w` and reflected `Dp w`.
  have heval_pos : ∀ w : Fin n → ℂ,
      MvPolynomial.eval w (L * Q₀) * Dp w =
        ∑ μ ∈ S, MvPolynomial.eval w (M₀ μ) * (p (w + μ) - p w) := by
    obtain ⟨hclear_op, hsum_op⟩ := diffOp_clear_eval_sum hS.1 hM₀
    intro w
    rw [hDp_spec.2 (L * Q₀) _ hLQ₀_ne hclear_op w, hsum_op p w]
  let s_α := orthoReflectEquiv α hα_ni
  have hs_mem : s_α ∈ weylGroup cfg := orthoReflectEquiv_mem_weylGroup_of_mem_reducedPosRoots hα
  have heval_neg : ∀ w : Fin n → ℂ,
      MvPolynomial.eval (s_α w) (L * Q₀) * Dp w =
        ∑ μ ∈ S, MvPolynomial.eval (s_α w) (M₀ μ) * (p (w + s_α μ) - p w) := by
    let Q_s := polyMapLinearEquiv s_α (L * Q₀)
    have hQ_s_ne : Q_s ≠ 0 := (map_ne_zero_iff _ (polyMapLinearEquiv s_α).injective).mpr hLQ₀_ne
    let M_s : (Fin n → ℂ) → MvPolynomial (Fin n) ℂ := fun μ ↦ polyMapLinearEquiv s_α (M₀ (s_α μ))
    have hM_s : ∀ μ ∈ S,
        a μ * algebraMap (MvPolynomial (Fin n) ℂ) (RatFuncn n) Q_s =
          algebraMap (MvPolynomial (Fin n) ℂ) (RatFuncn n) (M_s μ) := fun μ hμ ↦ by
      have hμ' : s_α μ ∈ S := hS.2 s_α hs_mem μ hμ
      have himg := congrArg (ratMapLinearEquiv s_α) (hM₀ (s_α μ) hμ')
      rw [map_mul, hD₃ s_α hs_mem (s_α μ) hμ', ratMapLinearEquiv_algebraMap,
        ratMapLinearEquiv_algebraMap] at himg
      have hss : s_α (s_α μ) = μ := orthoReflect_orthoReflect hα_ni μ
      rwa [hss] at himg
    obtain ⟨hclear_s, hsum_s⟩ := diffOp_clear_eval_sum hS.1 hM_s
    intro w
    have hev := hDp_spec.2 Q_s _ hQ_s_ne hclear_s w
    have hsym_w : s_α.symm w = s_α w := rfl
    rw [eval_polyMapLinearEquiv, hsym_w, hsum_s p w] at hev
    rw [hev]
    refine Finset.sum_nbij' (fun μ ↦ s_α μ) (fun μ ↦ s_α μ)
      (fun μ hμ ↦ hS.2 s_α hs_mem μ hμ) (fun μ hμ ↦ hS.2 s_α hs_mem μ hμ)
      (fun μ _ ↦ orthoReflect_orthoReflect hα_ni μ)
      (fun μ _ ↦ orthoReflect_orthoReflect hα_ni μ) fun μ _ ↦ ?_
    simp only [M_s, eval_polyMapLinearEquiv, hsym_w]
    rw [orthoReflectEquiv_apply, orthoReflectEquiv_apply, orthoReflectEquiv_apply,
      orthoReflect_orthoReflect hα_ni]
  -- Step 2: Show `eval (z + t • α) Q₀ * (Dp (z + t • α) - Dp (z - t • α)) = 0` for `⟨α, z⟩ = 0`.
  have hvan_Q₀ : ∀ z : Fin n → ℂ, bilinPair α z = 0 →
      MvPolynomial.eval z (MvPolynomial.taylor ((t : ℂ) • α) Q₀) *
        (Dp (z + (t : ℂ) • α) - Dp (z - (t : ℂ) • α)) = 0 := by
    intro z hz
    have hzt : bilinPair α (z + (t : ℂ) • α) = a_t := by
      simp [a_t, bilinPair_add_right, bilinPair_smul_right, hz]
    have hmaster : ∀ s : ℂ,
        (s - (t : ℂ)) *
          (bilinPair α α * MvPolynomial.eval (z + s • α) Q₀ *
            (Dp (z + s • α) - Dp (z - s • α))) =
          ∑ μ ∈ S, MvPolynomial.eval (z + s • α) (M₀ μ) *
            ((p (z + s • α + μ) - p (z - s • α + orthoReflect α μ)) -
              (p (z + s • α) - p (z - s • α))) := by
      intro s
      have hs_neg : s_α (z - s • α) = z + s • α := by
        rw [orthoReflectEquiv_apply, orthoReflect_sub, orthoReflect_of_bilinPair_eq_zero hz,
          orthoReflect_smul, orthoReflect_self hα_ni, smul_neg, sub_neg_eq_add]
      have hpos_s := heval_pos (z + s • α)
      have hneg_s := heval_neg (z - s • α)
      rw [hs_neg] at hneg_s
      have hL_eval : MvPolynomial.eval (z + s • α) L = (s - (t : ℂ)) * bilinPair α α := by
        simp only [L, a_t, eval_affineLinearForm, bilinPair_add_right, bilinPair_smul_right, hz,
          zero_add]
        ring
      have hlhs : (s - (t : ℂ)) *
          (bilinPair α α * MvPolynomial.eval (z + s • α) Q₀ *
            (Dp (z + s • α) - Dp (z - s • α))) =
          MvPolynomial.eval (z + s • α) (L * Q₀) * Dp (z + s • α) -
            MvPolynomial.eval (z + s • α) (L * Q₀) * Dp (z - s • α) := by
        rw [map_mul, hL_eval]; ring
      rw [hlhs, hpos_s, hneg_s, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun μ _ ↦ ?_
      rw [orthoReflectEquiv_apply]; ring
    obtain ⟨r_fn, hr_cont, hr_eq⟩ := exists_entire_oneDim_div
      (g := fun s ↦ p (z + s • α) - p (z - s • α))
      (fun s₀ _ ↦ by
        have hlin_pos : AnalyticAt ℂ (fun s : ℂ ↦ z + s • α) s₀ :=
          analyticAt_const.add (analyticAt_id.smul analyticAt_const)
        have hlin_neg : AnalyticAt ℂ (fun s : ℂ ↦ z - s • α) s₀ :=
          analyticAt_const.sub (analyticAt_id.smul analyticAt_const)
        exact ((hp_anal _ (mem_univ _)).comp hlin_pos).sub ((hp_anal _ (mem_univ _)).comp hlin_neg))
      (sub_eq_zero.mpr (hp.2 α hα t ht z hz))
    let S_reg := S.filter fun μ ↦ (α, (t : ℂ)) ∉ singularitySet cfg S A μ
    let S_sing := S.filter fun μ ↦ (α, (t : ℂ)) ∈ singularitySet cfg S A μ
    have hL_dvd_M₀ : ∀ μ ∈ S_reg, ∃ N : MvPolynomial (Fin n) ℂ, M₀ μ = L * N := fun μ hμ ↦ by
      obtain ⟨hμS, hnot⟩ := Finset.mem_filter.mp hμ
      have hreg := (isRegularAtHyperplane_iff_notMem_singularitySet hD₂ hμS hα (t : ℂ)).mpr hnot
      have ha_eq : a μ = algebraMap _ _ (M₀ μ) / algebraMap _ _ (L * Q₀) :=
        (eq_div_iff ((map_ne_zero_iff _
          (IsFractionRing.injective (MvPolynomial (Fin n) ℂ) (RatFuncn n))).mpr hLQ₀_ne)).mpr
          (hM₀ μ hμS)
      rw [ha_eq] at hreg
      exact (isRegularAtHyperplane_div_mul_iff hα0 a_t hQ₀_ndvd).mp hreg
    let N₀ : (Fin n → ℂ) → MvPolynomial (Fin n) ℂ := fun μ ↦
      if hμ : μ ∈ S_reg then Classical.choose (hL_dvd_M₀ μ hμ) else 0
    have hN₀_eq : ∀ μ ∈ S_reg, M₀ μ = L * N₀ μ := fun μ hμ ↦ by
      simp only [N₀, hμ, ↓reduceDIte]
      exact Classical.choose_spec (hL_dvd_M₀ μ hμ)
    have hN₀_clear : ∀ μ ∈ S, (α, (t : ℂ)) ∉ singularitySet cfg S A μ →
        a μ * algebraMap (MvPolynomial (Fin n) ℂ) (RatFuncn n) Q₀ =
          algebraMap (MvPolynomial (Fin n) ℂ) (RatFuncn n) (N₀ μ) := fun μ hμS hnot ↦ by
      have hL_ne : algebraMap (MvPolynomial (Fin n) ℂ) (RatFuncn n) L ≠ 0 :=
        (map_ne_zero_iff _
          (IsFractionRing.injective (MvPolynomial (Fin n) ℂ) (RatFuncn n))).mpr
          (affineLinearForm_ne_zero hα0 a_t)
      apply mul_left_cancel₀ hL_ne
      have h1 := hM₀ μ hμS
      rw [hN₀_eq μ (Finset.mem_filter.mpr ⟨hμS, hnot⟩), map_mul, map_mul] at h1
      rw [← h1]; ring
    have hq_div : ∀ μ ∈ S_sing, ∃ q : ℂ → ℂ, Continuous q ∧ ∀ s : ℂ,
        p (z + s • α + μ) - p (z - s • α + orthoReflect α μ) = (s - (t : ℂ)) * q s := by
      intro μ hμ
      obtain ⟨_, hmem⟩ := Finset.mem_filter.mp hμ
      refine exists_entire_oneDim_div
        (g := fun s ↦ p (z + s • α + μ) - p (z - s • α + orthoReflect α μ))
        (fun s₀ _ ↦ ?_)
        (quasiInvariant_diff_along_orthoReflect hp hα μ (t : ℂ)
          (Or.inl (mem_singularitySet.mp hmem).2.2) hz)
      have h1 : AnalyticAt ℂ (fun s : ℂ ↦ z + s • α + μ) s₀ :=
        (analyticAt_const.add (analyticAt_id.smul analyticAt_const)).add analyticAt_const
      have h2 : AnalyticAt ℂ (fun s : ℂ ↦ z - s • α + orthoReflect α μ) s₀ :=
        (analyticAt_const.sub (analyticAt_id.smul analyticAt_const)).add analyticAt_const
      exact ((hp_anal _ (mem_univ _)).comp h1).sub ((hp_anal _ (mem_univ _)).comp h2)
    let q_fn : (Fin n → ℂ) → ℂ → ℂ := fun μ ↦
      if hμ : μ ∈ S_sing then Classical.choose (hq_div μ hμ) else 0
    have hq_cont : ∀ μ ∈ S_sing, Continuous (q_fn μ) := fun μ hμ ↦ by
      simp only [q_fn, hμ, ↓reduceDIte]
      exact (Classical.choose_spec (hq_div μ hμ)).1
    have hq_eq : ∀ μ ∈ S_sing, ∀ s : ℂ,
        p (z + s • α + μ) - p (z - s • α + orthoReflect α μ) = (s - (t : ℂ)) * q_fn μ s :=
      fun μ hμ s ↦ by
        simp only [q_fn, hμ, ↓reduceDIte]
        exact (Classical.choose_spec (hq_div μ hμ)).2 s
    let lhs_fn : ℂ → ℂ := fun s ↦
      bilinPair α α * MvPolynomial.eval (z + s • α) Q₀ * (Dp (z + s • α) - Dp (z - s • α))
    let rhs_reg_fn : ℂ → ℂ := fun s ↦
      ∑ μ ∈ S_reg, bilinPair α α * MvPolynomial.eval (z + s • α) (N₀ μ) *
        ((p (z + s • α + μ) - p (z - s • α + orthoReflect α μ)) -
          (p (z + s • α) - p (z - s • α)))
    let rhs_sing_fn : ℂ → ℂ := fun s ↦
      ∑ μ ∈ S_sing, MvPolynomial.eval (z + s • α) (M₀ μ) * (q_fn μ s - r_fn s)
    have hpath_pos : Continuous fun s : ℂ ↦ z + s • α :=
      continuous_const.add (continuous_id.smul continuous_const)
    have hpath_neg : Continuous fun s : ℂ ↦ z - s • α :=
      continuous_const.sub (continuous_id.smul continuous_const)
    have hlhs_cont : Continuous lhs_fn :=
      (continuous_const.mul (continuous_eval_poly_line z α Q₀)).mul
        ((hDp_cont.comp hpath_pos).sub (hDp_cont.comp hpath_neg))
    have hrhs_cont : Continuous fun s ↦ rhs_reg_fn s + rhs_sing_fn s := by
      refine (continuous_sum_finset_complex S_reg _ fun μ _ ↦ ?_).add
        (continuous_sum_finset_complex S_sing _ fun μ hμ ↦ ?_)
      · exact (continuous_const.mul (continuous_eval_poly_line z α (N₀ μ))).mul
          (((hp_cont.comp (hpath_pos.add continuous_const)).sub
            (hp_cont.comp (hpath_neg.add continuous_const))).sub
            ((hp_cont.comp hpath_pos).sub (hp_cont.comp hpath_neg)))
      · exact (continuous_eval_poly_line z α (M₀ μ)).mul ((hq_cont μ hμ).sub hr_cont)
    have hfactored : ∀ s : ℂ, (s - (t : ℂ)) * lhs_fn s =
        (s - (t : ℂ)) * (rhs_reg_fn s + rhs_sing_fn s) := by
      intro s
      rw [hmaster s]
      have hsplit_S : S = S_sing ∪ S_reg := by
        ext μ; simp only [S_sing, S_reg, Finset.mem_union, Finset.mem_filter]; tauto
      have hdisj : Disjoint S_sing S_reg := by
        rw [Finset.disjoint_left]
        intro μ h1 h2
        exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
      dsimp only [rhs_reg_fn, rhs_sing_fn]
      rw [mul_add]
      conv_lhs => rw [hsplit_S, Finset.sum_union hdisj, add_comm]
      congr 1
      · rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun μ hμ ↦ ?_
        have hL_eval : MvPolynomial.eval (z + s • α) L = (s - (t : ℂ)) * bilinPair α α := by
          simp only [L, a_t, eval_affineLinearForm, bilinPair_add_right, bilinPair_smul_right, hz,
            zero_add]
          ring
        rw [hN₀_eq μ hμ, map_mul, hL_eval]; ring
      · rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun μ hμ ↦ ?_
        rw [hq_eq μ hμ s, hr_eq s]; ring
    have hat_t := eq_at_of_mul_sub_eq_of_continuous hlhs_cont hrhs_cont (t : ℂ) hfactored
    -- Evaluate `rhs_reg_fn t = 0`:
    have hreg_zero : rhs_reg_fn (t : ℂ) = 0 := by
      dsimp only [rhs_reg_fn]
      have h1 : ∀ μ ∈ S_reg,
          bilinPair α α * MvPolynomial.eval (z + (t : ℂ) • α) (N₀ μ) *
            ((p (z + (t : ℂ) • α + μ) - p (z - (t : ℂ) • α + orthoReflect α μ)) -
              (p (z + (t : ℂ) • α) - p (z - (t : ℂ) • α))) =
          bilinPair α α * (MvPolynomial.eval (z + (t : ℂ) • α) (N₀ μ) *
            (p (z + (t : ℂ) • α + μ) - p (z - (t : ℂ) • α + orthoReflect α μ))) := fun μ _ ↦ by
        rw [hp.2 α hα t ht z hz, sub_self, sub_zero]; ring
      rw [Finset.sum_congr rfl h1, ← Finset.mul_sum,
        sum_reg_offAxiomatics_eq_zero hD₂ hp hα hOff ht hQ₀_ndvd hN₀_clear hz, mul_zero]
    -- Evaluate `rhs_sing_fn t = 0`:
    have hsing_zero : rhs_sing_fn (t : ℂ) = 0 := by
      dsimp only [rhs_sing_fn]
      let S_sing_nz := S_sing.filter fun μ ↦ partnerShift α μ (t : ℂ) ≠ 0
      -- For `λ = 0`, `q_fn μ (t) = r_fn (t)` so the term vanishes:
      have hred_sing : ∑ μ ∈ S_sing, MvPolynomial.eval (z + (t : ℂ) • α) (M₀ μ) *
            (q_fn μ (t : ℂ) - r_fn (t : ℂ)) =
          ∑ μ ∈ S_sing_nz, MvPolynomial.eval (z + (t : ℂ) • α) (M₀ μ) *
            (q_fn μ (t : ℂ) - r_fn (t : ℂ)) := by
        refine (Finset.sum_subset (Finset.filter_subset _ S_sing) fun μ hμ hnot ↦ ?_).symm
        rw [Finset.mem_filter] at hnot
        have hlam0 : partnerShift α μ (t : ℂ) = 0 := by tauto
        have hμ_eq : μ = (-(2 * (t : ℂ))) • α := by
          have h0 := congrArg (orthoReflect α) hlam0
          rw [partnerShift_def, orthoReflect_sub, orthoReflect_orthoReflect hα_ni,
            orthoReflect_smul, orthoReflect_self hα_ni, orthoReflect_def, bilinPair_zero_left,
            zero_smul, sub_zero] at h0
          ext i
          have hi := congrFun h0 i
          simp only [Pi.sub_apply, Pi.smul_apply, Pi.neg_apply, Pi.zero_apply, smul_eq_mul] at hi ⊢
          linear_combination hi
        have hq_refl : ∀ s : ℂ, (s - (t : ℂ)) * q_fn μ s =
            (s - (t : ℂ)) * r_fn (2 * (t : ℂ) - s) := fun s ↦ by
          rw [← hq_eq μ hμ s]
          have h2 : (2 * (t : ℂ) - s - (t : ℂ)) * r_fn (2 * (t : ℂ) - s) =
              p (z + (2 * (t : ℂ) - s) • α) - p (z - (2 * (t : ℂ) - s) • α) :=
            (hr_eq (2 * (t : ℂ) - s)).symm
          have hv1 : z + s • α + μ = z - (2 * (t : ℂ) - s) • α := by
            rw [hμ_eq]; ext i; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
            ring
          have hv2 : z - s • α + orthoReflect α μ = z + (2 * (t : ℂ) - s) • α := by
            rw [hμ_eq, orthoReflect_smul, orthoReflect_self hα_ni]
            ext i; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul]
            ring
          rw [hv1, hv2]
          calc p (z - (2 * (t : ℂ) - s) • α) - p (z + (2 * (t : ℂ) - s) • α)
              = -(p (z + (2 * (t : ℂ) - s) • α) - p (z - (2 * (t : ℂ) - s) • α)) := by ring
            _ = -((2 * (t : ℂ) - s - (t : ℂ)) * r_fn (2 * (t : ℂ) - s)) := by rw [← h2]
            _ = (s - (t : ℂ)) * r_fn (2 * (t : ℂ) - s) := by ring
        have hq_eq_r : q_fn μ (t : ℂ) = r_fn (t : ℂ) := by
          have h := eq_at_of_mul_sub_eq_of_continuous (hq_cont μ hμ)
            (hr_cont.comp (continuous_const.sub continuous_id)) (t : ℂ) hq_refl
          dsimp only [Function.comp_apply, Pi.sub_apply, id_eq] at h
          have h2t : 2 * (t : ℂ) - (t : ℂ) = (t : ℂ) := by ring
          rwa [h2t] at h
        rw [hq_eq_r, sub_self, mul_zero]
      rw [hred_sing]
      -- Pair `μ` with `λ = partnerShift α μ t ≠ 0` inside `S_sing_nz`:
      have hinv : ∀ μ ∈ S_sing_nz, partnerShift α μ (t : ℂ) ∈ S_sing_nz := fun μ hμ ↦ by
        obtain ⟨hμsing, hlam0⟩ := Finset.mem_filter.mp hμ
        obtain ⟨hμS, hmem⟩ := Finset.mem_filter.mp hμsing
        have hlamS : partnerShift α μ (t : ℂ) ∈ S :=
          ((mem_singularitySet.mp hmem).2.1).resolve_left hlam0
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hlamS,
          (mem_singularitySet_partnerShift_iff hμS hlamS).mpr hmem⟩, ?_⟩
        rw [partnerShift_partnerShift hα_ni]
        exact fun h0 ↦ hS.1 (h0 ▸ hμS)
      have hq_partner : ∀ μ ∈ S_sing_nz, q_fn (partnerShift α μ (t : ℂ)) (t : ℂ) = q_fn μ (t : ℂ) :=
        fun μ hμ ↦ by
          have hμ_s : μ ∈ S_sing := (Finset.mem_filter.mp hμ).1
          have hlam_s : partnerShift α μ (t : ℂ) ∈ S_sing := (Finset.mem_filter.mp (hinv μ hμ)).1
          have hrel : ∀ s : ℂ, (s - (t : ℂ)) * q_fn (partnerShift α μ (t : ℂ)) s =
              (s - (t : ℂ)) * q_fn μ (2 * (t : ℂ) - s) := fun s ↦ by
            rw [← hq_eq _ hlam_s s]
            have h2 := (hq_eq μ hμ_s (2 * (t : ℂ) - s)).symm
            have hv1 : z + s • α + partnerShift α μ (t : ℂ) =
                z - (2 * (t : ℂ) - s) • α + orthoReflect α μ := by
              rw [partnerShift_def]
              ext i; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
            have hv2 : z - s • α + orthoReflect α (partnerShift α μ (t : ℂ)) =
                z + (2 * (t : ℂ) - s) • α + μ := by
              rw [partnerShift_def, orthoReflect_sub, orthoReflect_orthoReflect hα_ni,
                orthoReflect_smul, orthoReflect_self hα_ni, smul_neg, sub_neg_eq_add]
              ext i; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
            rw [hv1, hv2]
            calc p (z - (2 * (t : ℂ) - s) • α + orthoReflect α μ) -
                  p (z + (2 * (t : ℂ) - s) • α + μ)
                = -(p (z + (2 * (t : ℂ) - s) • α + μ) -
                    p (z - (2 * (t : ℂ) - s) • α + orthoReflect α μ)) := by ring
              _ = -((2 * (t : ℂ) - s - (t : ℂ)) * q_fn μ (2 * (t : ℂ) - s)) := by rw [← h2]
              _ = (s - (t : ℂ)) * q_fn μ (2 * (t : ℂ) - s) := by ring
          have h := eq_at_of_mul_sub_eq_of_continuous (hq_cont _ hlam_s)
            ((hq_cont μ hμ_s).comp (continuous_const.sub continuous_id)) (t : ℂ) hrel
          dsimp only [Function.comp_apply, Pi.sub_apply, id_eq] at h
          have h2t : 2 * (t : ℂ) - (t : ℂ) = (t : ℂ) := by ring
          rwa [h2t] at h
      have hbij : ∑ μ ∈ S_sing_nz, MvPolynomial.eval (z + (t : ℂ) • α) (M₀ μ) *
            (q_fn μ (t : ℂ) - r_fn (t : ℂ)) =
          ∑ μ ∈ S_sing_nz, MvPolynomial.eval (z + (t : ℂ) • α) (M₀ (partnerShift α μ (t : ℂ))) *
            (q_fn (partnerShift α μ (t : ℂ)) (t : ℂ) - r_fn (t : ℂ)) :=
        Finset.sum_nbij' (fun μ ↦ partnerShift α μ (t : ℂ)) (fun μ ↦ partnerShift α μ (t : ℂ))
          hinv hinv (fun μ _ ↦ partnerShift_partnerShift hα_ni μ (t : ℂ))
          (fun μ _ ↦ partnerShift_partnerShift hα_ni μ (t : ℂ))
          (fun μ _ ↦ by rw [partnerShift_partnerShift hα_ni])
      apply mul_left_cancel₀ (two_ne_zero' ℂ)
      rw [mul_zero, two_mul]
      calc ∑ μ ∈ S_sing_nz, MvPolynomial.eval (z + (t : ℂ) • α) (M₀ μ) *
              (q_fn μ (t : ℂ) - r_fn (t : ℂ)) +
            ∑ μ ∈ S_sing_nz, MvPolynomial.eval (z + (t : ℂ) • α) (M₀ μ) *
              (q_fn μ (t : ℂ) - r_fn (t : ℂ))
          = ∑ μ ∈ S_sing_nz, MvPolynomial.eval (z + (t : ℂ) • α) (M₀ μ) *
              (q_fn μ (t : ℂ) - r_fn (t : ℂ)) +
            ∑ μ ∈ S_sing_nz,
              MvPolynomial.eval (z + (t : ℂ) • α) (M₀ (partnerShift α μ (t : ℂ))) *
                (q_fn (partnerShift α μ (t : ℂ)) (t : ℂ) - r_fn (t : ℂ)) := by rw [← hbij]
        _ = 0 := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_eq_zero fun μ hμ ↦ ?_
            obtain ⟨hμsing, hlam0⟩ := Finset.mem_filter.mp hμ
            obtain ⟨hμS, hmem⟩ := Finset.mem_filter.mp hμsing
            have hlamS : partnerShift α μ (t : ℂ) ∈ S :=
              ((mem_singularitySet.mp hmem).2.1).resolve_left hlam0
            have hclear_add : (a μ + a (partnerShift α μ (t : ℂ))) *
                algebraMap (MvPolynomial (Fin n) ℂ) (RatFuncn n) (L * Q₀) =
                algebraMap (MvPolynomial (Fin n) ℂ) (RatFuncn n)
                  (M₀ μ + M₀ (partnerShift α μ (t : ℂ))) := by
              rw [add_mul, hM₀ μ hμS, hM₀ _ hlamS, map_add]
            have hev0 := (hyperplaneResidue_eq_zero_iff_forall_eval_eq_zero hα_ni a_t hQ₀_ndvd
              hclear_add).mp (hRes (t : ℂ) ht0 μ hμS hmem hlam0) (z + (t : ℂ) • α) hzt
            rw [map_add] at hev0
            rw [hq_partner μ hμ]
            linear_combination (q_fn μ (t : ℂ) - r_fn (t : ℂ)) * hev0
    rw [hreg_zero, hsing_zero, add_zero] at hat_t
    dsimp only [lhs_fn] at hat_t
    rw [MvPolynomial.eval_taylor]
    apply mul_left_cancel₀ hα_ni
    rw [mul_zero, ← mul_assoc]
    exact hat_t
  -- Step 3: Cancel `eval z (taylor (t • α) Q₀)` on the hyperplane `bilinPair α z = 0`.
  have hQ₀_shift_ndvd : ¬ (affineLinearForm α 0 ∣ MvPolynomial.taylor ((t : ℂ) • α) Q₀) := by
    rw [← hyperplaneProjPoly_eq_zero_iff hα_ni 0, hyperplaneProjPoly_zero_taylor_smul hα_ni,
      hyperplaneProjPoly_eq_zero_iff hα_ni]
    exact hQ₀_ndvd
  have hdiff_cont : Continuous fun z : Fin n → ℂ ↦ Dp (z + (t : ℂ) • α) - Dp (z - (t : ℂ) • α) :=
    (hDp_cont.comp (continuous_id.add continuous_const)).sub
      (hDp_cont.comp (continuous_id.sub continuous_const))
  exact sub_eq_zero.mp (eq_zero_on_hyperplane_of_eval_mul_eq_zero hα0 0 hQ₀_shift_ndvd hdiff_cont
    hvan_Q₀ z₀ hz₀)

/-- Hyperplane quasi-invariance of $Dp(z)$ along $\alpha \in R^r_+$ from $(D_2)$, $(D_3)$,
global residue cancellation across $R^r_+$, and `SatisfiesOffAxiomatics` for $\alpha$. -/
theorem applyEntire_diffOp_shift_eq_of_offAxiomatics {n : ℕ} {cfg : RootConfig n}
    {S : Finset (Fin n → ℂ)} (hS : IsWeylInvariantShifts cfg S)
    {A : (Fin n → ℂ) → Finset ℕ} {a : (Fin n → ℂ) → RatFuncn n}
    (hD₂ : SatisfiesSingularityCond cfg S A a) (hD₃ : SatisfiesSymmetryCond cfg S a)
    (hRes : ∀ β ∈ cfg.reducedPosRoots, ∀ c : ℂ, c ≠ 0 → SatisfiesResidueCondAt cfg S A a β c)
    {α : Fin n → ℂ} (hα : α ∈ cfg.reducedPosRoots)
    (hOff : SatisfiesOffAxiomatics S A a α)
    {p : (Fin n → ℂ) → ℂ} (hp : p ∈ quasiInvariantAnalyticSubring cfg.reducedPosRoots A)
    {t : ℕ} (ht : t ∈ A α) {z : Fin n → ℂ} (hz : bilinPair α z = 0) :
    applyEntire (diffOp S a) p (z + (t : ℂ) • α) =
      applyEntire (diffOp S a) p (z - (t : ℂ) • α) :=
  applyEntire_diffOp_shift_eq_of_offAxiomatics_of_entire hS hD₂ hD₃ hp
    (hasEntireApplication_diffOp_of_residueCond hS.1 hD₂ hD₃ hRes hp)
    hα (hRes α hα) hOff ht hz

/-- Preservation of the quasi-invariant analytic ring $\mathcal{R}^a$ under `diffOp S a`
when $(D_2)$, $(D_3)$, residue cancellation, and off-axiomatics hold for all $\alpha \in R^r_+$. -/
theorem applyEntire_diffOp_mem_quasiInvariantAnalyticSubring {n : ℕ} {cfg : RootConfig n}
    {S : Finset (Fin n → ℂ)} (hS : IsWeylInvariantShifts cfg S)
    {A : (Fin n → ℂ) → Finset ℕ} {a : (Fin n → ℂ) → RatFuncn n}
    (hD₂ : SatisfiesSingularityCond cfg S A a) (hD₃ : SatisfiesSymmetryCond cfg S a)
    (hRes : ∀ α ∈ cfg.reducedPosRoots, ∀ c : ℂ, c ≠ 0 → SatisfiesResidueCondAt cfg S A a α c)
    (hOff : ∀ α ∈ cfg.reducedPosRoots, SatisfiesOffAxiomatics S A a α)
    {p : (Fin n → ℂ) → ℂ} (hp : p ∈ quasiInvariantAnalyticSubring cfg.reducedPosRoots A) :
    HasEntireApplication (diffOp S a) p ∧
      applyEntire (diffOp S a) p ∈ quasiInvariantAnalyticSubring cfg.reducedPosRoots A := by
  have hEnt := hasEntireApplication_diffOp_of_residueCond hS.1 hD₂ hD₃ hRes hp
  refine ⟨hEnt, ((isEntireExtension_iff _ _ _).mp (applyEntire_spec hEnt)).1,
    fun α hα t ht z hz ↦ ?_⟩
  exact applyEntire_diffOp_shift_eq_of_offAxiomatics_of_entire hS hD₂ hD₃ hp hEnt hα
    (hRes α hα) (hOff α hα) ht hz

end RingPreservation

/-! ### 2. Weyl-Group Reduction of Residue and Off-Axiomatics Conditions -/

section SymmetryReduction

/-- Signed $W$-equivariance of `hyperplaneResidue` under $(D_3)$: for $w \in W$,
$\mathrm{res}_{\langle |w\alpha|, z \rangle = \mathrm{sgn}(w\alpha) c |w\alpha|^2}(a_{w\tau} +
a_{w\lambda}) = \mathrm{sgn}(w\alpha) \cdot w(\mathrm{res}_{\langle \alpha, z \rangle =
c\alpha^2}(a_\tau + a_\lambda))$. -/
theorem hyperplaneResidue_add_weylGroup {n : ℕ} {cfg : RootConfig n} {S : Finset (Fin n → ℂ)}
    {a : (Fin n → ℂ) → RatFuncn n} (hD₃ : SatisfiesSymmetryCond cfg S a)
    {w : (Fin n → ℂ) ≃ₗ[ℂ] (Fin n → ℂ)} (hw : w ∈ weylGroup cfg)
    (α : Fin n → ℂ) (c : ℂ) {τ lam : Fin n → ℂ} (hτ : τ ∈ S) (hlam : lam ∈ S) :
    hyperplaneResidue (absRoot cfg (w α))
        (rootSign cfg (w α) * c * bilinPair (absRoot cfg (w α)) (absRoot cfg (w α)))
        (a (w τ) + a (w lam)) =
      algebraMap ℂ (RatFuncn n) (rootSign cfg (w α)) *
        ratMapLinearEquiv w (hyperplaneResidue α (c * bilinPair α α) (a τ + a lam)) := by
  rw [← hD₃ w hw τ hτ, ← hD₃ w hw lam hlam, ← map_add, bilinPair_absRoot_self,
    bilinPair_weylGroup hw α α]
  have hwα := hyperplaneResidue_ratMapLinearEquiv (bilinPair_weylGroup hw) α (c * bilinPair α α)
    (a τ + a lam)
  by_cases hp : w α ∈ cfg.posRoots
  · rw [absRoot_of_mem_posRoots hp, rootSign_of_mem_posRoots hp, one_mul, map_one, one_mul, hwα]
  · rw [absRoot_of_notMem_posRoots hp, rootSign_of_notMem_posRoots hp, neg_one_mul, neg_mul,
      hyperplaneResidue_neg_hyperplane, map_neg, map_one, neg_one_mul, hwα]

/-- Zero-residue preservation under $W$: if $\mathrm{res}_{\langle \alpha, z \rangle =
c\alpha^2}(a_\tau + a_\lambda) = 0$, then
$\mathrm{res}_{\langle |w\alpha|, z \rangle = \mathrm{sgn}(w\alpha) c |w\alpha|^2}(a_{w\tau} +
a_{w\lambda}) = 0$ for every $w \in W$. -/
theorem hyperplaneResidue_add_weylGroup_eq_zero {n : ℕ} {cfg : RootConfig n}
    {S : Finset (Fin n → ℂ)} {a : (Fin n → ℂ) → RatFuncn n}
    (hD₃ : SatisfiesSymmetryCond cfg S a)
    {w : (Fin n → ℂ) ≃ₗ[ℂ] (Fin n → ℂ)} (hw : w ∈ weylGroup cfg)
    (α : Fin n → ℂ) (c : ℂ) {τ lam : Fin n → ℂ} (hτ : τ ∈ S) (hlam : lam ∈ S)
    (h0 : hyperplaneResidue α (c * bilinPair α α) (a τ + a lam) = 0) :
    hyperplaneResidue (absRoot cfg (w α))
      (rootSign cfg (w α) * c * bilinPair (absRoot cfg (w α)) (absRoot cfg (w α)))
      (a (w τ) + a (w lam)) = 0 := by
  rw [hyperplaneResidue_add_weylGroup hD₃ hw α c hτ hlam, h0, map_zero, mul_zero]

/-- $W$-equivariance of `SatisfiesResidueCondAt`: checking $(\alpha, c)$ yields
$(|w\alpha|, \mathrm{sgn}(w\alpha) c)$ for all $w \in W$. -/
theorem satisfiesResidueCondAt_weylGroup {n : ℕ} {cfg : RootConfig n}
    {S : Finset (Fin n → ℂ)} {A : (Fin n → ℂ) → Finset ℕ} {a : (Fin n → ℂ) → RatFuncn n}
    (hW : IsWeylInvariantConfig cfg) (hS : IsWeylInvariantShifts cfg S)
    (hA : ∀ w ∈ weylGroup cfg, ∀ β ∈ cfg.reducedPosRoots, A (absRoot cfg (w β)) = A β)
    (hD₃ : SatisfiesSymmetryCond cfg S a)
    {α : Fin n → ℂ} (hα : α ∈ cfg.reducedPosRoots) (c : ℂ)
    (hRes : SatisfiesResidueCondAt cfg S A a α c)
    {w : (Fin n → ℂ) ≃ₗ[ℂ] (Fin n → ℂ)} (hw : w ∈ weylGroup cfg) :
    SatisfiesResidueCondAt cfg S A a (absRoot cfg (w α)) (rootSign cfg (w α) * c) := by
  intro τ' hτ' hmem' hlam'_ne
  let τ := w⁻¹ τ'
  have hτ : τ ∈ S := hS.2 w⁻¹ (inv_mem hw) τ' hτ'
  have hwτ : w τ = τ' := w.apply_symm_apply τ'
  have hmem : (α, c) ∈ singularitySet cfg S A τ :=
    (mem_singularitySet_weylGroup_iff hW hS hA hw hα τ c).mpr (hwτ.symm ▸ hmem')
  have hlam_eq : partnerShift (absRoot cfg (w α)) τ' (rootSign cfg (w α) * c) =
      w (partnerShift α τ c) := by
    rw [← hwτ, partnerShift_weylGroup hw]
  have hlam_ne : partnerShift α τ c ≠ 0 := by
    intro h0; apply hlam'_ne; rw [hlam_eq, h0, map_zero]
  have hlamS : partnerShift α τ c ∈ S := ((mem_singularitySet.mp hmem).2.1).resolve_left hlam_ne
  rw [← hwτ, partnerShift_weylGroup hw]
  exact hyperplaneResidue_add_weylGroup_eq_zero hD₃ hw α c hτ hlamS (hRes τ hτ hmem hlam_ne)

/-- Non-singularity of $Dp(z)$ propagates along $W$-orbits: if `SatisfiesResidueCondAt` holds at
$(\alpha, c)$, then $Dp(z)$ is non-singular at $\langle |w\alpha|, z \rangle =
\mathrm{sgn}(w\alpha) c |w\alpha|^2$ for all $w \in W$. -/
theorem isNonSingularAtHyperplane_weylGroup {n : ℕ} {cfg : RootConfig n}
    {S : Finset (Fin n → ℂ)} {A : (Fin n → ℂ) → Finset ℕ} {a : (Fin n → ℂ) → RatFuncn n}
    (hW : IsWeylInvariantConfig cfg) (hS : IsWeylInvariantShifts cfg S)
    (hA : ∀ w ∈ weylGroup cfg, ∀ β ∈ cfg.reducedPosRoots, A (absRoot cfg (w β)) = A β)
    (hD₂ : SatisfiesSingularityCond cfg S A a) (hD₃ : SatisfiesSymmetryCond cfg S a)
    {α : Fin n → ℂ} (hα : α ∈ cfg.reducedPosRoots) (c : ℂ)
    (hRes : SatisfiesResidueCondAt cfg S A a α c)
    {p : (Fin n → ℂ) → ℂ} (hp : p ∈ quasiInvariantAnalyticSubring cfg.reducedPosRoots A)
    {w : (Fin n → ℂ) ≃ₗ[ℂ] (Fin n → ℂ)} (hw : w ∈ weylGroup cfg) :
    IsNonSingularAtHyperplane (absRoot cfg (w α))
      (rootSign cfg (w α) * c * bilinPair (absRoot cfg (w α)) (absRoot cfg (w α)))
      (diffOp S a) p := by
  have hwα_red : w α ∈ cfg.reducedRoots := by
    rw [weylGroup_mem_reducedRoots_iff hW hw, cfg.mem_reducedRoots]
    exact ⟨cfg.posRoots_subset_roots (cfg.reducedPosRoots_subset_posRoots hα),
      (cfg.mem_reducedPosRoots.mp hα).2⟩
  exact isNonSingularAtHyperplane_of_residueCondAt hS.1 hD₂ (absRoot_mem_reducedPosRoots hW hwα_red)
    (rootSign cfg (w α) * c) (satisfiesResidueCondAt_weylGroup hW hS hA hD₃ hα c hRes hw) hp

/-- Orbit reduction to strictly positive real shifts `r > 0`: when all pairings
$\langle \tau, (2\alpha)^\vee \rangle$ ($\tau \in S$) are real, verifying `SatisfiesResidueCondAt`
at $(\alpha, r)$ for `0 < r : ℝ` establishes `SatisfiesResidueCondAt` for every $c \in \mathbb{C}$
and every root $|w\alpha|$ in the $W$-orbit of $\alpha$. -/
theorem satisfiesResidueCondAt_orbit_of_pos_real {n : ℕ} {cfg : RootConfig n}
    {S : Finset (Fin n → ℂ)} {A : (Fin n → ℂ) → Finset ℕ} {a : (Fin n → ℂ) → RatFuncn n}
    (hW : IsWeylInvariantConfig cfg) (hS : IsWeylInvariantShifts cfg S)
    (hA : ∀ w ∈ weylGroup cfg, ∀ β ∈ cfg.reducedPosRoots, A (absRoot cfg (w β)) = A β)
    (hD₂ : SatisfiesSingularityCond cfg S A a) (hD₃ : SatisfiesSymmetryCond cfg S a)
    {α : Fin n → ℂ} (hα : α ∈ cfg.reducedPosRoots)
    (hreal : ∀ τ ∈ S, (bilinPair τ (coroot ((2 : ℂ) • α))).im = 0)
    (hpos : ∀ r : ℝ, 0 < r → SatisfiesResidueCondAt cfg S A a α (r : ℂ))
    {w : (Fin n → ℂ) ≃ₗ[ℂ] (Fin n → ℂ)} (hw : w ∈ weylGroup cfg) (c : ℂ) :
    SatisfiesResidueCondAt cfg S A a (absRoot cfg (w α)) c := by
  have hα_ni : bilinPair α α ≠ 0 :=
    cfg.nonisotropic α (cfg.posRoots_subset_roots (cfg.reducedPosRoots_subset_posRoots hα))
  have hα_pos : α ∈ cfg.posRoots := cfg.reducedPosRoots_subset_posRoots hα
  have hRes_all_α : ∀ c₀ : ℂ, SatisfiesResidueCondAt cfg S A a α c₀ := by
    intro c₀ τ hτ hmem hlam_ne
    by_cases hc_im : c₀.im = 0
    · have hc_eq : c₀ = (c₀.re : ℂ) :=
        (Complex.conj_eq_iff_re.mp (Complex.conj_eq_iff_im.mpr hc_im)).symm
      rcases lt_trichotomy c₀.re 0 with hlt | h0 | hgt
      · have hneg_pos : 0 < -c₀.re := neg_pos.mpr hlt
        have hs_mem : orthoReflectEquiv α hα_ni ∈ weylGroup cfg :=
          orthoReflectEquiv_mem_weylGroup_of_mem_reducedPosRoots hα
        have hstep := satisfiesResidueCondAt_weylGroup hW hS hA hD₃ hα ((-c₀.re : ℝ) : ℂ)
          (hpos (-c₀.re) hneg_pos) hs_mem
        have habs_s : absRoot cfg (orthoReflectEquiv α hα_ni α) = α := by
          rw [orthoReflectEquiv_apply, orthoReflect_self hα_ni,
            absRoot_of_notMem_posRoots (cfg.notMem_posRoots_neg hα_pos), neg_neg]
        have hsgn_s : rootSign cfg (orthoReflectEquiv α hα_ni α) = -1 := by
          rw [orthoReflectEquiv_apply, orthoReflect_self hα_ni,
            rootSign_of_notMem_posRoots (cfg.notMem_posRoots_neg hα_pos)]
        rw [habs_s, hsgn_s] at hstep
        have hval : (-1 : ℂ) * ((-c₀.re : ℝ) : ℂ) = c₀ := by
          rw [hc_eq]; simp
        rw [hval] at hstep
        exact hstep τ hτ hmem hlam_ne
      · have hc0 : c₀ = 0 := by rw [hc_eq, h0, Complex.ofReal_zero]
        rw [hc0] at hmem hlam_ne ⊢
        exact satisfiesResidueCondAt_zero hD₂ hD₃ hα τ hτ hmem hlam_ne
      · rw [hc_eq] at hmem hlam_ne ⊢
        exact hpos c₀.re hgt τ hτ hmem hlam_ne
    · exfalso
      obtain ⟨s, _, h1 | h2⟩ := (mem_singularitySet.mp hmem).2.2
      · have him := congrArg Complex.im h1
        simp only [Complex.add_im, hreal τ hτ, add_zero, Complex.natCast_im] at him
        exact hc_im him
      · have him := congrArg Complex.im h2
        simp only [Complex.add_im, hreal τ hτ, add_zero, Complex.neg_im, Complex.natCast_im,
          neg_zero] at him
        exact hc_im him
  have hstep := satisfiesResidueCondAt_weylGroup hW hS hA hD₃ hα (rootSign cfg (w α) * c)
    (hRes_all_α _) hw
  have hmul : rootSign cfg (w α) * (rootSign cfg (w α) * c) = c := by
    rw [← mul_assoc, rootSign_mul_self, one_mul]
  rwa [hmul] at hstep

/-- Corollary of orbit reduction: under the real-pairing hypothesis for $\alpha$, checking
`SatisfiesResidueCondAt` for `0 < r : ℝ` proves `IsNonSingularAtHyperplane` at every
$(|w\alpha|, c |w\alpha|^2)$ for all $w \in W$ and $c \in \mathbb{C}$. -/
theorem isNonSingularAtHyperplane_orbit_of_pos_real {n : ℕ} {cfg : RootConfig n}
    {S : Finset (Fin n → ℂ)} {A : (Fin n → ℂ) → Finset ℕ} {a : (Fin n → ℂ) → RatFuncn n}
    (hW : IsWeylInvariantConfig cfg) (hS : IsWeylInvariantShifts cfg S)
    (hA : ∀ w ∈ weylGroup cfg, ∀ β ∈ cfg.reducedPosRoots, A (absRoot cfg (w β)) = A β)
    (hD₂ : SatisfiesSingularityCond cfg S A a) (hD₃ : SatisfiesSymmetryCond cfg S a)
    {α : Fin n → ℂ} (hα : α ∈ cfg.reducedPosRoots)
    (hreal : ∀ τ ∈ S, (bilinPair τ (coroot ((2 : ℂ) • α))).im = 0)
    (hpos : ∀ r : ℝ, 0 < r → SatisfiesResidueCondAt cfg S A a α (r : ℂ))
    {p : (Fin n → ℂ) → ℂ} (hp : p ∈ quasiInvariantAnalyticSubring cfg.reducedPosRoots A)
    {w : (Fin n → ℂ) ≃ₗ[ℂ] (Fin n → ℂ)} (hw : w ∈ weylGroup cfg) (c : ℂ) :
    IsNonSingularAtHyperplane (absRoot cfg (w α))
      (c * bilinPair (absRoot cfg (w α)) (absRoot cfg (w α))) (diffOp S a) p := by
  have hwα_red : w α ∈ cfg.reducedRoots := by
    rw [weylGroup_mem_reducedRoots_iff hW hw, cfg.mem_reducedRoots]
    exact ⟨cfg.posRoots_subset_roots (cfg.reducedPosRoots_subset_posRoots hα),
      (cfg.mem_reducedPosRoots.mp hα).2⟩
  exact isNonSingularAtHyperplane_of_residueCondAt hS.1 hD₂ (absRoot_mem_reducedPosRoots hW hwα_red)
    c (satisfiesResidueCondAt_orbit_of_pos_real hW hS hA hD₂ hD₃ hα hreal hpos hw c) hp

/-- $W$-equivariance of the off-axiomatics condition: if `SatisfiesOffAxiomatics` holds for
$\alpha \in R^r_+$, then it holds for $w\alpha$ whenever $w \in W$ and $w\alpha \in R^r_+$. -/
theorem satisfiesOffAxiomatics_weylGroup {n : ℕ} {cfg : RootConfig n}
    {S : Finset (Fin n → ℂ)} {A : (Fin n → ℂ) → Finset ℕ} {a : (Fin n → ℂ) → RatFuncn n}
    (hS : IsWeylInvariantShifts cfg S)
    (hA : ∀ w ∈ weylGroup cfg, ∀ β ∈ cfg.reducedPosRoots, A (absRoot cfg (w β)) = A β)
    (hD₃ : SatisfiesSymmetryCond cfg S a)
    {α : Fin n → ℂ} (hα : α ∈ cfg.reducedPosRoots)
    (hOff : SatisfiesOffAxiomatics S A a α)
    {w : (Fin n → ℂ) ≃ₗ[ℂ] (Fin n → ℂ)} (hw : w ∈ weylGroup cfg)
    (hwα : w α ∈ cfg.reducedPosRoots) :
    SatisfiesOffAxiomatics S A a (w α) := by
  have hA_eq : A (w α) = A α := by
    have h := hA w hw α hα
    rwa [absRoot_of_mem_posRoots (cfg.reducedPosRoots_subset_posRoots hwα)] at h
  have hw_bilin := bilinPair_weylGroup hw
  intro τ' hτ' t ht hns hne0
  let τ := w⁻¹ τ'
  have hτ : τ ∈ S := hS.2 w⁻¹ (inv_mem hw) τ' hτ'
  have hwτ : w τ = τ' := w.apply_symm_apply τ'
  have htα : t ∈ A α := hA_eq ▸ ht
  have hcor : bilinPair τ' (coroot ((2 : ℂ) • (w α))) = bilinPair τ (coroot ((2 : ℂ) • α)) := by
    rw [← hwτ, ← map_smul, coroot_weylGroup hw, hw_bilin]
  rw [hA_eq, hcor] at hns
  rw [hcor] at hne0
  have hshift_eq : ∀ μ ∈ S, shiftRatFunc ((t : ℂ) • (w α)) (a (w μ)) =
      ratMapLinearEquiv w (shiftRatFunc ((t : ℂ) • α) (a μ)) := fun μ hμ ↦ by
    rw [← hD₃ w hw μ hμ, ratMapLinearEquiv_shiftRatFunc, map_smul]
  rcases hOff τ hτ t htα hns hne0 with ⟨hreg, h0⟩ | ⟨hlamS, hreg_τ, hreg_lam, heq⟩
  · refine Or.inl ⟨?_, ?_⟩
    · rw [← hwτ, hshift_eq τ hτ, isRegularAtHyperplane_ratMapLinearEquiv_iff hw_bilin]
      exact hreg
    · rw [← hwτ, hshift_eq τ hτ, restrHyperplane_ratMapLinearEquiv hw_bilin, h0, map_zero]
  · have hlam_eq : partnerShift (w α) τ' (t : ℂ) = w (partnerShift α τ (t : ℂ)) := by
      rw [← hwτ, partnerShift_def, partnerShift_def, orthoReflect_weylGroup hw, map_sub, map_smul]
    refine Or.inr ⟨hlam_eq ▸ hS.2 w hw _ hlamS, ?_, ?_, ?_⟩
    · rw [← hwτ, hshift_eq τ hτ, isRegularAtHyperplane_ratMapLinearEquiv_iff hw_bilin]
      exact hreg_τ
    · rw [hlam_eq, hshift_eq _ hlamS, isRegularAtHyperplane_ratMapLinearEquiv_iff hw_bilin]
      exact hreg_lam
    · rw [hlam_eq, ← hwτ, hshift_eq _ hlamS, hshift_eq τ hτ,
        restrHyperplane_ratMapLinearEquiv hw_bilin, restrHyperplane_ratMapLinearEquiv hw_bilin, heq]

/-- Stabilizer invariance of the off-axiomatics condition: if $w \in W$ fixes $\alpha$, then
`SatisfiesOffAxiomaticsAt S A a α (w τ) ↔ SatisfiesOffAxiomaticsAt S A a α τ`. -/
theorem satisfiesOffAxiomaticsAt_weylGroup_iff_of_fix {n : ℕ} {cfg : RootConfig n}
    {S : Finset (Fin n → ℂ)} {A : (Fin n → ℂ) → Finset ℕ} {a : (Fin n → ℂ) → RatFuncn n}
    (hS : IsWeylInvariantShifts cfg S) (hD₃ : SatisfiesSymmetryCond cfg S a)
    {w : (Fin n → ℂ) ≃ₗ[ℂ] (Fin n → ℂ)} (hw : w ∈ weylGroup cfg)
    {α : Fin n → ℂ} (hfix : w α = α) {τ : Fin n → ℂ} (hτ : τ ∈ S) :
    SatisfiesOffAxiomaticsAt S A a α (w τ) ↔ SatisfiesOffAxiomaticsAt S A a α τ := by
  have hstep : ∀ {u : (Fin n → ℂ) ≃ₗ[ℂ] (Fin n → ℂ)}, u ∈ weylGroup cfg → u α = α →
      ∀ {σ : Fin n → ℂ}, σ ∈ S →
        SatisfiesOffAxiomaticsAt S A a α σ → SatisfiesOffAxiomaticsAt S A a α (u σ) := by
    intro u hu hufix σ hσ hOffσ t ht hns hne0
    have hu_bilin := bilinPair_weylGroup hu
    have hcor : bilinPair (u σ) (coroot ((2 : ℂ) • α)) = bilinPair σ (coroot ((2 : ℂ) • α)) := by
      conv_lhs => rw [← hufix, ← map_smul, coroot_weylGroup hu, hu_bilin]
    rw [hcor] at hns hne0
    have hshift_eq : ∀ μ ∈ S, shiftRatFunc ((t : ℂ) • α) (a (u μ)) =
        ratMapLinearEquiv u (shiftRatFunc ((t : ℂ) • α) (a μ)) := fun μ hμ ↦ by
      rw [← hD₃ u hu μ hμ, ratMapLinearEquiv_shiftRatFunc, map_smul, hufix]
    rcases hOffσ t ht hns hne0 with ⟨hreg, h0⟩ | ⟨hlamS, hreg_σ, hreg_lam, heq⟩
    · refine Or.inl ⟨?_, ?_⟩
      · rw [hshift_eq σ hσ]
        have hreg' : IsRegularAtHyperplane (u α) 0
            (ratMapLinearEquiv u (shiftRatFunc ((t : ℂ) • α) (a σ))) :=
          (isRegularAtHyperplane_ratMapLinearEquiv_iff hu_bilin _ _ _).mpr hreg
        rwa [hufix] at hreg'
      · rw [hshift_eq σ hσ]
        have hr0 : restrHyperplane (u α) 0
            (ratMapLinearEquiv u (shiftRatFunc ((t : ℂ) • α) (a σ))) = 0 := by
          rw [restrHyperplane_ratMapLinearEquiv hu_bilin, h0, map_zero]
        rwa [hufix] at hr0
    · have hlam_eq : partnerShift α (u σ) (t : ℂ) = u (partnerShift α σ (t : ℂ)) := by
        conv_lhs => rw [← hufix]
        rw [partnerShift_def, partnerShift_def, orthoReflect_weylGroup hu, map_sub, map_smul]
      refine Or.inr ⟨hlam_eq ▸ hS.2 u hu _ hlamS, ?_, ?_, ?_⟩
      · rw [hshift_eq σ hσ]
        have hreg' : IsRegularAtHyperplane (u α) 0
            (ratMapLinearEquiv u (shiftRatFunc ((t : ℂ) • α) (a σ))) :=
          (isRegularAtHyperplane_ratMapLinearEquiv_iff hu_bilin _ _ _).mpr hreg_σ
        rwa [hufix] at hreg'
      · rw [hlam_eq, hshift_eq _ hlamS]
        have hreg' : IsRegularAtHyperplane (u α) 0
            (ratMapLinearEquiv u (shiftRatFunc ((t : ℂ) • α) (a (partnerShift α σ (t : ℂ))))) :=
          (isRegularAtHyperplane_ratMapLinearEquiv_iff hu_bilin _ _ _).mpr hreg_lam
        rwa [hufix] at hreg'
      · rw [hlam_eq, hshift_eq _ hlamS, hshift_eq σ hσ]
        have heq' : restrHyperplane (u α) 0
              (ratMapLinearEquiv u
                (shiftRatFunc ((t : ℂ) • α) (a (partnerShift α σ (t : ℂ))))) =
            restrHyperplane (u α) 0
              (ratMapLinearEquiv u (shiftRatFunc ((t : ℂ) • α) (a σ))) := by
          rw [restrHyperplane_ratMapLinearEquiv hu_bilin,
            restrHyperplane_ratMapLinearEquiv hu_bilin, heq]
        rwa [hufix] at heq'
  refine ⟨fun h ↦ ?_, hstep hw hfix hτ⟩
  have hfix_inv : w⁻¹ α = α := by
    have h1 : w⁻¹ (w α) = w⁻¹ α := congrArg (⇑w⁻¹) hfix
    simpa using h1.symm
  simpa using hstep (inv_mem hw) hfix_inv (hS.2 w hw τ hτ) h

end SymmetryReduction

end Papers.arxiv_2204_03677
