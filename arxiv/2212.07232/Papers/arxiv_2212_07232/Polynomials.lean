module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bishal Deb, Alan D. Sokal, "Classical
   continued fractions for some multivariate polynomials generalizing the Genocchi and median
   Genocchi numbers", arXiv:2212.07232, https://arxiv.org/abs/2212.07232, DOI:
   https://doi.org/10.1016/j.aam.2024.102756. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.RingTheory.HabiroRing.QAnalogue
public import Papers.arxiv_2212_07232.DPerm

/-!
# `(p, q)`-Integers and Multivariate Generating Polynomials on D-Permutations

This module formalizes the homogeneous `(p, q)`-integers `[n]_{p,q}` (§3.3) and all multivariate
generating polynomials of Sections 3, 4, and Appendix A of Deb and Sokal (`arXiv:2212.07232v1`),
together with exact statistic-partition identities and specialization bridges between the master,
`(p, q)`-generalized, basic, star, cycle-valley-minimum, Randrianarivony--Zeng, and D-cycle
polynomial families:

* `pqInt` (`[n]_{p,q}`), symmetry, recurrences, geometric identity,
  and `pqInt_one_left : pqInt 1 q n = QAnalogue.qInt q n`.
* Partition identities on `Perm (Fin N)` (`evenfix_eq_add`, `oddfix_eq_add`, `ucross_eq_add`,
  `unest_eq_add`, `lcross_eq_add`, `lnest_eq_add`, `earecCount_eq_add`, `erecCount_eq_add`,
  `arecCount_eq_earec_add_rar`).
* First T-fraction family (§3.2--3.5): `firstPoly` (`P_n`, 12 vars), `firstStarPoly` (`P^\star_n`,
  3 vars), `firstPqPoly` (`P_n`, 22 vars), `firstStarPqPoly` (`P^\star_n`, 5 vars),
  `firstMasterPoly` (`Q_n`), `firstMasterPolyVariant` (`Q'_n`), `firstPqPolyVariant` (`P'_n`, 22
  vars), `firstPolyVariant` (`P'_n`, 12 vars), and Randrianarivony--Zeng's `rzLema`, `rzRemi`,
  `rzRomi`, `randrianarivonyZengPoly` (`R_n`) with `randrianarivonyZengPoly_eq_firstPqPolyVariant`.
* Second T-fraction family (§4.1--4.3 & Appendix A): `xylamPoly` (`P_n(x, y, λ)`),
  `secondConjPoly` (`\widehat{P}_n`, 13 vars), `secondPoly` (`\widehat{\widehat{P}}_n`, 13 vars),
  `secondStarPoly` (`P^\star_n`, 4 vars), `secondTildePoly` (`\widetilde{P}_n`, 12 vars),
  `dcycleConjPoly` (`P^{\mathfrak{DC}}_n`, 8 vars), `dcyclePoly`
  (`\widehat{\widehat{P}}^{\mathfrak{DC}}_n`, 8 vars), `secondPqPoly`
  (`\widehat{\widehat{P}}_n`, 23 vars), `secondStarPqPoly` (`P^\star_n`, 6 vars),
  `dcyclePqPoly` (`\widehat{\widehat{P}}^{\mathfrak{DC}}_n`, 16 vars), and `secondMasterPoly`
  (`\widehat{\widehat{Q}}_n`).
-/

namespace Papers.arxiv_2212_07232

open Equiv

public section

/-! ### Section 3.3: Homogeneous `(p, q)`-integers `[n]_{p,q}` -/

section PQInt

variable {R : Type*} [CommRing R]

/-- Homogeneous `(p, q)`-integer `[n]_{p,q} = ∑_{j=0}^{n-1} p^j q^{n-1-j}` (§3.3, L3543--3552). -/
def pqInt (p q : R) (n : ℕ) : R :=
  ∑ j ∈ Finset.range n, p ^ j * q ^ (n - 1 - j)

theorem pqInt_def (p q : R) (n : ℕ) :
    pqInt p q n = ∑ j ∈ Finset.range n, p ^ j * q ^ (n - 1 - j) := by rfl

@[simp]
theorem pqInt_zero (p q : R) : pqInt p q 0 = 0 := by
  simp [pqInt_def]

@[simp]
theorem pqInt_one (p q : R) : pqInt p q 1 = 1 := by
  simp [pqInt_def]

/-- Symmetry `[n]_{p,q} = [n]_{q,p}` (§3.3, L3552). -/
theorem pqInt_comm (p q : R) (n : ℕ) : pqInt p q n = pqInt q p n := by
  rw [pqInt_def, pqInt_def, ← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [Finset.mem_range] at hj
  have hsub : n - 1 - (n - 1 - j) = j := by omega
  rw [hsub, mul_comm]

/-- First recurrence `[n + 1]_{p,q} = q · [n]_{p,q} + p^n`. -/
theorem pqInt_succ_q (p q : R) (n : ℕ) :
    pqInt p q (n + 1) = q * pqInt p q n + p ^ n := by
  rw [pqInt_def, Finset.sum_range_succ, Nat.add_sub_cancel, Nat.sub_self, pow_zero, mul_one,
    pqInt_def, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [Finset.mem_range] at hj
  have hsub : n - j = (n - 1 - j) + 1 := by omega
  rw [hsub, pow_succ]
  ring

/-- Second recurrence `[n + 1]_{p,q} = p · [n]_{p,q} + q^n`. -/
theorem pqInt_succ_p (p q : R) (n : ℕ) :
    pqInt p q (n + 1) = p * pqInt p q n + q ^ n := by
  rw [pqInt_comm, pqInt_succ_q, pqInt_comm]

theorem pow_add_mul_pqInt (p q : R) (n : ℕ) :
    p ^ n + q * pqInt p q n = pqInt p q (n + 1) := by
  rw [pqInt_succ_q, add_comm]

/-- Difference identity `(p - q) · [n]_{p,q} = p^n - q^n` (§3.3, L3544--3546). -/
theorem sub_mul_pqInt (p q : R) (n : ℕ) :
    (p - q) * pqInt p q n = p ^ n - q ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc
      (p - q) * pqInt p q (n + 1) = (p - q) * (p * pqInt p q n + q ^ n) := by rw [pqInt_succ_p]
      _ = p * ((p - q) * pqInt p q n) + (p - q) * q ^ n := by ring
      _ = p * (p ^ n - q ^ n) + (p - q) * q ^ n := by rw [ih]
      _ = p ^ (n + 1) - q ^ (n + 1) := by ring

/-- Specialization `[n]_{1,q} = [n]_q` (`QAnalogue.qInt q n`, §3.3, L3564--3573). -/
@[simp]
theorem pqInt_one_left (q : R) (n : ℕ) : pqInt 1 q n = QAnalogue.qInt q n := by
  rw [pqInt_comm, pqInt_def, QAnalogue.qInt_def]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp

theorem pqInt_one_one (n : ℕ) : pqInt (1 : R) 1 n = (n : R) := by
  simp

/-- Specialization `[n + 1]_{0,q} = q^n` (§3.3, L3574--3581). -/
@[simp]
theorem pqInt_zero_left_succ (q : R) (n : ℕ) : pqInt 0 q (n + 1) = q ^ n := by
  rw [pqInt_succ_p, zero_mul, zero_add]

theorem map_pqInt {S : Type*} [CommRing S] (φ : R →+* S) (p q : R) (n : ℕ) :
    φ (pqInt p q n) = pqInt (φ p) (φ q) n := by
  simp [pqInt_def]

end PQInt

/-! ### Statistic partition identities on `Perm (Fin N)` and `DPerm n` -/

/-- Every fixed point of a permutation is either neither-record-antirecord or record-antirecord. -/
theorem fixedPt_isNeither_or_isRecordAntirecord {N : ℕ} (σ : Perm (Fin N)) {i : Fin N}
    (hfix : σ i = i) : IsNeitherRecordAntirecord σ i ∨ IsRecordAntirecord σ i := by
  by_cases hr : IsRecord σ i
  · right
    rw [isRecordAntirecord_iff]
    refine ⟨hr, ?_⟩
    by_contra har
    exact ne_of_gt (lt_apply_of_isExclRecord σ ((isExclRecord_iff σ i).mpr ⟨hr, har⟩)) hfix
  · left
    rw [isNeitherRecordAntirecord_iff]
    refine ⟨hr, fun har ↦ ?_⟩
    exact ne_of_lt (apply_lt_of_isExclAntirecord σ ((isExclAntirecord_iff σ i).mpr ⟨har, hr⟩)) hfix

theorem evenfix_eq_add {N : ℕ} (σ : Perm (Fin N)) :
    evenfix σ = evennrfix σ + evenrar σ := by
  rw [evenfix_def, evennrfix_def, evenrar_def, ← Finset.card_union_of_disjoint]
  · congr 1; ext i
    simp only [mem_evenFixSet, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      isFixedPtAt_iff]
    exact ⟨fun ⟨hfix, he⟩ ↦ (fixedPt_isNeither_or_isRecordAntirecord σ hfix).elim
      (fun hnr ↦ Or.inl ⟨hnr, hfix, he⟩) (fun hrar ↦ Or.inr ⟨hrar, he⟩),
      fun h ↦ h.elim (fun ⟨_, hfix, he⟩ ↦ ⟨hfix, he⟩)
        (fun ⟨hrar, he⟩ ↦ ⟨apply_eq_of_isRecordAntirecord σ hrar, he⟩)⟩
  · rw [Finset.disjoint_filter]
    intro i _ h1 h2
    exact ((isNeitherRecordAntirecord_iff σ i).mp h1.1).1 ((isRecordAntirecord_iff σ i).mp h2.1).1

theorem oddfix_eq_add {N : ℕ} (σ : Perm (Fin N)) :
    oddfix σ = oddnrfix σ + oddrar σ := by
  rw [oddfix_def, oddnrfix_def, oddrar_def, ← Finset.card_union_of_disjoint]
  · congr 1; ext i
    simp only [mem_oddFixSet, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      isFixedPtAt_iff]
    exact ⟨fun ⟨hfix, ho⟩ ↦ (fixedPt_isNeither_or_isRecordAntirecord σ hfix).elim
      (fun hnr ↦ Or.inl ⟨hnr, hfix, ho⟩) (fun hrar ↦ Or.inr ⟨hrar, ho⟩),
      fun h ↦ h.elim (fun ⟨_, hfix, ho⟩ ↦ ⟨hfix, ho⟩)
        (fun ⟨hrar, ho⟩ ↦ ⟨apply_eq_of_isRecordAntirecord σ hrar, ho⟩)⟩
  · rw [Finset.disjoint_filter]
    intro i _ h1 h2
    exact ((isNeitherRecordAntirecord_iff σ i).mp h1.1).1 ((isRecordAntirecord_iff σ i).mp h2.1).1

private theorem cvalSet_disjoint_cdriseSet {N : ℕ} (σ : Perm (Fin N)) :
    Disjoint (cvalSet σ) (cdriseSet σ) := by
  rw [Finset.disjoint_iff_ne]
  intro i hi j hj heq; subst heq
  exact lt_asymm ((isCycleValley_iff σ i).mp ((mem_cvalSet σ i).mp hi)).1
    ((isCycleDoubleRise_iff σ i).mp ((mem_cdriseSet σ i).mp hj)).1

private theorem cpeakSet_disjoint_cdfallSet {N : ℕ} (σ : Perm (Fin N)) :
    Disjoint (cpeakSet σ) (cdfallSet σ) := by
  rw [Finset.disjoint_iff_ne]
  intro i hi j hj heq; subst heq
  exact lt_asymm ((isCyclePeak_iff σ i).mp ((mem_cpeakSet σ i).mp hi)).1
    ((isCycleDoubleFall_iff σ i).mp ((mem_cdfallSet σ i).mp hj)).1

private theorem mem_cval_or_cdrise_of_lt_apply {N : ℕ} (σ : Perm (Fin N)) {j : Fin N}
    (hj : j < σ j) : j ∈ cvalSet σ ∪ cdriseSet σ := by
  rw [Finset.mem_union, mem_cvalSet, mem_cdriseSet, isCycleValley_iff, isCycleDoubleRise_iff]
  rcases lt_trichotomy (σ.symm j) j with hlt | heq | hgt
  · exact Or.inr ⟨hlt, hj⟩
  · exact absurd (by simpa using congrArg σ heq : j = σ j) (ne_of_lt hj)
  · exact Or.inl ⟨hgt, hj⟩

private theorem mem_cpeak_or_cdfall_of_apply_lt {N : ℕ} (σ : Perm (Fin N)) {k : Fin N}
    (hk : σ k < k) : k ∈ cpeakSet σ ∪ cdfallSet σ := by
  rw [Finset.mem_union, mem_cpeakSet, mem_cdfallSet, isCyclePeak_iff, isCycleDoubleFall_iff]
  rcases lt_trichotomy (σ.symm k) k with hlt | heq | hgt
  · exact Or.inl ⟨hlt, hk⟩
  · exact absurd (by simpa using congrArg σ heq : k = σ k).symm (ne_of_lt hk)
  · exact Or.inr ⟨hgt, hk⟩

theorem ucross_eq_add {N : ℕ} (σ : Perm (Fin N)) :
    ucross σ = ucrosscval σ + ucrosscdrise σ := by
  rw [ucross_def, ucrosscval_def, ucrosscdrise_def,
    ← Finset.sum_union (cvalSet_disjoint_cdriseSet σ)]
  symm
  refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj_not ↦ ?_
  rw [ucrossAt_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  rintro i _ ⟨_, hji, hiσj⟩
  exact hj_not (mem_cval_or_cdrise_of_lt_apply σ (lt_trans hji hiσj))

theorem unest_eq_add {N : ℕ} (σ : Perm (Fin N)) :
    unest σ = unestcval σ + unestcdrise σ := by
  rw [unest_def, unestcval_def, unestcdrise_def,
    ← Finset.sum_union (cvalSet_disjoint_cdriseSet σ)]
  symm
  refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj_not ↦ ?_
  rw [unestAt_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  rintro i _ ⟨_, hjσj, _⟩
  exact hj_not (mem_cval_or_cdrise_of_lt_apply σ hjσj)

theorem lcross_eq_add {N : ℕ} (σ : Perm (Fin N)) :
    lcross σ = lcrosscpeak σ + lcrosscdfall σ := by
  rw [lcross_def, lcrosscpeak_def, lcrosscdfall_def,
    ← Finset.sum_union (cpeakSet_disjoint_cdfallSet σ)]
  symm
  refine Finset.sum_subset (Finset.subset_univ _) fun k _ hk_not ↦ ?_
  rw [lcrossAt_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  rintro l _ ⟨_, hσkl, hσlk⟩
  exact hk_not (mem_cpeak_or_cdfall_of_apply_lt σ (lt_trans hσkl hσlk))

theorem lnest_eq_add {N : ℕ} (σ : Perm (Fin N)) :
    lnest σ = lnestcpeak σ + lnestcdfall σ := by
  rw [lnest_def, lnestcpeak_def, lnestcdfall_def,
    ← Finset.sum_union (cpeakSet_disjoint_cdfallSet σ)]
  symm
  refine Finset.sum_subset (Finset.subset_univ _) fun k _ hk_not ↦ ?_
  rw [lnestAt_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  rintro l _ ⟨_, _, hσkk⟩
  exact hk_not (mem_cpeak_or_cdfall_of_apply_lt σ hσkk)

theorem earecCount_eq_add {N : ℕ} (σ : Perm (Fin N)) :
    earecCount σ = eareccpeak σ + eareccdfall σ := by
  rw [earecCount_def, eareccpeak_def, eareccdfall_def, ← Finset.card_union_of_disjoint]
  · congr 1; ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    refine ⟨fun h ↦ ?_, fun h ↦ h.elim And.left And.left⟩
    have hmem := mem_cpeak_or_cdfall_of_apply_lt σ (apply_lt_of_isExclAntirecord σ h)
    rw [Finset.mem_union, mem_cpeakSet, mem_cdfallSet] at hmem
    exact hmem.elim (fun hp ↦ Or.inl ⟨h, hp⟩) (fun hf ↦ Or.inr ⟨h, hf⟩)
  · rw [Finset.disjoint_filter]
    intro i _ h1 h2
    exact lt_asymm ((isCyclePeak_iff σ i).mp h1.2).1 ((isCycleDoubleFall_iff σ i).mp h2.2).1

theorem erecCount_eq_add {N : ℕ} (σ : Perm (Fin N)) :
    erecCount σ = ereccval σ + ereccdrise σ := by
  rw [erecCount_def, ereccval_def, ereccdrise_def, ← Finset.card_union_of_disjoint]
  · congr 1; ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    refine ⟨fun h ↦ ?_, fun h ↦ h.elim And.left And.left⟩
    have hmem := mem_cval_or_cdrise_of_lt_apply σ (lt_apply_of_isExclRecord σ h)
    rw [Finset.mem_union, mem_cvalSet, mem_cdriseSet] at hmem
    exact hmem.elim (fun hv ↦ Or.inl ⟨h, hv⟩) (fun hr ↦ Or.inr ⟨h, hr⟩)
  · rw [Finset.disjoint_filter]
    intro i _ h1 h2
    exact lt_asymm ((isCycleValley_iff σ i).mp h1.2).1 ((isCycleDoubleRise_iff σ i).mp h2.2).1

theorem arecCount_eq_earec_add_rar {N : ℕ} (σ : Perm (Fin N)) :
    arecCount σ = earecCount σ + evenrar σ + oddrar σ := by
  have hrar : rarCount σ = evenrar σ + oddrar σ := by
    rw [rarCount_def, evenrar_def, oddrar_def, ← Finset.card_union_of_disjoint]
    · congr 1; ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
      exact ⟨fun h ↦ (isOddPos_or_isEvenPos i).elim (fun ho ↦ Or.inr ⟨h, ho⟩)
        (fun he ↦ Or.inl ⟨h, he⟩), fun h ↦ h.elim And.left And.left⟩
    · rw [Finset.disjoint_filter]
      intro i _ h1 h2; exact not_isOddPos_and_isEvenPos i ⟨h2.2, h1.2⟩
  rw [add_assoc, ← hrar, arecCount_def, earecCount_def, rarCount_def,
    ← Finset.card_union_of_disjoint]
  · congr 1; ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
      isExclAntirecord_iff, isRecordAntirecord_iff]
    exact ⟨fun ha ↦ by
      by_cases hr : IsRecord σ i <;> [exact Or.inr ⟨hr, ha⟩; exact Or.inl ⟨ha, hr⟩],
      fun h ↦ h.elim And.left And.right⟩
  · rw [Finset.disjoint_filter]
    intro i _ h1 h2
    exact ((isExclAntirecord_iff σ i).mp h1).2 ((isRecordAntirecord_iff σ i).mp h2).1

/-! ### Generating polynomials of Sections 3, 4, and Appendix A -/

section Polynomials

variable {R : Type*} [CommRing R]

/-- 12-variable generating polynomial `P_n` (, §3.2, L3079--3099). -/
def firstPoly (x₁ x₂ y₁ y₂ u₁ u₂ v₁ v₂ wₑ wₒ zₑ zₒ : R) (n : ℕ) : R :=
  ∑ σ : DPerm n,
    x₁ ^ eareccpeak σ.1 * x₂ ^ eareccdfall σ.1 * y₁ ^ ereccval σ.1 * y₂ ^ ereccdrise σ.1 *
    u₁ ^ nrcpeak σ.1 * u₂ ^ nrcdfall σ.1 * v₁ ^ nrcval σ.1 * v₂ ^ nrcdrise σ.1 *
    wₑ ^ evennrfix σ.1 * wₒ ^ oddnrfix σ.1 * zₑ ^ evenrar σ.1 * zₒ ^ oddrar σ.1

theorem firstPoly_def (x₁ x₂ y₁ y₂ u₁ u₂ v₁ v₂ wₑ wₒ zₑ zₒ : R) (n : ℕ) :
    firstPoly x₁ x₂ y₁ y₂ u₁ u₂ v₁ v₂ wₑ wₒ zₑ zₒ n =
      ∑ σ : DPerm n,
        x₁ ^ eareccpeak σ.1 * x₂ ^ eareccdfall σ.1 * y₁ ^ ereccval σ.1 * y₂ ^ ereccdrise σ.1 *
        u₁ ^ nrcpeak σ.1 * u₂ ^ nrcdfall σ.1 * v₁ ^ nrcval σ.1 * v₂ ^ nrcdrise σ.1 *
        wₑ ^ evennrfix σ.1 * wₒ ^ oddnrfix σ.1 * zₑ ^ evenrar σ.1 * zₒ ^ oddrar σ.1 := by rfl

/-- Specialized 3-variable polynomial `P^\star_n(x, u, w_e)` (, L3444). -/
def firstStarPoly (x u wₑ : R) (n : ℕ) : R :=
  ∑ σ : DPerm n, x ^ earecCount σ.1 * u ^ (nrcpeak σ.1 + nrcdfall σ.1) * wₑ ^ evenfix σ.1

theorem firstStarPoly_def (x u wₑ : R) (n : ℕ) :
    firstStarPoly x u wₑ n =
      ∑ σ : DPerm n, x ^ earecCount σ.1 * u ^ (nrcpeak σ.1 + nrcdfall σ.1) * wₑ ^ evenfix σ.1 := by
  rfl

/-- 22-variable `(p, q)`-generalized polynomial `P_n` (, §3.3, L3595--3638). -/
def firstPqPoly (x₁ x₂ y₁ y₂ u₁ u₂ v₁ v₂ wₑ wₒ zₑ zₒ pm₁ pm₂ pp₁ pp₂ qm₁ qm₂ qp₁ qp₂ sₑ sₒ : R)
    (n : ℕ) : R :=
  ∑ σ : DPerm n,
    x₁ ^ eareccpeak σ.1 * x₂ ^ eareccdfall σ.1 * y₁ ^ ereccval σ.1 * y₂ ^ ereccdrise σ.1 *
    u₁ ^ nrcpeak σ.1 * u₂ ^ nrcdfall σ.1 * v₁ ^ nrcval σ.1 * v₂ ^ nrcdrise σ.1 *
    wₑ ^ evennrfix σ.1 * wₒ ^ oddnrfix σ.1 * zₑ ^ evenrar σ.1 * zₒ ^ oddrar σ.1 *
    pm₁ ^ lcrosscpeak σ.1 * pm₂ ^ lcrosscdfall σ.1 * pp₁ ^ ucrosscval σ.1 *
    pp₂ ^ ucrosscdrise σ.1 *
    qm₁ ^ lnestcpeak σ.1 * qm₂ ^ lnestcdfall σ.1 * qp₁ ^ unestcval σ.1 * qp₂ ^ unestcdrise σ.1 *
    sₑ ^ epsnest σ.1 * sₒ ^ opsnest σ.1

theorem firstPqPoly_def
    (x₁ x₂ y₁ y₂ u₁ u₂ v₁ v₂ wₑ wₒ zₑ zₒ pm₁ pm₂ pp₁ pp₂ qm₁ qm₂ qp₁ qp₂ sₑ sₒ : R) (n : ℕ) :
    firstPqPoly x₁ x₂ y₁ y₂ u₁ u₂ v₁ v₂ wₑ wₒ zₑ zₒ pm₁ pm₂ pp₁ pp₂ qm₁ qm₂ qp₁ qp₂ sₑ sₒ n =
      ∑ σ : DPerm n,
        x₁ ^ eareccpeak σ.1 * x₂ ^ eareccdfall σ.1 * y₁ ^ ereccval σ.1 * y₂ ^ ereccdrise σ.1 *
        u₁ ^ nrcpeak σ.1 * u₂ ^ nrcdfall σ.1 * v₁ ^ nrcval σ.1 * v₂ ^ nrcdrise σ.1 *
        wₑ ^ evennrfix σ.1 * wₒ ^ oddnrfix σ.1 * zₑ ^ evenrar σ.1 * zₒ ^ oddrar σ.1 *
        pm₁ ^ lcrosscpeak σ.1 * pm₂ ^ lcrosscdfall σ.1 * pp₁ ^ ucrosscval σ.1 *
        pp₂ ^ ucrosscdrise σ.1 *
        qm₁ ^ lnestcpeak σ.1 * qm₂ ^ lnestcdfall σ.1 * qp₁ ^ unestcval σ.1 *
        qp₂ ^ unestcdrise σ.1 * sₑ ^ epsnest σ.1 * sₒ ^ opsnest σ.1 := by rfl

/-- Specialized 5-variable `(p, q)`-polynomial `P^\star_n(x, u, w_e, p_-, q_-)`
(, L3773). -/
def firstStarPqPoly (x u wₑ pm qm : R) (n : ℕ) : R :=
  ∑ σ : DPerm n,
    x ^ earecCount σ.1 * u ^ (nrcpeak σ.1 + nrcdfall σ.1) * wₑ ^ evenfix σ.1 *
    pm ^ lcross σ.1 * qm ^ lnest σ.1

theorem firstStarPqPoly_def (x u wₑ pm qm : R) (n : ℕ) :
    firstStarPqPoly x u wₑ pm qm n =
      ∑ σ : DPerm n,
        x ^ earecCount σ.1 * u ^ (nrcpeak σ.1 + nrcdfall σ.1) * wₑ ^ evenfix σ.1 *
        pm ^ lcross σ.1 * qm ^ lnest σ.1 := by rfl

/-- First master polynomial `Q_n(\bsfa, \bsfb, \bsfc, \bsfd, \bsfe, \bsff)`
(, §3.4, L3829--3854). -/
def firstMasterPoly (a b c d : ℕ → ℕ → R) (e f : ℕ → R) (n : ℕ) : R :=
  ∑ σ : DPerm n,
    (∏ i ∈ cvalSet σ.1, a (ucrossAt σ.1 i) (unestAt σ.1 i)) *
    (∏ i ∈ cpeakSet σ.1, b (lcrossAt σ.1 i) (lnestAt σ.1 i)) *
    (∏ i ∈ cdfallSet σ.1, c (lcrossAt σ.1 i) (lnestAt σ.1 i)) *
    (∏ i ∈ cdriseSet σ.1, d (ucrossAt σ.1 i) (unestAt σ.1 i)) *
    (∏ i ∈ evenFixSet σ.1, e (psnestAt σ.1 i)) *
    (∏ i ∈ oddFixSet σ.1, f (psnestAt σ.1 i))

theorem firstMasterPoly_def (a b c d : ℕ → ℕ → R) (e f : ℕ → R) (n : ℕ) :
    firstMasterPoly a b c d e f n =
      ∑ σ : DPerm n,
        (∏ i ∈ cvalSet σ.1, a (ucrossAt σ.1 i) (unestAt σ.1 i)) *
        (∏ i ∈ cpeakSet σ.1, b (lcrossAt σ.1 i) (lnestAt σ.1 i)) *
        (∏ i ∈ cdfallSet σ.1, c (lcrossAt σ.1 i) (lnestAt σ.1 i)) *
        (∏ i ∈ cdriseSet σ.1, d (ucrossAt σ.1 i) (unestAt σ.1 i)) *
        (∏ i ∈ evenFixSet σ.1, e (psnestAt σ.1 i)) *
        (∏ i ∈ oddFixSet σ.1, f (psnestAt σ.1 i)) := by rfl

/-- Variant first master polynomial `Q'_n(\bsfa, \bsfb, \bsfc, \bsfd, \bsfe, \bsff)`
(, §3.5, L3919--3944). -/
def firstMasterPolyVariant (a b c d : ℕ → ℕ → R) (e f : ℕ → R) (n : ℕ) : R :=
  ∑ σ : DPerm n,
    (∏ i ∈ cvalSet σ.1, a (lcrossAt' σ.1 i) (lnestAt' σ.1 i)) *
    (∏ i ∈ cpeakSet σ.1, b (ucrossAt' σ.1 i) (unestAt' σ.1 i)) *
    (∏ i ∈ cdfallSet σ.1, c (lcrossAt' σ.1 i) (lnestAt' σ.1 i)) *
    (∏ i ∈ cdriseSet σ.1, d (ucrossAt' σ.1 i) (unestAt' σ.1 i)) *
    (∏ i ∈ evenFixSet σ.1, e (psnestAt σ.1 i)) *
    (∏ i ∈ oddFixSet σ.1, f (psnestAt σ.1 i))

theorem firstMasterPolyVariant_def (a b c d : ℕ → ℕ → R) (e f : ℕ → R) (n : ℕ) :
    firstMasterPolyVariant a b c d e f n =
      ∑ σ : DPerm n,
        (∏ i ∈ cvalSet σ.1, a (lcrossAt' σ.1 i) (lnestAt' σ.1 i)) *
        (∏ i ∈ cpeakSet σ.1, b (ucrossAt' σ.1 i) (unestAt' σ.1 i)) *
        (∏ i ∈ cdfallSet σ.1, c (lcrossAt' σ.1 i) (lnestAt' σ.1 i)) *
        (∏ i ∈ cdriseSet σ.1, d (ucrossAt' σ.1 i) (unestAt' σ.1 i)) *
        (∏ i ∈ evenFixSet σ.1, e (psnestAt σ.1 i)) *
        (∏ i ∈ oddFixSet σ.1, f (psnestAt σ.1 i)) := by rfl

/-- Variant 22-variable `(p, q)`-polynomial `P'_n` (, §3.5,
L3980--4023). -/
def firstPqPolyVariant
    (x₁ x₂ y₁ y₂ u₁ u₂ v₁ v₂ wₑ wₒ zₑ zₒ pm₁ pm₂ pp₁ pp₂ qm₁ qm₂ qp₁ qp₂ sₑ sₒ : R) (n : ℕ) : R :=
  ∑ σ : DPerm n,
    x₁ ^ ereccpeak' σ.1 * x₂ ^ eareccdfall' σ.1 * y₁ ^ eareccval' σ.1 * y₂ ^ ereccdrise' σ.1 *
    u₁ ^ nrcpeak' σ.1 * u₂ ^ nrcdfall' σ.1 * v₁ ^ nrcval' σ.1 * v₂ ^ nrcdrise' σ.1 *
    wₑ ^ evennrfix σ.1 * wₒ ^ oddnrfix σ.1 * zₑ ^ evenrar σ.1 * zₒ ^ oddrar σ.1 *
    pm₁ ^ ucrosscpeak' σ.1 * pm₂ ^ lcrosscdfall' σ.1 * pp₁ ^ lcrosscval' σ.1 *
    pp₂ ^ ucrosscdrise' σ.1 *
    qm₁ ^ unestcpeak' σ.1 * qm₂ ^ lnestcdfall' σ.1 * qp₁ ^ lnestcval' σ.1 *
    qp₂ ^ unestcdrise' σ.1 * sₑ ^ epsnest σ.1 * sₒ ^ opsnest σ.1

theorem firstPqPolyVariant_def
    (x₁ x₂ y₁ y₂ u₁ u₂ v₁ v₂ wₑ wₒ zₑ zₒ pm₁ pm₂ pp₁ pp₂ qm₁ qm₂ qp₁ qp₂ sₑ sₒ : R) (n : ℕ) :
    firstPqPolyVariant x₁ x₂ y₁ y₂ u₁ u₂ v₁ v₂ wₑ wₒ zₑ zₒ pm₁ pm₂ pp₁ pp₂ qm₁ qm₂ qp₁ qp₂ sₑ sₒ n =
      ∑ σ : DPerm n,
        x₁ ^ ereccpeak' σ.1 * x₂ ^ eareccdfall' σ.1 * y₁ ^ eareccval' σ.1 * y₂ ^ ereccdrise' σ.1 *
        u₁ ^ nrcpeak' σ.1 * u₂ ^ nrcdfall' σ.1 * v₁ ^ nrcval' σ.1 * v₂ ^ nrcdrise' σ.1 *
        wₑ ^ evennrfix σ.1 * wₒ ^ oddnrfix σ.1 * zₑ ^ evenrar σ.1 * zₒ ^ oddrar σ.1 *
        pm₁ ^ ucrosscpeak' σ.1 * pm₂ ^ lcrosscdfall' σ.1 * pp₁ ^ lcrosscval' σ.1 *
        pp₂ ^ ucrosscdrise' σ.1 *
        qm₁ ^ unestcpeak' σ.1 * qm₂ ^ lnestcdfall' σ.1 * qp₁ ^ lnestcval' σ.1 *
        qp₂ ^ unestcdrise' σ.1 * sₑ ^ epsnest σ.1 * sₒ ^ opsnest σ.1 := by rfl

/-- Variant 12-variable polynomial `P'_n` (§3.5, L4080--4085). -/
def firstPolyVariant (x₁ x₂ y₁ y₂ u₁ u₂ v₁ v₂ wₑ wₒ zₑ zₒ : R) (n : ℕ) : R :=
  ∑ σ : DPerm n,
    x₁ ^ ereccpeak' σ.1 * x₂ ^ eareccdfall' σ.1 * y₁ ^ eareccval' σ.1 * y₂ ^ ereccdrise' σ.1 *
    u₁ ^ nrcpeak' σ.1 * u₂ ^ nrcdfall' σ.1 * v₁ ^ nrcval' σ.1 * v₂ ^ nrcdrise' σ.1 *
    wₑ ^ evennrfix σ.1 * wₒ ^ oddnrfix σ.1 * zₑ ^ evenrar σ.1 * zₒ ^ oddrar σ.1

theorem firstPolyVariant_def (x₁ x₂ y₁ y₂ u₁ u₂ v₁ v₂ wₑ wₒ zₑ zₒ : R) (n : ℕ) :
    firstPolyVariant x₁ x₂ y₁ y₂ u₁ u₂ v₁ v₂ wₑ wₒ zₑ zₒ n =
      ∑ σ : DPerm n,
        x₁ ^ ereccpeak' σ.1 * x₂ ^ eareccdfall' σ.1 * y₁ ^ eareccval' σ.1 * y₂ ^ ereccdrise' σ.1 *
        u₁ ^ nrcpeak' σ.1 * u₂ ^ nrcdfall' σ.1 * v₁ ^ nrcval' σ.1 * v₂ ^ nrcdrise' σ.1 *
        wₑ ^ evennrfix σ.1 * wₒ ^ oddnrfix σ.1 * zₑ ^ evenrar σ.1 * zₒ ^ oddrar σ.1 := by rfl

/-- Randrianarivony--Zeng statistic `lema(σ)`: even values `i` where `σ⁻¹(i)` is a record
(§3.5 Remark, L4103--4117). -/
def rzLema {N : ℕ} (σ : Perm (Fin N)) : ℕ :=
  (Finset.univ.filter fun i : Fin N ↦ IsEvenPos i ∧ IsRecord σ (σ.symm i)).card

/-- Randrianarivony--Zeng statistic `remi(σ)`: even values `i` where `σ⁻¹(i)` is an antirecord
(§3.5 Remark, L4103--4117). -/
def rzRemi {N : ℕ} (σ : Perm (Fin N)) : ℕ :=
  (Finset.univ.filter fun i : Fin N ↦ IsEvenPos i ∧ IsAntirecord σ (σ.symm i)).card

/-- Randrianarivony--Zeng statistic `romi(σ)`: odd values `i` where `σ⁻¹(i)` is an antirecord
(§3.5 Remark, L4103--4117). -/
def rzRomi {N : ℕ} (σ : Perm (Fin N)) : ℕ :=
  (Finset.univ.filter fun i : Fin N ↦ IsOddPos i ∧ IsAntirecord σ (σ.symm i)).card

theorem rzLema_def {N : ℕ} (σ : Perm (Fin N)) :
    rzLema σ = (Finset.univ.filter fun i : Fin N ↦ IsEvenPos i ∧ IsRecord σ (σ.symm i)).card := by
  rfl
theorem rzRemi_def {N : ℕ} (σ : Perm (Fin N)) :
    rzRemi σ =
      (Finset.univ.filter fun i : Fin N ↦ IsEvenPos i ∧ IsAntirecord σ (σ.symm i)).card := by rfl
theorem rzRomi_def {N : ℕ} (σ : Perm (Fin N)) :
    rzRomi σ =
      (Finset.univ.filter fun i : Fin N ↦ IsOddPos i ∧ IsAntirecord σ (σ.symm i)).card := by rfl

/-- Randrianarivony--Zeng 4-variable polynomial `R_n(x, y, x̄, ȳ)` on `DPermO n` (§3.5, L4120).
-/
def randrianarivonyZengPoly (x y xbar ybar : R) (n : ℕ) : R :=
  ∑ σ : DPermO n,
    x ^ rzLema σ.1.1 * y ^ rzRomi σ.1.1 * xbar ^ fixCount σ.1.1 * ybar ^ rzRemi σ.1.1

theorem randrianarivonyZengPoly_def (x y xbar ybar : R) (n : ℕ) :
    randrianarivonyZengPoly x y xbar ybar n =
      ∑ σ : DPermO n,
        x ^ rzLema σ.1.1 * y ^ rzRomi σ.1.1 * xbar ^ fixCount σ.1.1 * ybar ^ rzRemi σ.1.1 := by rfl

/-- Three-variable polynomial `P_n(x, y, λ)` (, §4 & Appendix A, L4143). -/
def xylamPoly (x y lam : R) (n : ℕ) : R :=
  ∑ σ : DPerm n, x ^ arecCount σ.1 * y ^ erecCount σ.1 * lam ^ cycCount σ.1

theorem xylamPoly_def (x y lam : R) (n : ℕ) :
    xylamPoly x y lam n =
      ∑ σ : DPerm n, x ^ arecCount σ.1 * y ^ erecCount σ.1 * lam ^ cycCount σ.1 := by rfl

/-- 13-variable conjectured polynomial `\widehat{P}_n` (, §4.1, L4266--4287). -/
def secondConjPoly (x₁ x₂ y₁ y₂ u₁ u₂ v₁ v₂ wₑ wₒ zₑ zₒ lam : R) (n : ℕ) : R :=
  ∑ σ : DPerm n,
    x₁ ^ eareccpeak σ.1 * x₂ ^ eareccdfall σ.1 * y₁ ^ ereccval σ.1 * y₂ ^ ereccdrise σ.1 *
    u₁ ^ nrcpeak σ.1 * u₂ ^ nrcdfall σ.1 * v₁ ^ nrcval σ.1 * v₂ ^ nrcdrise σ.1 *
    wₑ ^ evennrfix σ.1 * wₒ ^ oddnrfix σ.1 * zₑ ^ evenrar σ.1 * zₒ ^ oddrar σ.1 *
    lam ^ cycCount σ.1

theorem secondConjPoly_def (x₁ x₂ y₁ y₂ u₁ u₂ v₁ v₂ wₑ wₒ zₑ zₒ lam : R) (n : ℕ) :
    secondConjPoly x₁ x₂ y₁ y₂ u₁ u₂ v₁ v₂ wₑ wₒ zₑ zₒ lam n =
      ∑ σ : DPerm n,
        x₁ ^ eareccpeak σ.1 * x₂ ^ eareccdfall σ.1 * y₁ ^ ereccval σ.1 * y₂ ^ ereccdrise σ.1 *
        u₁ ^ nrcpeak σ.1 * u₂ ^ nrcdfall σ.1 * v₁ ^ nrcval σ.1 * v₂ ^ nrcdrise σ.1 *
        wₑ ^ evennrfix σ.1 * wₒ ^ oddnrfix σ.1 * zₑ ^ evenrar σ.1 * zₒ ^ oddrar σ.1 *
        lam ^ cycCount σ.1 := by rfl

/-- 13-variable modified polynomial `\widehat{\widehat{P}}_n` (, §4.1,
L4361--4382). -/
def secondPoly (x₁ x₂ y₁ yhat₂ u₁ u₂ v₁ vhat₂ wₑ wₒ zₑ zₒ lam : R) (n : ℕ) : R :=
  ∑ σ : DPerm n,
    x₁ ^ eareccpeak σ.1 * x₂ ^ eareccdfall σ.1 * y₁ ^ ereccval σ.1 * yhat₂ ^ ereccdrise' σ.1 *
    u₁ ^ nrcpeak σ.1 * u₂ ^ nrcdfall σ.1 * v₁ ^ nrcval σ.1 * vhat₂ ^ nrcdrise' σ.1 *
    wₑ ^ evennrfix σ.1 * wₒ ^ oddnrfix σ.1 * zₑ ^ evenrar σ.1 * zₒ ^ oddrar σ.1 *
    lam ^ cycCount σ.1

theorem secondPoly_def (x₁ x₂ y₁ yhat₂ u₁ u₂ v₁ vhat₂ wₑ wₒ zₑ zₒ lam : R) (n : ℕ) :
    secondPoly x₁ x₂ y₁ yhat₂ u₁ u₂ v₁ vhat₂ wₑ wₒ zₑ zₒ lam n =
      ∑ σ : DPerm n,
        x₁ ^ eareccpeak σ.1 * x₂ ^ eareccdfall σ.1 * y₁ ^ ereccval σ.1 * yhat₂ ^ ereccdrise' σ.1 *
        u₁ ^ nrcpeak σ.1 * u₂ ^ nrcdfall σ.1 * v₁ ^ nrcval σ.1 * vhat₂ ^ nrcdrise' σ.1 *
        wₑ ^ evennrfix σ.1 * wₒ ^ oddnrfix σ.1 * zₑ ^ evenrar σ.1 * zₒ ^ oddrar σ.1 *
        lam ^ cycCount σ.1 := by rfl

/-- Specialized 4-variable cycle-counting polynomial `P^\star_n(x, u, w_e, λ)`
(, §4.1.2, L4487). -/
def secondStarPoly (x u wₑ lam : R) (n : ℕ) : R :=
  ∑ σ : DPerm n,
    x ^ earecCount σ.1 * u ^ (nrcpeak σ.1 + nrcdfall σ.1) * wₑ ^ evenfix σ.1 * lam ^ cycCount σ.1

theorem secondStarPoly_def (x u wₑ lam : R) (n : ℕ) :
    secondStarPoly x u wₑ lam n =
      ∑ σ : DPerm n,
        x ^ earecCount σ.1 * u ^ (nrcpeak σ.1 + nrcdfall σ.1) * wₑ ^ evenfix σ.1 *
        lam ^ cycCount σ.1 := by rfl

/-- 12-variable cycle-valley-minimum polynomial `\widetilde{P}_n` (, §4.1.3,
L4585--4605). -/
noncomputable def secondTildePoly (x₁ x₂ ytilde₁ y₂ u₁ u₂ vtilde₁ v₂ wₑ wₒ zₑ zₒ : R) (n : ℕ) : R :=
  ∑ σ : DPerm n,
    x₁ ^ eareccpeak σ.1 * x₂ ^ eareccdfall σ.1 * ytilde₁ ^ minval σ.1 * y₂ ^ ereccdrise σ.1 *
    u₁ ^ nrcpeak σ.1 * u₂ ^ nrcdfall σ.1 * vtilde₁ ^ nminval σ.1 * v₂ ^ nrcdrise σ.1 *
    wₑ ^ evennrfix σ.1 * wₒ ^ oddnrfix σ.1 * zₑ ^ evenrar σ.1 * zₒ ^ oddrar σ.1

theorem secondTildePoly_def (x₁ x₂ ytilde₁ y₂ u₁ u₂ vtilde₁ v₂ wₑ wₒ zₑ zₒ : R) (n : ℕ) :
    secondTildePoly x₁ x₂ ytilde₁ y₂ u₁ u₂ vtilde₁ v₂ wₑ wₒ zₑ zₒ n =
      ∑ σ : DPerm n,
        x₁ ^ eareccpeak σ.1 * x₂ ^ eareccdfall σ.1 * ytilde₁ ^ minval σ.1 * y₂ ^ ereccdrise σ.1 *
        u₁ ^ nrcpeak σ.1 * u₂ ^ nrcdfall σ.1 * vtilde₁ ^ nminval σ.1 * v₂ ^ nrcdrise σ.1 *
        wₑ ^ evennrfix σ.1 * wₒ ^ oddnrfix σ.1 * zₑ ^ evenrar σ.1 * zₒ ^ oddrar σ.1 := by rfl

/-- Conjectured 8-variable D-cycle polynomial `P^{\mathfrak{DC}}_n` (,
§4.1.4, L4830--4844). -/
def dcycleConjPoly (x₁ x₂ y₁ y₂ u₁ u₂ v₁ v₂ : R) (n : ℕ) : R :=
  ∑ σ : DCycle n,
    x₁ ^ eareccpeak σ.1.1 * x₂ ^ eareccdfall σ.1.1 * y₁ ^ ereccval σ.1.1 * y₂ ^ ereccdrise σ.1.1 *
    u₁ ^ nrcpeak σ.1.1 * u₂ ^ nrcdfall σ.1.1 * v₁ ^ nrcval σ.1.1 * v₂ ^ nrcdrise σ.1.1

theorem dcycleConjPoly_def (x₁ x₂ y₁ y₂ u₁ u₂ v₁ v₂ : R) (n : ℕ) :
    dcycleConjPoly x₁ x₂ y₁ y₂ u₁ u₂ v₁ v₂ n =
      ∑ σ : DCycle n,
        x₁ ^ eareccpeak σ.1.1 * x₂ ^ eareccdfall σ.1.1 * y₁ ^ ereccval σ.1.1 *
        y₂ ^ ereccdrise σ.1.1 * u₁ ^ nrcpeak σ.1.1 * u₂ ^ nrcdfall σ.1.1 *
        v₁ ^ nrcval σ.1.1 * v₂ ^ nrcdrise σ.1.1 := by rfl

/-- 8-variable D-cycle polynomial `\widehat{\widehat{P}}^{\mathfrak{DC}}_n`
(, §4.1.4, L4877--4891). -/
def dcyclePoly (x₁ x₂ y₁ yhat₂ u₁ u₂ v₁ vhat₂ : R) (n : ℕ) : R :=
  ∑ σ : DCycle n,
    x₁ ^ eareccpeak σ.1.1 * x₂ ^ eareccdfall σ.1.1 * y₁ ^ ereccval σ.1.1 *
    yhat₂ ^ ereccdrise' σ.1.1 * u₁ ^ nrcpeak σ.1.1 * u₂ ^ nrcdfall σ.1.1 *
    v₁ ^ nrcval σ.1.1 * vhat₂ ^ nrcdrise' σ.1.1

theorem dcyclePoly_def (x₁ x₂ y₁ yhat₂ u₁ u₂ v₁ vhat₂ : R) (n : ℕ) :
    dcyclePoly x₁ x₂ y₁ yhat₂ u₁ u₂ v₁ vhat₂ n =
      ∑ σ : DCycle n,
        x₁ ^ eareccpeak σ.1.1 * x₂ ^ eareccdfall σ.1.1 * y₁ ^ ereccval σ.1.1 *
        yhat₂ ^ ereccdrise' σ.1.1 * u₁ ^ nrcpeak σ.1.1 * u₂ ^ nrcdfall σ.1.1 *
        v₁ ^ nrcval σ.1.1 * vhat₂ ^ nrcdrise' σ.1.1 := by rfl

/-- 23-variable `(p, q)`-generalized second polynomial `\widehat{\widehat{P}}_n`
(, §4.2, L4976--5019). -/
def secondPqPoly
    (x₁ x₂ y₁ yhat₂ u₁ u₂ v₁ vhat₂ wₑ wₒ zₑ zₒ
      pm₁ pm₂ pp₁ phatp₂ qm₁ qm₂ qp₁ qhatp₂ sₑ sₒ lam : R) (n : ℕ) : R :=
  ∑ σ : DPerm n,
    x₁ ^ eareccpeak σ.1 * x₂ ^ eareccdfall σ.1 * y₁ ^ ereccval σ.1 * yhat₂ ^ ereccdrise' σ.1 *
    u₁ ^ nrcpeak σ.1 * u₂ ^ nrcdfall σ.1 * v₁ ^ nrcval σ.1 * vhat₂ ^ nrcdrise' σ.1 *
    wₑ ^ evennrfix σ.1 * wₒ ^ oddnrfix σ.1 * zₑ ^ evenrar σ.1 * zₒ ^ oddrar σ.1 *
    pm₁ ^ lcrosscpeak σ.1 * pm₂ ^ lcrosscdfall σ.1 * pp₁ ^ ucrosscval σ.1 *
    phatp₂ ^ ucrosscdrise' σ.1 *
    qm₁ ^ lnestcpeak σ.1 * qm₂ ^ lnestcdfall σ.1 * qp₁ ^ unestcval σ.1 *
    qhatp₂ ^ unestcdrise' σ.1 * sₑ ^ epsnest σ.1 * sₒ ^ opsnest σ.1 * lam ^ cycCount σ.1

theorem secondPqPoly_def
    (x₁ x₂ y₁ yhat₂ u₁ u₂ v₁ vhat₂ wₑ wₒ zₑ zₒ
      pm₁ pm₂ pp₁ phatp₂ qm₁ qm₂ qp₁ qhatp₂ sₑ sₒ lam : R) (n : ℕ) :
    secondPqPoly x₁ x₂ y₁ yhat₂ u₁ u₂ v₁ vhat₂ wₑ wₒ zₑ zₒ
      pm₁ pm₂ pp₁ phatp₂ qm₁ qm₂ qp₁ qhatp₂ sₑ sₒ lam n =
      ∑ σ : DPerm n,
        x₁ ^ eareccpeak σ.1 * x₂ ^ eareccdfall σ.1 * y₁ ^ ereccval σ.1 * yhat₂ ^ ereccdrise' σ.1 *
        u₁ ^ nrcpeak σ.1 * u₂ ^ nrcdfall σ.1 * v₁ ^ nrcval σ.1 * vhat₂ ^ nrcdrise' σ.1 *
        wₑ ^ evennrfix σ.1 * wₒ ^ oddnrfix σ.1 * zₑ ^ evenrar σ.1 * zₒ ^ oddrar σ.1 *
        pm₁ ^ lcrosscpeak σ.1 * pm₂ ^ lcrosscdfall σ.1 * pp₁ ^ ucrosscval σ.1 *
        phatp₂ ^ ucrosscdrise' σ.1 *
        qm₁ ^ lnestcpeak σ.1 * qm₂ ^ lnestcdfall σ.1 * qp₁ ^ unestcval σ.1 *
        qhatp₂ ^ unestcdrise' σ.1 * sₑ ^ epsnest σ.1 * sₒ ^ opsnest σ.1 *
        lam ^ cycCount σ.1 := by rfl

/-- Specialized 6-variable `(p, q)` cycle-counting polynomial `P^\star_n(x, u, w_e, p_-, q_-, λ)`
(, §4.2, L5150--5160). -/
def secondStarPqPoly (x u wₑ pm qm lam : R) (n : ℕ) : R :=
  ∑ σ : DPerm n,
    x ^ earecCount σ.1 * u ^ (nrcpeak σ.1 + nrcdfall σ.1) * wₑ ^ evenfix σ.1 *
    pm ^ lcross σ.1 * qm ^ lnest σ.1 * lam ^ cycCount σ.1

theorem secondStarPqPoly_def (x u wₑ pm qm lam : R) (n : ℕ) :
    secondStarPqPoly x u wₑ pm qm lam n =
      ∑ σ : DPerm n,
        x ^ earecCount σ.1 * u ^ (nrcpeak σ.1 + nrcdfall σ.1) * wₑ ^ evenfix σ.1 *
        pm ^ lcross σ.1 * qm ^ lnest σ.1 * lam ^ cycCount σ.1 := by rfl

/-- 16-variable `(p, q)` D-cycle polynomial `\widehat{\widehat{P}}^{\mathfrak{DC}}_n`
( / Corollary 4.9 L5234). -/
def dcyclePqPoly
    (x₁ x₂ y₁ yhat₂ u₁ u₂ v₁ vhat₂ pm₁ pm₂ pp₁ phatp₂ qm₁ qm₂ qp₁ qhatp₂ : R) (n : ℕ) : R :=
  ∑ σ : DCycle n,
    x₁ ^ eareccpeak σ.1.1 * x₂ ^ eareccdfall σ.1.1 * y₁ ^ ereccval σ.1.1 *
    yhat₂ ^ ereccdrise' σ.1.1 * u₁ ^ nrcpeak σ.1.1 * u₂ ^ nrcdfall σ.1.1 *
    v₁ ^ nrcval σ.1.1 * vhat₂ ^ nrcdrise' σ.1.1 *
    pm₁ ^ lcrosscpeak σ.1.1 * pm₂ ^ lcrosscdfall σ.1.1 * pp₁ ^ ucrosscval σ.1.1 *
    phatp₂ ^ ucrosscdrise' σ.1.1 *
    qm₁ ^ lnestcpeak σ.1.1 * qm₂ ^ lnestcdfall σ.1.1 * qp₁ ^ unestcval σ.1.1 *
    qhatp₂ ^ unestcdrise' σ.1.1

theorem dcyclePqPoly_def
    (x₁ x₂ y₁ yhat₂ u₁ u₂ v₁ vhat₂ pm₁ pm₂ pp₁ phatp₂ qm₁ qm₂ qp₁ qhatp₂ : R) (n : ℕ) :
    dcyclePqPoly x₁ x₂ y₁ yhat₂ u₁ u₂ v₁ vhat₂ pm₁ pm₂ pp₁ phatp₂ qm₁ qm₂ qp₁ qhatp₂ n =
      ∑ σ : DCycle n,
        x₁ ^ eareccpeak σ.1.1 * x₂ ^ eareccdfall σ.1.1 * y₁ ^ ereccval σ.1.1 *
        yhat₂ ^ ereccdrise' σ.1.1 * u₁ ^ nrcpeak σ.1.1 * u₂ ^ nrcdfall σ.1.1 *
        v₁ ^ nrcval σ.1.1 * vhat₂ ^ nrcdrise' σ.1.1 *
        pm₁ ^ lcrosscpeak σ.1.1 * pm₂ ^ lcrosscdfall σ.1.1 * pp₁ ^ ucrosscval σ.1.1 *
        phatp₂ ^ ucrosscdrise' σ.1.1 *
        qm₁ ^ lnestcpeak σ.1.1 * qm₂ ^ lnestcdfall σ.1.1 * qp₁ ^ unestcval σ.1.1 *
        qhatp₂ ^ unestcdrise' σ.1.1 := by rfl

/-- Second master polynomial `\widehat{\widehat{Q}}_n(\bsfa, \bsfb, \bsfc, \bsfd, \bsfe, \bsff, λ)`
(, §4.3, L5274--5299). -/
def secondMasterPoly (a : ℕ → R) (b c d : ℕ → ℕ → R) (e f : ℕ → R) (lam : R) (n : ℕ) : R :=
  ∑ σ : DPerm n,
    lam ^ cycCount σ.1 *
    (∏ i ∈ cvalSet σ.1, a (ucrossAt σ.1 i + unestAt σ.1 i)) *
    (∏ i ∈ cpeakSet σ.1, b (lcrossAt σ.1 i) (lnestAt σ.1 i)) *
    (∏ i ∈ cdfallSet σ.1, c (lcrossAt σ.1 i) (lnestAt σ.1 i)) *
    (∏ i ∈ cdriseSet σ.1, d (ucrossAt' σ.1 i) (unestAt' σ.1 i)) *
    (∏ i ∈ evenFixSet σ.1, e (psnestAt σ.1 i)) *
    (∏ i ∈ oddFixSet σ.1, f (psnestAt σ.1 i))

theorem secondMasterPoly_def (a : ℕ → R) (b c d : ℕ → ℕ → R) (e f : ℕ → R) (lam : R) (n : ℕ) :
    secondMasterPoly a b c d e f lam n =
      ∑ σ : DPerm n,
        lam ^ cycCount σ.1 *
        (∏ i ∈ cvalSet σ.1, a (ucrossAt σ.1 i + unestAt σ.1 i)) *
        (∏ i ∈ cpeakSet σ.1, b (lcrossAt σ.1 i) (lnestAt σ.1 i)) *
        (∏ i ∈ cdfallSet σ.1, c (lcrossAt σ.1 i) (lnestAt σ.1 i)) *
        (∏ i ∈ cdriseSet σ.1, d (ucrossAt' σ.1 i) (unestAt' σ.1 i)) *
        (∏ i ∈ evenFixSet σ.1, e (psnestAt σ.1 i)) *
        (∏ i ∈ oddFixSet σ.1, f (psnestAt σ.1 i)) := by rfl

/-! ### Specialization bridges between generating polynomials -/

theorem firstPoly_eq_firstPqPoly (x₁ x₂ y₁ y₂ u₁ u₂ v₁ v₂ wₑ wₒ zₑ zₒ : R) (n : ℕ) :
    firstPoly x₁ x₂ y₁ y₂ u₁ u₂ v₁ v₂ wₑ wₒ zₑ zₒ n =
      firstPqPoly x₁ x₂ y₁ y₂ u₁ u₂ v₁ v₂ wₑ wₒ zₑ zₒ 1 1 1 1 1 1 1 1 1 1 n := by
  simp [firstPoly_def, firstPqPoly_def]

theorem firstPolyVariant_eq_firstPqPolyVariant (x₁ x₂ y₁ y₂ u₁ u₂ v₁ v₂ wₑ wₒ zₑ zₒ : R) (n : ℕ) :
    firstPolyVariant x₁ x₂ y₁ y₂ u₁ u₂ v₁ v₂ wₑ wₒ zₑ zₒ n =
      firstPqPolyVariant x₁ x₂ y₁ y₂ u₁ u₂ v₁ v₂ wₑ wₒ zₑ zₒ 1 1 1 1 1 1 1 1 1 1 n := by
  simp [firstPolyVariant_def, firstPqPolyVariant_def]

theorem firstStarPoly_eq_firstStarPqPoly (x u wₑ : R) (n : ℕ) :
    firstStarPoly x u wₑ n = firstStarPqPoly x u wₑ 1 1 n := by
  simp [firstStarPoly_def, firstStarPqPoly_def]

theorem firstStarPqPoly_eq_firstPqPoly (x u wₑ pm qm : R) (n : ℕ) :
    firstStarPqPoly x u wₑ pm qm n =
      firstPqPoly x x 1 1 u u 1 1 wₑ 1 wₑ 1 pm pm 1 1 qm qm 1 1 1 1 n := by
  rw [firstStarPqPoly_def, firstPqPoly_def]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [earecCount_eq_add, evenfix_eq_add, lcross_eq_add, lnest_eq_add]
  simp only [one_pow, mul_one, pow_add]; ring

theorem secondPoly_eq_secondPqPoly
    (x₁ x₂ y₁ yhat₂ u₁ u₂ v₁ vhat₂ wₑ wₒ zₑ zₒ lam : R) (n : ℕ) :
    secondPoly x₁ x₂ y₁ yhat₂ u₁ u₂ v₁ vhat₂ wₑ wₒ zₑ zₒ lam n =
      secondPqPoly x₁ x₂ y₁ yhat₂ u₁ u₂ v₁ vhat₂ wₑ wₒ zₑ zₒ 1 1 1 1 1 1 1 1 1 1 lam n := by
  simp [secondPoly_def, secondPqPoly_def]

theorem secondStarPoly_eq_secondStarPqPoly (x u wₑ lam : R) (n : ℕ) :
    secondStarPoly x u wₑ lam n = secondStarPqPoly x u wₑ 1 1 lam n := by
  simp [secondStarPoly_def, secondStarPqPoly_def]

theorem secondStarPqPoly_eq_secondPqPoly (x u wₑ pm qm lam : R) (n : ℕ) :
    secondStarPqPoly x u wₑ pm qm lam n =
      secondPqPoly x x 1 1 u u 1 1 wₑ 1 wₑ 1 pm pm 1 1 qm qm 1 1 1 1 lam n := by
  rw [secondStarPqPoly_def, secondPqPoly_def]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [earecCount_eq_add, evenfix_eq_add, lcross_eq_add, lnest_eq_add]
  simp only [one_pow, mul_one, pow_add]; ring

theorem dcyclePoly_eq_dcyclePqPoly (x₁ x₂ y₁ yhat₂ u₁ u₂ v₁ vhat₂ : R) (n : ℕ) :
    dcyclePoly x₁ x₂ y₁ yhat₂ u₁ u₂ v₁ vhat₂ n =
      dcyclePqPoly x₁ x₂ y₁ yhat₂ u₁ u₂ v₁ vhat₂ 1 1 1 1 1 1 1 1 n := by
  simp [dcyclePoly_def, dcyclePqPoly_def]

theorem xylamPoly_eq_secondConjPoly (x y lam : R) (n : ℕ) :
    xylamPoly x y lam n = secondConjPoly x x y y 1 1 1 1 1 1 x x lam n := by
  rw [xylamPoly_def, secondConjPoly_def]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [arecCount_eq_earec_add_rar, earecCount_eq_add, erecCount_eq_add]
  simp only [one_pow, mul_one, pow_add]; ring

/-- Remark after Theorem 3.13 (§3.5, L4090--4133): Randrianarivony and Zeng's 4-variable polynomial
`R_n(x, y, x̄, ȳ)` on D-o-semiderangements equals `P'_n` specialized to `x₁ = x`, `x₂ = ȳ`,
`y₁ = y`, `wₑ = x̄`, `wₒ = zₒ = 0`, and all remaining variables equal to `1`. -/
theorem randrianarivonyZengPoly_eq_firstPqPolyVariant (x y xbar ybar : R) (n : ℕ) :
    randrianarivonyZengPoly x y xbar ybar n =
      firstPqPolyVariant x ybar y 1 1 1 1 1 xbar 0 1 0 1 1 1 1 1 1 1 1 1 1 n := by
  rw [randrianarivonyZengPoly_def, firstPqPolyVariant_def]
  simp only [one_pow, mul_one]
  have hvanish : ∑ σ ∈ (Finset.univ : Finset (DPerm n)),
      x ^ ereccpeak' σ.1 * ybar ^ eareccdfall' σ.1 * y ^ eareccval' σ.1 *
        xbar ^ evennrfix σ.1 * 0 ^ oddnrfix σ.1 * 0 ^ oddrar σ.1 =
      ∑ σ ∈ Finset.univ.filter (fun σ : DPerm n ↦ IsOSemiderangement σ.1),
        x ^ ereccpeak' σ.1 * ybar ^ eareccdfall' σ.1 * y ^ eareccval' σ.1 *
          xbar ^ evennrfix σ.1 * 0 ^ oddnrfix σ.1 * 0 ^ oddrar σ.1 := by
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun σ _ hnot ↦ ?_
    have hnot_o : ¬ IsOSemiderangement σ.1 := fun ho ↦ hnot (Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, ho⟩)
    rw [isOSemiderangement_def] at hnot_o
    push Not at hnot_o
    obtain ⟨i, hi_odd, hi_fix⟩ := hnot_o
    have hpos : 0 < oddfix σ.1 := by
      rw [oddfix_def]; exact Finset.card_pos.mpr ⟨i, (mem_oddFixSet σ.1 i).mpr ⟨hi_fix, hi_odd⟩⟩
    rw [oddfix_eq_add] at hpos
    by_cases h1 : oddnrfix σ.1 = 0
    · have h2 : oddrar σ.1 ≠ 0 := by omega
      simp [zero_pow h2]
    · simp [zero_pow h1]
  rw [hvanish]
  refine Finset.sum_bij (fun (σ : DPermO n) _ ↦ σ.1) ?_ ?_ ?_ ?_
  · intro σ _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, σ.2⟩
  · intro _ _ _ _ h; exact Subtype.ext h
  · intro σ hσ; exact ⟨⟨σ, (Finset.mem_filter.mp hσ).2⟩, Finset.mem_univ _, rfl⟩
  · intro σ _
    have hpure := (isPurePerm_def σ.1.1).mp (dperm_isPurePerm_of_isOSemiderangement σ.1 σ.2)
    have hd := (isDPerm_def σ.1.1).mp σ.1.2
    have hoddfix : oddfix σ.1.1 = 0 := by
      rw [oddfix_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro i hi; rw [mem_oddFixSet] at hi; exact (isOSemiderangement_def _).mp σ.2 i hi.2 hi.1
    have hoddrar : oddrar σ.1.1 = 0 := by have := oddfix_eq_add σ.1.1; omega
    have hoddnrfix : oddnrfix σ.1.1 = 0 := by have := oddfix_eq_add σ.1.1; omega
    have hfix_eq : fixCount σ.1.1 = evennrfix σ.1.1 := by
      have htot : fixCount σ.1.1 = evenfix σ.1.1 + oddfix σ.1.1 := by
        rw [fixCount_def, evenfix_def, oddfix_def, ← Finset.card_union_of_disjoint]
        · congr 1; ext i; simp only [mem_fixSet, Finset.mem_union, mem_evenFixSet, mem_oddFixSet]
          exact ⟨fun hf ↦ (isOddPos_or_isEvenPos i).elim (fun ho ↦ Or.inr ⟨hf, ho⟩)
            (fun he ↦ Or.inl ⟨hf, he⟩), fun h ↦ h.elim And.left And.left⟩
        · rw [Finset.disjoint_iff_ne]; intro i hi j hj heq; subst heq
          exact not_isOddPos_and_isEvenPos i ⟨((mem_oddFixSet _ i).mp hj).2,
            ((mem_evenFixSet _ i).mp hi).2⟩
      have hev := evenfix_eq_add σ.1.1
      have hevenrar : evenrar σ.1.1 = 0 := by rw [dperm_evenrar_eq_oddrar σ.1, hoddrar]
      omega
    have hno_rec_fix : ∀ j : Fin (2 * n), IsRecord σ.1.1 j → j < σ.1.1 j := fun j hr ↦
      lt_apply_of_isExclRecord σ.1.1 ((isExclRecord_iff σ.1.1 j).mpr
        ⟨hr, fun har ↦ hpure j ((isRecordAntirecord_iff σ.1.1 j).mpr ⟨hr, har⟩)⟩)
    have hno_arec_fix : ∀ j : Fin (2 * n), IsAntirecord σ.1.1 j → σ.1.1 j < j := fun j ha ↦
      apply_lt_of_isExclAntirecord σ.1.1 ((isExclAntirecord_iff σ.1.1 j).mpr
        ⟨ha, fun hr ↦ hpure j ((isRecordAntirecord_iff σ.1.1 j).mpr ⟨hr, ha⟩)⟩)
    have hlema : rzLema σ.1.1 = ereccpeak' σ.1.1 := by
      rw [rzLema_def, ereccpeak'_def]; congr 1; ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, isCyclePeak_iff]
      refine ⟨fun ⟨he, hr⟩ ↦ ?_, fun ⟨⟨_, h2⟩, hr⟩ ↦ ⟨isEvenPos_of_apply_lt σ.1.2 h2, hr⟩⟩
      have h1 : σ.1.1.symm i < i := by simpa using hno_rec_fix (σ.1.1.symm i) hr
      have hne : σ.1.1 i ≠ i := fun h ↦ ne_of_lt h1 ((σ.1.1.symm_apply_eq).mpr h.symm)
      exact ⟨⟨h1, lt_of_le_of_ne ((hd i).2 he) hne⟩, hr⟩
    have hremi : rzRemi σ.1.1 = eareccdfall' σ.1.1 := by
      rw [rzRemi_def, eareccdfall'_def]; congr 1; ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, isCycleDoubleFall_iff]
      refine ⟨fun ⟨he, ha⟩ ↦ ?_, fun ⟨⟨_, h2⟩, ha⟩ ↦ ⟨isEvenPos_of_apply_lt σ.1.2 h2, ha⟩⟩
      have h1 : i < σ.1.1.symm i := by simpa using hno_arec_fix (σ.1.1.symm i) ha
      have hne : σ.1.1 i ≠ i := fun h ↦ ne_of_gt h1 ((σ.1.1.symm_apply_eq).mpr h.symm)
      exact ⟨⟨h1, lt_of_le_of_ne ((hd i).2 he) hne⟩, ha⟩
    have hromi : rzRomi σ.1.1 = eareccval' σ.1.1 := by
      rw [rzRomi_def, eareccval'_def]; congr 1; ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, isCycleValley_iff]
      refine ⟨fun ⟨ho, ha⟩ ↦ ?_, fun ⟨⟨_, h2⟩, ha⟩ ↦ ⟨isOddPos_of_lt_apply σ.1.2 h2, ha⟩⟩
      have h1 : i < σ.1.1.symm i := by simpa using hno_arec_fix (σ.1.1.symm i) ha
      have hne : σ.1.1 i ≠ i := fun h ↦ ne_of_gt h1 ((σ.1.1.symm_apply_eq).mpr h.symm)
      exact ⟨⟨h1, lt_of_le_of_ne ((hd i).1 ho) hne.symm⟩, ha⟩
    rw [hoddrar, hoddnrfix, hfix_eq, hlema, hremi, hromi]
    simp only [pow_zero, mul_one]; ring

end Polynomials

end

end Papers.arxiv_2212_07232
