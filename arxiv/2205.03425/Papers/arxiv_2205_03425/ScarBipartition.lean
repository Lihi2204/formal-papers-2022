module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhao Zhang, Giuseppe Mussardo, "Hidden
   Bethe states in a partially integrable model", arXiv:2205.03425 (v1),
   https://arxiv.org/abs/2205.03425v1, DOI: https://doi.org/10.1103/PhysRevB.106.134420. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_03425.SiteBipartition

/-!
# Bipartite Splitting of Maximally Antisymmetrized Scar Basis Kets

Formalization of the half-chain basis decomposition of `scarBasisKet` from Section V.B
(`\label{sec:entropy}`, lines 496–501) of Zhang and Mussardo (`arXiv:2205.03425v1`) under standard
Lean axioms:

- Background permutation shuffles `bgSplitPerm` (via `splitPerm (bgSiteEquiv l n nA h)`) and
  half-chain background color embeddings `leftBgColors`, `rightBgColors`.
- Normalized half-chain scar basis kets `leftScarKet`, `rightScarKet` and mutual orthonormality
  across all left particle counts `nA`, background color subsets `C`, and subsystem configurations
  (`orthonormal_leftScarKet`, `orthonormal_rightScarKet`).
- Exact bipartite expansion `scarBasisKet_joinSiteConfig` of `(1 / √(2l - n)!) |joinSiteConfig⟩`.

## Main declarations

- `bgSplitPerm`, `leftBgColors`, `leftBgColors_zero`, `leftBgColors_succ`, `rightBgColors`,
  `rightBgColors_zero`, `rightBgColors_succ`.
- `leftScarKet`, `rightScarKet`, `orthonormal_leftScarKet`, `orthonormal_rightScarKet`,
  `scarBasisKet_joinSiteConfig`.

## Source correspondence

- Source: `AFMXXZPRB2nd.tex` (`arXiv:2205.03425v1`), Section V.B
  (`\label{sec:entropy}`, lines 496–501).

## Formalization notes

None in this module.
-/

public section

namespace Papers.arxiv_2205_03425

/-- Canonical shuffle permutation in $\mathfrak{S}_{2l - n}$ mapping the left background indices
onto `C` and the right background indices onto `Cᶜ`. -/
noncomputable def bgSplitPerm (l n nA : ℕ) (h : nA ∈ validLeftCountSet l n)
    (C : Finset.powersetCard (l - nA) (Finset.univ : Finset (Fin (2 * l - n)))) :
    Equiv.Perm (Fin (2 * l - n)) :=
  splitPerm (bgSiteEquiv l n nA h) C

/-- Restricted left-half color embedding `Fin ((l - nA) + 1) ↪ Fin N` selecting `colors 0` and
the `l - nA` background colors in `C`. -/
def leftBgColors {l N n : ℕ} (colors : Fin ((2 * l - n) + 1) ↪ Fin N) {nA : ℕ}
    (C : Finset.powersetCard (l - nA) (Finset.univ : Finset (Fin (2 * l - n)))) :
    Fin ((l - nA) + 1) ↪ Fin N where
  toFun := Fin.cases (colors 0) fun p ↦
    colors (Fin.succ (C.1.orderEmbOfFin (Finset.mem_powersetCard.mp C.2).2 p))
  inj' a b hab := by
    refine Fin.cases (fun b hab ↦ ?_) (fun p b hab ↦ ?_) a b hab
    · refine Fin.cases (fun _ ↦ rfl) (fun q h0 ↦ ?_) b hab
      simp only [Fin.cases_zero, Fin.cases_succ, colors.apply_eq_iff_eq] at h0
      exact False.elim (Fin.succ_ne_zero _ h0.symm)
    · refine Fin.cases (fun h0 ↦ ?_) (fun q hpq ↦ ?_) b hab
      · simp only [Fin.cases_zero, Fin.cases_succ, colors.apply_eq_iff_eq] at h0
        exact False.elim (Fin.succ_ne_zero _ h0)
      · simp only [Fin.cases_succ, colors.apply_eq_iff_eq, Fin.succ_inj] at hpq
        congr 1
        exact (C.1.orderEmbOfFin (Finset.mem_powersetCard.mp C.2).2).injective hpq

@[simp]
theorem leftBgColors_zero {l N n : ℕ} (colors : Fin ((2 * l - n) + 1) ↪ Fin N) {nA : ℕ}
    (C : Finset.powersetCard (l - nA) (Finset.univ : Finset (Fin (2 * l - n)))) :
    leftBgColors colors C 0 = colors 0 := by
  rfl

@[simp]
theorem leftBgColors_succ {l N n : ℕ} (colors : Fin ((2 * l - n) + 1) ↪ Fin N) {nA : ℕ}
    (C : Finset.powersetCard (l - nA) (Finset.univ : Finset (Fin (2 * l - n))))
    (p : Fin (l - nA)) :
    leftBgColors colors C (Fin.succ p) =
      colors (Fin.succ (C.1.orderEmbOfFin (Finset.mem_powersetCard.mp C.2).2 p)) := by
  rfl

/-- Restricted right-half color embedding `Fin ((l - (n - nA)) + 1) ↪ Fin N` selecting `colors 0`
and the `l - (n - nA)` complementary background colors in `Cᶜ`. -/
def rightBgColors {l N n : ℕ} (colors : Fin ((2 * l - n) + 1) ↪ Fin N) {nA : ℕ}
    (h : nA ∈ validLeftCountSet l n)
    (C : Finset.powersetCard (l - nA) (Finset.univ : Finset (Fin (2 * l - n)))) :
    Fin ((l - (n - nA)) + 1) ↪ Fin N where
  toFun := Fin.cases (colors 0) fun q ↦
    colors (Fin.succ (C.1ᶜ.orderEmbOfFin (card_finset_compl_of_equiv (bgSiteEquiv l n nA h) C) q))
  inj' a b hab := by
    refine Fin.cases (fun b hab ↦ ?_) (fun p b hab ↦ ?_) a b hab
    · refine Fin.cases (fun _ ↦ rfl) (fun q h0 ↦ ?_) b hab
      simp only [Fin.cases_zero, Fin.cases_succ, colors.apply_eq_iff_eq] at h0
      exact False.elim (Fin.succ_ne_zero _ h0.symm)
    · refine Fin.cases (fun h0 ↦ ?_) (fun q hpq ↦ ?_) b hab
      · simp only [Fin.cases_zero, Fin.cases_succ, colors.apply_eq_iff_eq] at h0
        exact False.elim (Fin.succ_ne_zero _ h0)
      · simp only [Fin.cases_succ, colors.apply_eq_iff_eq, Fin.succ_inj] at hpq
        congr 1
        exact (C.1ᶜ.orderEmbOfFin _).injective hpq

@[simp]
theorem rightBgColors_zero {l N n : ℕ} (colors : Fin ((2 * l - n) + 1) ↪ Fin N) {nA : ℕ}
    (h : nA ∈ validLeftCountSet l n)
    (C : Finset.powersetCard (l - nA) (Finset.univ : Finset (Fin (2 * l - n)))) :
    rightBgColors colors h C 0 = colors 0 := by
  rfl

@[simp]
theorem rightBgColors_succ {l N n : ℕ} (colors : Fin ((2 * l - n) + 1) ↪ Fin N) {nA : ℕ}
    (h : nA ∈ validLeftCountSet l n)
    (C : Finset.powersetCard (l - nA) (Finset.univ : Finset (Fin (2 * l - n))))
    (q : Fin (l - (n - nA))) :
    rightBgColors colors h C (Fin.succ q) =
      colors (Fin.succ
        (C.1ᶜ.orderEmbOfFin (card_finset_compl_of_equiv (bgSiteEquiv l n nA h) C) q)) := by
  rfl

/-- Normalized half-chain left scar basis ket on `Fin l` for `(nA, C, IA)`. -/
noncomputable def leftScarKet (l N n : ℕ) (colors : Fin ((2 * l - n) + 1) ↪ Fin N)
    (nA : validLeftCountSet l n)
    (C : Finset.powersetCard (l - nA.1) (Finset.univ : Finset (Fin (2 * l - n))))
    (IA : SiteConfig l nA.1) : SpinChainSpace l N :=
  (((Nat.factorial (l - nA.1) : ℝ)⁻¹.sqrt : ℝ) : ℂ) •
    scarBasisKet (leftBgColors colors C) IA

/-- Normalized half-chain right scar basis ket on `Fin l` for `(nA, C, IB)`. -/
noncomputable def rightScarKet (l N n : ℕ) (colors : Fin ((2 * l - n) + 1) ↪ Fin N)
    (nA : validLeftCountSet l n)
    (C : Finset.powersetCard (l - nA.1) (Finset.univ : Finset (Fin (2 * l - n))))
    (IB : SiteConfig l (n - nA.1)) : SpinChainSpace l N :=
  (((Nat.factorial (l - (n - nA.1)) : ℝ)⁻¹.sqrt : ℝ) : ℂ) •
    scarBasisKet (rightBgColors colors nA.2 C) IB

private lemma inner_scarBasisKet_eq_zero_of_disjoint {l N n₁ n₂ : ℕ}
    (c₁ : Fin ((l - n₁) + 1) ↪ Fin N) (c₂ : Fin ((l - n₂) + 1) ↪ Fin N)
    (I₁ : SiteConfig l n₁) (I₂ : SiteConfig l n₂)
    (hdiff : ∀ σ₁ : Equiv.Perm (Fin (l - n₁)), ∀ σ₂ : Equiv.Perm (Fin (l - n₂)),
      scarConfig c₁ I₁ σ₁ ≠ scarConfig c₂ I₂ σ₂) :
    inner ℂ (scarBasisKet c₁ I₁) (scarBasisKet c₂ I₂) = 0 := by
  classical
  simp only [scarBasisKet_def, sum_inner, inner_sum, inner_smul_left, inner_smul_right,
    inner_basisKet]
  exact Finset.sum_eq_zero fun σ₂ _ ↦ mul_eq_zero_of_right _ (Finset.sum_eq_zero fun σ₁ _ ↦ by
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h (hdiff σ₁ σ₂), mul_zero])

/-- The left half-chain scar kets `leftScarKet` are orthonormal across all `(nA, C, IA)`. -/
theorem orthonormal_leftScarKet (l N n : ℕ) (colors : Fin ((2 * l - n) + 1) ↪ Fin N) :
    Orthonormal ℂ
      (fun p : (Σ s : (Σ nA : validLeftCountSet l n,
          Finset.powersetCard (l - nA.1) (Finset.univ : Finset (Fin (2 * l - n)))),
          SiteConfig l s.1.1) ↦
        leftScarKet l N n colors p.1.1 p.1.2 p.2) := by
  classical
  rw [orthonormal_iff_ite]
  rintro ⟨⟨nA₁, C₁⟩, IA₁⟩ ⟨⟨nA₂, C₂⟩, IA₂⟩
  rw [leftScarKet, leftScarKet, inner_smul_left, inner_smul_right, Complex.conj_ofReal]
  by_cases hnA : nA₁ = nA₂
  · subst hnA
    by_cases hC : C₁ = C₂
    · subst hC
      by_cases hIA : IA₁ = IA₂
      · subst hIA
        rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h, inner_scarBasisKet_self, ← mul_assoc,
          ← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity),
          Complex.ofReal_inv, Complex.ofReal_natCast,
          inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))]
      · have hne : (⟨⟨nA₁, C₁⟩, IA₁⟩ :
            Σ s : (Σ nA : validLeftCountSet l n,
              Finset.powersetCard (l - nA.1) (Finset.univ : Finset (Fin (2 * l - n)))),
              SiteConfig l s.1.1) ≠ ⟨⟨nA₁, C₁⟩, IA₂⟩ := fun h ↦
          hIA (eq_of_heq (Sigma.ext_iff.mp h).2)
        rw [inner_scarBasisKet_of_ne _ hIA, mul_zero, mul_zero,
          ite_eq_right_iff.mpr fun h ↦ absurd h hne]
    · have hne : (⟨⟨nA₁, C₁⟩, IA₁⟩ :
          Σ s : (Σ nA : validLeftCountSet l n,
            Finset.powersetCard (l - nA.1) (Finset.univ : Finset (Fin (2 * l - n)))),
            SiteConfig l s.1.1) ≠ ⟨⟨nA₁, C₂⟩, IA₂⟩ := fun h ↦
        hC (eq_of_heq (Sigma.ext_iff.mp (Sigma.ext_iff.mp h).1).2)
      have hsub : ¬ C₁.1 ⊆ C₂.1 := by
        intro hsub
        apply hC; apply Subtype.ext
        have hc1 := (Finset.mem_powersetCard.mp C₁.2).2
        have hc2 := (Finset.mem_powersetCard.mp C₂.2).2
        exact Finset.eq_of_subset_of_card_le hsub (by omega)
      obtain ⟨k, hk1, hk2⟩ := Finset.not_subset.mp hsub
      have hk1' : ∃ p : Fin (l - nA₁.1),
          C₁.1.orderEmbOfFin (Finset.mem_powersetCard.mp C₁.2).2 p = k := by
        let e := C₁.1.orderIsoOfFin (Finset.mem_powersetCard.mp C₁.2).2
        exact ⟨e.symm ⟨k, hk1⟩, by
          rw [← Finset.coe_orderIsoOfFin_apply]
          exact congrArg Subtype.val (e.apply_symm_apply ⟨k, hk1⟩)⟩
      obtain ⟨p, hp⟩ := hk1'
      have hnot : colors (Fin.succ k) ∉ Set.range (leftBgColors colors C₂) := by
        rintro ⟨a, ha⟩
        refine Fin.cases (fun ha ↦ ?_) (fun q ha ↦ ?_) a ha
        · rw [leftBgColors_zero, colors.apply_eq_iff_eq] at ha
          exact Fin.succ_ne_zero k ha.symm
        · rw [leftBgColors_succ, colors.apply_eq_iff_eq, Fin.succ_inj] at ha
          exact hk2 (ha ▸ Finset.orderEmbOfFin_mem C₂.1 _ q)
      have hzero := inner_scarBasisKet_eq_zero_of_disjoint (leftBgColors colors C₁)
        (leftBgColors colors C₂) IA₁ IA₂ fun σ₁ σ₂ heq ↦ by
          have hc := congrArg (colorCount (colors (Fin.succ k))) heq
          have h1 : colorCount (colors (Fin.succ k))
              (scarConfig (leftBgColors colors C₁) IA₁ σ₁) = 1 := by
            rw [← hp, ← leftBgColors_succ colors C₁ p, colorCount_scarConfig_succ]
          have h2 : colorCount (colors (Fin.succ k))
              (scarConfig (leftBgColors colors C₂) IA₂ σ₂) = 0 :=
            colorCount_scarConfig_of_notMem_range _ _ _ hnot
          omega
      rw [hzero, mul_zero, mul_zero, ite_eq_right_iff.mpr fun h ↦ absurd h hne]
  · have hne : (⟨⟨nA₁, C₁⟩, IA₁⟩ :
        Σ s : (Σ nA : validLeftCountSet l n,
          Finset.powersetCard (l - nA.1) (Finset.univ : Finset (Fin (2 * l - n)))),
          SiteConfig l s.1.1) ≠ ⟨⟨nA₂, C₂⟩, IA₂⟩ := fun h ↦
      hnA (congrArg Sigma.fst (Sigma.ext_iff.mp h).1)
    have hzero := inner_scarBasisKet_eq_zero_of_disjoint (leftBgColors colors C₁)
      (leftBgColors colors C₂) IA₁ IA₂ fun σ₁ σ₂ heq ↦ by
        have hc := congrArg (colorCount (colors 0)) heq
        rw [← leftBgColors_zero colors C₁, colorCount_scarConfig_zero,
          leftBgColors_zero, ← leftBgColors_zero colors C₂, colorCount_scarConfig_zero] at hc
        exact hnA (Subtype.ext hc)
    rw [hzero, mul_zero, mul_zero, ite_eq_right_iff.mpr fun h ↦ absurd h hne]

/-- The right half-chain scar kets `rightScarKet` are orthonormal across all `(nA, C, IB)`. -/
theorem orthonormal_rightScarKet (l N n : ℕ) (colors : Fin ((2 * l - n) + 1) ↪ Fin N) :
    Orthonormal ℂ
      (fun q : (Σ s : (Σ nA : validLeftCountSet l n,
          Finset.powersetCard (l - nA.1) (Finset.univ : Finset (Fin (2 * l - n)))),
          SiteConfig l (n - s.1.1)) ↦
        rightScarKet l N n colors q.1.1 q.1.2 q.2) := by
  classical
  rw [orthonormal_iff_ite]
  rintro ⟨⟨nA₁, C₁⟩, IB₁⟩ ⟨⟨nA₂, C₂⟩, IB₂⟩
  rw [rightScarKet, rightScarKet, inner_smul_left, inner_smul_right, Complex.conj_ofReal]
  by_cases hnA : nA₁ = nA₂
  · subst hnA
    by_cases hC : C₁ = C₂
    · subst hC
      by_cases hIB : IB₁ = IB₂
      · subst hIB
        rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h, inner_scarBasisKet_self, ← mul_assoc,
          ← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity),
          Complex.ofReal_inv, Complex.ofReal_natCast,
          inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))]
      · have hne : (⟨⟨nA₁, C₁⟩, IB₁⟩ :
            Σ s : (Σ nA : validLeftCountSet l n,
              Finset.powersetCard (l - nA.1) (Finset.univ : Finset (Fin (2 * l - n)))),
              SiteConfig l (n - s.1.1)) ≠ ⟨⟨nA₁, C₁⟩, IB₂⟩ := fun h ↦
          hIB (eq_of_heq (Sigma.ext_iff.mp h).2)
        rw [inner_scarBasisKet_of_ne _ hIB, mul_zero, mul_zero,
          ite_eq_right_iff.mpr fun h ↦ absurd h hne]
    · have hne : (⟨⟨nA₁, C₁⟩, IB₁⟩ :
          Σ s : (Σ nA : validLeftCountSet l n,
            Finset.powersetCard (l - nA.1) (Finset.univ : Finset (Fin (2 * l - n)))),
            SiteConfig l (n - s.1.1)) ≠ ⟨⟨nA₁, C₂⟩, IB₂⟩ := fun h ↦
        hC (eq_of_heq (Sigma.ext_iff.mp (Sigma.ext_iff.mp h).1).2)
      have hCc1 := card_finset_compl_of_equiv (bgSiteEquiv l n nA₁.1 nA₁.2) C₁
      have hCc2 := card_finset_compl_of_equiv (bgSiteEquiv l n nA₁.1 nA₁.2) C₂
      have hsub : ¬ C₁.1ᶜ ⊆ C₂.1ᶜ := by
        intro hsub
        exact hC (Subtype.ext (compl_injective (Finset.eq_of_subset_of_card_le hsub (by omega))))
      obtain ⟨k, hk1, hk2⟩ := Finset.not_subset.mp hsub
      have hk1' : ∃ q : Fin (l - (n - nA₁.1)),
          C₁.1ᶜ.orderEmbOfFin hCc1 q = k := by
        let e := C₁.1ᶜ.orderIsoOfFin hCc1
        exact ⟨e.symm ⟨k, hk1⟩, by
          rw [← Finset.coe_orderIsoOfFin_apply]
          exact congrArg Subtype.val (e.apply_symm_apply ⟨k, hk1⟩)⟩
      obtain ⟨q, hq⟩ := hk1'
      have hnot : colors (Fin.succ k) ∉ Set.range (rightBgColors colors nA₁.2 C₂) := by
        rintro ⟨a, ha⟩
        refine Fin.cases (fun ha ↦ ?_) (fun q' ha ↦ ?_) a ha
        · rw [rightBgColors_zero, colors.apply_eq_iff_eq] at ha
          exact Fin.succ_ne_zero k ha.symm
        · rw [rightBgColors_succ, colors.apply_eq_iff_eq, Fin.succ_inj] at ha
          exact hk2 (ha ▸ Finset.orderEmbOfFin_mem C₂.1ᶜ _ q')
      have hzero := inner_scarBasisKet_eq_zero_of_disjoint (rightBgColors colors nA₁.2 C₁)
        (rightBgColors colors nA₁.2 C₂) IB₁ IB₂ fun σ₁ σ₂ heq ↦ by
          have hc := congrArg (colorCount (colors (Fin.succ k))) heq
          have h1 : colorCount (colors (Fin.succ k))
              (scarConfig (rightBgColors colors nA₁.2 C₁) IB₁ σ₁) = 1 := by
            rw [← hq, ← rightBgColors_succ colors nA₁.2 C₁ q, colorCount_scarConfig_succ]
          have h2 : colorCount (colors (Fin.succ k))
              (scarConfig (rightBgColors colors nA₁.2 C₂) IB₂ σ₂) = 0 :=
            colorCount_scarConfig_of_notMem_range _ _ _ hnot
          omega
      rw [hzero, mul_zero, mul_zero, ite_eq_right_iff.mpr fun h ↦ absurd h hne]
  · have hne : (⟨⟨nA₁, C₁⟩, IB₁⟩ :
        Σ s : (Σ nA : validLeftCountSet l n,
          Finset.powersetCard (l - nA.1) (Finset.univ : Finset (Fin (2 * l - n)))),
          SiteConfig l (n - s.1.1)) ≠ ⟨⟨nA₂, C₂⟩, IB₂⟩ := fun h ↦
      hnA (congrArg Sigma.fst (Sigma.ext_iff.mp h).1)
    have hzero := inner_scarBasisKet_eq_zero_of_disjoint (rightBgColors colors nA₁.2 C₁)
      (rightBgColors colors nA₂.2 C₂) IB₁ IB₂ fun σ₁ σ₂ heq ↦ by
        have hc := congrArg (colorCount (colors 0)) heq
        rw [← rightBgColors_zero colors nA₁.2 C₁, colorCount_scarConfig_zero,
          rightBgColors_zero, ← rightBgColors_zero colors nA₂.2 C₂,
          colorCount_scarConfig_zero] at hc
        have h1 := (mem_validLeftCountSet_iff.mp nA₁.2).2.1
        have h2 := (mem_validLeftCountSet_iff.mp nA₂.2).2.1
        exact hnA (Subtype.ext (by omega))
    rw [hzero, mul_zero, mul_zero, ite_eq_right_iff.mpr fun h ↦ absurd h hne]

/-- Exact bipartite expansion of a normalized maximally antisymmetrized basis ket
`(1 / √(2l - n)!) |joinSiteConfig hnA IA IB⟩` (Section V.B, lines 497–498). -/
theorem scarBasisKet_joinSiteConfig (l N n : ℕ) (colors : Fin ((2 * l - n) + 1) ↪ Fin N)
    (nA : validLeftCountSet l n) (IA : SiteConfig l nA.1) (IB : SiteConfig l (n - nA.1)) :
    (((Nat.factorial (2 * l - n) : ℝ)⁻¹.sqrt : ℝ) : ℂ) •
        scarBasisKet colors
          (joinSiteConfig (mem_validLeftCountSet_iff.mp nA.2).2.1 IA IB) =
      ∑ C : Finset.powersetCard (l - nA.1) (Finset.univ : Finset (Fin (2 * l - n))),
        ((-1 : ℂ) ^ ((n - nA.1) * l) *
          ((Equiv.Perm.sign (bgSplitPerm l n nA.1 nA.2 C) : ℤ) : ℂ) *
          (((Nat.choose (2 * l - n) (l - nA.1) : ℝ)⁻¹.sqrt : ℝ) : ℂ)) •
            bipartiteKet l N (leftScarKet l N n colors nA C IA)
              (rightScarKet l N n colors nA C IB) := by
  have hnA_le : nA.1 ≤ n := (mem_validLeftCountSet_iff.mp nA.2).2.1
  let e := bgSiteEquiv l n nA.1 nA.2
  let J := joinSiteConfig hnA_le IA IB
  have hcompl := complSiteIso_joinSiteConfig nA.2 IA IB
  rw [scarBasisKet_def, Finset.smul_sum]
  rw [← Fintype.sum_equiv (splitPermEquiv e) _ _ fun _ ↦ rfl]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun C _ ↦ ?_
  rw [Fintype.sum_prod_type]
  have hterm : ∀ σA : Equiv.Perm (Fin (l - nA.1)),
      ∀ σB : Equiv.Perm (Fin (l - (n - nA.1))),
      (((Nat.factorial (2 * l - n) : ℝ)⁻¹.sqrt : ℝ) : ℂ) •
        ((((Equiv.Perm.sign (splitPermEquiv e (C, σA, σB)) : ℤ) : ℂ) * scarSign J) •
          basisKet (scarConfig colors J (splitPermEquiv e (C, σA, σB)))) =
      ((-1 : ℂ) ^ ((n - nA.1) * l) *
          ((Equiv.Perm.sign (bgSplitPerm l n nA.1 nA.2 C) : ℤ) : ℂ) *
          (((Nat.choose (2 * l - n) (l - nA.1) : ℝ)⁻¹.sqrt : ℝ) : ℂ) *
          (((Equiv.Perm.sign σA : ℤ) : ℂ) * scarSign IA *
            (((Nat.factorial (l - nA.1) : ℝ)⁻¹.sqrt : ℝ) : ℂ)) *
          (((Equiv.Perm.sign σB : ℤ) : ℂ) * scarSign IB *
            (((Nat.factorial (l - (n - nA.1)) : ℝ)⁻¹.sqrt : ℝ) : ℂ))) •
        bipartiteKet l N
          (basisKet (scarConfig (leftBgColors colors C) IA σA))
          (basisKet (scarConfig (rightBgColors colors nA.2 C) IB σB)) := by
    intro σA σB
    let σ := splitPermEquiv e (C, σA, σB)
    have hbasis : basisKet (scarConfig colors J σ) =
        bipartiteKet l N
          (basisKet (scarConfig (leftBgColors colors C) IA σA))
          (basisKet (scarConfig (rightBgColors colors nA.2 C) IB σB)) := by
      rw [bipartiteKet_basisKet]
      congr 1
      ext j
      rcases hj : bipartiteSiteEquiv l j with x | y
      · have hj' : j = (bipartiteSiteEquiv l).symm (Sum.inl x) :=
          (bipartiteSiteEquiv l).eq_symm_apply.mpr hj
        rw [hj', bipartiteConfigEquiv_symm_inl]
        by_cases hx : x ∈ complSites IA
        · let p := (complSiteIso IA).symm ⟨x, hx⟩
          have hx_eq : (complSiteIso IA p : Fin l) = x :=
            congrArg Subtype.val ((complSiteIso IA).apply_symm_apply ⟨x, hx⟩)
          have hj_compl : j = (complSiteIso J (e.symm (Sum.inl p)) : Fin (2 * l)) := by
            rw [hcompl.1 p, hx_eq, hj']
          conv_lhs => rw [← hj', hj_compl]
          rw [scarConfig_apply_compl]
          have hσ : σ (e.symm (Sum.inl p)) =
              C.1.orderEmbOfFin (Finset.mem_powersetCard.mp C.2).2 (σA p) := by
            simp [σ, Equiv.permCongr_apply, splitPerm_inl]
          rw [hσ, ← leftBgColors_succ colors C (σA p), ← hx_eq, scarConfig_apply_compl]
        · have hj_not : (bipartiteSiteEquiv l).symm (Sum.inl x) ∉ complSites J := by
            rw [mem_complSites_iff, not_not, mem_range_joinSiteConfig_inl_iff]
            exact not_not.mp (mt mem_complSites_iff.mpr hx)
          rw [scarConfig_apply_notMem_complSites _ _ _ hj_not,
            scarConfig_apply_notMem_complSites _ _ _ hx, leftBgColors_zero]
      · have hj' : j = (bipartiteSiteEquiv l).symm (Sum.inr y) :=
          (bipartiteSiteEquiv l).eq_symm_apply.mpr hj
        rw [hj', bipartiteConfigEquiv_symm_inr]
        by_cases hy : y ∈ complSites IB
        · let q := (complSiteIso IB).symm ⟨y, hy⟩
          have hy_eq : (complSiteIso IB q : Fin l) = y :=
            congrArg Subtype.val ((complSiteIso IB).apply_symm_apply ⟨y, hy⟩)
          have hj_compl : j = (complSiteIso J (e.symm (Sum.inr q)) : Fin (2 * l)) := by
            rw [hcompl.2 q, hy_eq, hj']
          conv_lhs => rw [← hj', hj_compl]
          rw [scarConfig_apply_compl]
          have hσ : σ (e.symm (Sum.inr q)) =
              C.1ᶜ.orderEmbOfFin (card_finset_compl_of_equiv e C) (σB q) := by
            simp [σ, Equiv.permCongr_apply, splitPerm_inr]
          rw [hσ, ← rightBgColors_succ colors nA.2 C (σB q), ← hy_eq, scarConfig_apply_compl]
        · have hj_not : (bipartiteSiteEquiv l).symm (Sum.inr y) ∉ complSites J := by
            rw [mem_complSites_iff, not_not, mem_range_joinSiteConfig_inr_iff]
            exact not_not.mp (mt mem_complSites_iff.mpr hy)
          rw [scarConfig_apply_notMem_complSites _ _ _ hj_not,
            scarConfig_apply_notMem_complSites _ _ _ hy, rightBgColors_zero]
    rw [hbasis, smul_smul]
    congr 1
    have hsgn : ((Equiv.Perm.sign (splitPermEquiv e (C, σA, σB)) : ℤ) : ℂ) =
        ((Equiv.Perm.sign (bgSplitPerm l n nA.1 nA.2 C) : ℤ) : ℂ) *
          ((Equiv.Perm.sign σA : ℤ) : ℂ) * ((Equiv.Perm.sign σB : ℤ) : ℂ) := by
      rw [splitPermEquiv_apply, Equiv.Perm.sign_mul, Equiv.Perm.sign_permCongr,
        Equiv.Perm.sign_sumCongr, show splitPerm e C = bgSplitPerm l n nA.1 nA.2 C from rfl]
      push_cast; ring
    have hsqrt : (Nat.factorial (2 * l - n) : ℝ)⁻¹.sqrt =
        (Nat.choose (2 * l - n) (l - nA.1) : ℝ)⁻¹.sqrt *
          ((Nat.factorial (l - nA.1) : ℝ)⁻¹.sqrt *
            (Nat.factorial (l - (n - nA.1)) : ℝ)⁻¹.sqrt) := by
      have hle : l - nA.1 ≤ 2 * l - n := by
        have := mem_validLeftCountSet_iff.mp nA.2; omega
      have hfac := Nat.choose_mul_factorial_mul_factorial hle
      rw [show (2 * l - n) - (l - nA.1) = l - (n - nA.1) by
        have := mem_validLeftCountSet_iff.mp nA.2; omega] at hfac
      have hfac' : (Nat.factorial (2 * l - n) : ℝ) =
          (Nat.choose (2 * l - n) (l - nA.1) : ℝ) *
            ((Nat.factorial (l - nA.1) : ℝ) * (Nat.factorial (l - (n - nA.1)) : ℝ)) := by
        have hnat : (2 * l - n).factorial =
            (2 * l - n).choose (l - nA.1) * ((l - nA.1).factorial * (l - (n - nA.1)).factorial) :=
          by linarith [hfac]
        exact_mod_cast hnat
      rw [hfac', mul_inv, mul_inv, Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity)]
    have hss : scarSign J = (-1 : ℂ) ^ ((n - nA.1) * l) * scarSign IA * scarSign IB :=
      scarSign_joinSiteConfig hnA_le IA IB
    rw [hsgn, hsqrt, hss]
    push_cast; ring
  calc ∑ σA : Equiv.Perm (Fin (l - nA.1)), ∑ σB : Equiv.Perm (Fin (l - (n - nA.1))),
        (((Nat.factorial (2 * l - n) : ℝ)⁻¹.sqrt : ℝ) : ℂ) •
          ((((Equiv.Perm.sign (splitPermEquiv e (C, σA, σB)) : ℤ) : ℂ) * scarSign J) •
            basisKet (scarConfig colors J (splitPermEquiv e (C, σA, σB))))
      = ∑ σA : Equiv.Perm (Fin (l - nA.1)), ∑ σB : Equiv.Perm (Fin (l - (n - nA.1))),
          ((-1 : ℂ) ^ ((n - nA.1) * l) *
              ((Equiv.Perm.sign (bgSplitPerm l n nA.1 nA.2 C) : ℤ) : ℂ) *
              (((Nat.choose (2 * l - n) (l - nA.1) : ℝ)⁻¹.sqrt : ℝ) : ℂ) *
              (((Equiv.Perm.sign σA : ℤ) : ℂ) * scarSign IA *
                (((Nat.factorial (l - nA.1) : ℝ)⁻¹.sqrt : ℝ) : ℂ)) *
              (((Equiv.Perm.sign σB : ℤ) : ℂ) * scarSign IB *
                (((Nat.factorial (l - (n - nA.1)) : ℝ)⁻¹.sqrt : ℝ) : ℂ))) •
            bipartiteKet l N
              (basisKet (scarConfig (leftBgColors colors C) IA σA))
              (basisKet (scarConfig (rightBgColors colors nA.2 C) IB σB)) :=
        Finset.sum_congr rfl fun σA _ ↦ Finset.sum_congr rfl fun σB _ ↦ hterm σA σB
    _ = _ := by
        rw [leftScarKet, rightScarKet, scarBasisKet_def, scarBasisKet_def,
          Finset.smul_sum, Finset.smul_sum, bipartiteKet_sum_sum, Finset.smul_sum]
        refine Finset.sum_congr rfl fun σA _ ↦ ?_
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun σB _ ↦ ?_
        rw [bipartiteKet_smul_smul, bipartiteKet_smul_smul, smul_smul, smul_smul]
        congr 1; ring

end Papers.arxiv_2205_03425

end
