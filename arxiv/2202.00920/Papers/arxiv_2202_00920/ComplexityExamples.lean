module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
J. I. García-García, M. A. Moreno-Frías, J. C. Rosales, A. Vigneron-Tenorio, "The complexity of
a numerical semigroup", arXiv:2202.00920, https://arxiv.org/abs/2202.00920. Original paper
copyright (c) 2022 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5, see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import Papers.arxiv_2202_00920.ComplexityChains

/-!
# Worked Examples and Families for Numerical Semigroup Complexity

Formalization of Examples 23 and 25 and the Section 3 Remark from J. I. García-García,
M. A. Moreno-Frías, J. C. Rosales, and A. Vigneron-Tenorio,
      *The complexity of a numerical semigroup*
(`main.tex`, arXiv:2202.00920, lines 465–535).

## Main declarations

- `example23_closure_five_seven`, `example25_gamma_chain_five_seven`.
- `remark_four_six_nine_eleven`, `remark_five_seven_nine_eleven_thirteen`, `remark_four_six_nine`,
  `remark_five_seven`.
- `stepMultSubmonoid`, `remark_family_step_mult`, `twoThreeFourMultSubmonoid`,
  `remark_family_two_three_four_mult`.

## Source correspondence

Source: `main.tex` (arXiv:2202.00920, lines 465–535),
, , and Section 3 Remark (lines 511–534).

## Formalization Notes

- Line 522: $S_k = \{0, m, 2m, \dots, km\} \cup \{km + 1, \to\}$ omits $2 \le m$ ($m = 1 \Rightarrow
  C(S_k) = 0 \ne k$).
- Line 528: $\{0, 4, 6, 2\cdot 4, \dots, k\cdot 4\} \cup \{4k + 1, \to\}$ omits $10 = 4 + 6$ ($k \ge
  3$) and is not additively closed.
- Line 532: $\{0, 2k, 3k, 4k, \to\}$ omits $k \ge 2$, omits $\setminus \{3k\}$ in $\mathrm{PF}(S)$
  ($3k \in S$), and writes $S_2 = \{0, 5, \to\}$ for $\{0, k, \to\}$.
-/

@[expose] public section

namespace Papers.arxiv_2202_00920

open AddSubmonoid

private lemma ne_top_of_one_notMem {S : AddSubmonoid ℕ} (h : 1 ∉ S) : S ≠ ⊤ :=
  fun htop ↦ h (htop ▸ trivial)
private lemma pred_mul_add {k : ℕ} (hk : 1 ≤ k) (m : ℕ) : (k - 1) * m + m = k * m := by
  conv_rhs => rw [← Nat.sub_add_cancel hk, add_mul, one_mul]
private lemma floor_div_nat_eq_iff {F : ℤ} {m : ℕ} (hm : 0 < m) {q : ℤ} :
    ⌊(F : ℚ) / (m : ℚ)⌋ = q ↔ q * m ≤ F ∧ F < (q + 1) * m := by
  have hm_pos : (0 : ℚ) < (m : ℚ) := Nat.cast_pos.mpr hm
  rw [Int.floor_eq_iff, le_div_iff₀ hm_pos, div_lt_iff₀ hm_pos]; norm_cast
private lemma iChainSeq_one_of_ne_top {θ : AddSubmonoid ℕ → Set ℤ} {S : AddSubmonoid ℕ}
    (h : S ≠ ⊤) : iChainSeq θ S 1 = unionIntSubset S (θ S) := iChainSeq_succ_of_ne_top (n := 0) h
private lemma iChainSeq_add_one (θ : AddSubmonoid ℕ → Set ℤ) (S : AddSubmonoid ℕ) (k : ℕ) :
    iChainSeq θ S (k + 1) = iChainSeq θ (iChainSeq θ S 1) k := by
  induction k with | zero => rfl | succ k ih => rw [iChainSeq_succ, ih, ← iChainSeq_succ]
private lemma muChain_eq_succ_of_ne_top {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup)
    (hSne : S ≠ ⊤) {θ : AddSubmonoid ℕ → Set ℤ} (hθ : IsIPertinentMap θ) :
    muChain θ S = muChain θ (iChainSeq θ S 1) + 1 := by
  have hT := isNumericalSemigroup_iChainSeq hS θ 1
  have htop_S : iChainSeq θ S (muChain θ (iChainSeq θ S 1) + 1) = ⊤ := by
    rw [iChainSeq_add_one (k := muChain θ (iChainSeq θ S 1))]
    exact (theorem14_exists_strictMono_iChainSeq hT hθ).2.1
  have hle : muChain θ S ≤ muChain θ (iChainSeq θ S 1) + 1 := Nat.sInf_le htop_S
  have htop_muS := (theorem14_exists_strictMono_iChainSeq hS hθ).2.1
  have hpos : 0 < muChain θ S := by
    by_contra! h0; have hmu0 : muChain θ S = 0 := by omega
    rw [hmu0, iChainSeq_zero] at htop_muS; exact hSne htop_muS
  have htop_pred : iChainSeq θ (iChainSeq θ S 1) (muChain θ S - 1) = ⊤ := by
    rw [← iChainSeq_add_one (k := muChain θ S - 1), Nat.sub_add_cancel hpos]; exact htop_muS
  have hle' : muChain θ (iChainSeq θ S 1) ≤ muChain θ S - 1 := Nat.sInf_le htop_pred; omega

private lemma mem_closure_tail_ge {G : Set ℕ} {m c : ℕ} (hmG : m ∈ AddSubmonoid.closure G)
    (hm_pos : 0 < m)
    (hbase : ∀ k, c ≤ k → k < c + m → k ∈ AddSubmonoid.closure G) : ∀ n,
      c ≤ n → n ∈ AddSubmonoid.closure G := by
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih => intro hn; rcases lt_or_ge n (c + m) with hlt | hcm; · exact hbase n hn hlt
                · have hmem := add_mem (ih (n - m) (Nat.sub_lt (by omega) hm_pos) (by omega)) hmG
                  simpa [Nat.sub_add_cancel (by omega : m ≤ n)] using hmem
private lemma mem_closure_tail_iff {G : Set ℕ} (P : ℕ → Prop) (hP0 : P 0)
    (hPadd : ∀ a b, P a → P b → P (a + b)) (hG : ∀ g ∈ G, P g) {m : ℕ} (c : ℕ)
    (hmG : m ∈ AddSubmonoid.closure G) (hm_pos : 0 < m)
    (hlow : ∀ n < c, P n → n ∈ AddSubmonoid.closure G) (hbase : ∀ k,
      c ≤ k → k < c + m → k ∈ AddSubmonoid.closure G) :
    ∀ n, n ∈ AddSubmonoid.closure G ↔ P n := fun n ↦
  ⟨closure_induction (fun x hx ↦ hG x hx) hP0 (fun _ _ _ _ ↦ hPadd _ _), fun hPn ↦
    (lt_or_ge n c).elim (fun h ↦ hlow n h hPn) (mem_closure_tail_ge hmG hm_pos hbase n)⟩
private lemma numericalProps_of_bounds {S : AddSubmonoid ℕ} {m f : ℕ} (hmS : m ∈ S)
    (hmpos : 0 < m) (hmmin : ∀ x ∈ S, 0 < x → m ≤ x) (hfnot : f ∉ S) (hftail : ∀ n > f, n ∈ S) :
    S.IsNumericalSemigroup ∧ S ≠ ⊤ ∧ S.numericalMultiplicity = m ∧ S.numericalFrobenius = f :=
  have hS : S.IsNumericalSemigroup :=
    (isNumericalSemigroup_iff_exists_bound _).mpr ⟨f + 1, fun n hn ↦ hftail n (by omega)⟩
  ⟨hS, fun htop ↦ hfnot (htop ▸ trivial), le_antisymm (numericalMultiplicity_le hmS hmpos)
    (hmmin _ (numericalMultiplicity_mem hS) (numericalMultiplicity_pos hS)),
    (numericalFrobenius_eq_natCast_iff S f).mpr ⟨hfnot, hftail⟩⟩
private lemma mem_closure_five_seven_iff (n : ℕ) : n ∈ AddSubmonoid.closure ({5, 7} : Set ℕ) ↔
      n = 0 ∨ n = 5 ∨
    n = 7 ∨ n = 10 ∨ n = 12 ∨ n = 14 ∨ n = 15 ∨ n = 17 ∨ (19 ≤ n ∧ n ≠ 23) := by
  have hp : ∀ a b : ℕ, a * 5 + b * 7 ∈ AddSubmonoid.closure ({5, 7} : Set ℕ) := fun a b ↦ by
    rw [mem_closure_pair]; simp only [smul_eq_mul]; exact ⟨a, b, rfl⟩
  refine mem_closure_tail_iff (fun k ↦ k = 0 ∨ k = 5 ∨ k = 7 ∨ k = 10 ∨ k = 12 ∨ k = 14 ∨ k = 15 ∨
      k = 17 ∨ (19 ≤ k ∧ k ≠ 23)) (Or.inl rfl) (fun _ _ _ _ ↦ by omega)
    (by rintro g (rfl | rfl) <;> omega) 24 (hp 1 0) (by decide) ?_ ?_ n
  · rintro k hk (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | ⟨h19, h23⟩) <;>
      first | exact hp 0 0 | exact hp 1 0 | exact hp 0 1 | exact hp 2 0 | exact hp 1 1 |
        exact hp 0 2 | exact hp 3 0 | exact hp 2 1 |
        (interval_cases k <;> [exact hp 1 2; exact hp 4 0; exact hp 0 3; exact hp 3 1; omega])
  · intro k hk1 hk2; interval_cases k <;>
      [exact hp 2 2; exact hp 5 0; exact hp 1 3; exact hp 4 1; exact hp 0 4]
/-- For `S = ⟨5, 7⟩`, `m(S) = 5`, `F(S) = 23`, and `C(S) = 5`. -/
theorem example23_closure_five_seven : (AddSubmonoid.closure ({5,
      7} : Set ℕ)).numericalMultiplicity = 5 ∧
    (AddSubmonoid.closure ({5, 7} : Set ℕ)).numericalFrobenius = 23 ∧
    numericalComplexity (AddSubmonoid.closure ({5, 7} : Set ℕ)) = 5 := by
  have hp := numericalProps_of_bounds (m := 5) (f := 23) (subset_closure (by simp)) (by decide)
    (fun x hx _ ↦ by rw [mem_closure_five_seven_iff] at hx; omega)
    (fun h23 ↦ by rw [mem_closure_five_seven_iff] at h23; omega)
    (fun n hn ↦ (mem_closure_five_seven_iff n).mpr (by omega))
  exact ⟨hp.2.2.1, hp.2.2.2, by
    rw [theorem21_numericalComplexity_eq_iff hp.1 hp.2.1 5, hp.2.2.1, hp.2.2.2]; norm_num⟩
section ExamplesAndRemark
private lemma pseudoFrobenius_closure_iff {G : Set ℕ}
    (hS : (AddSubmonoid.closure G).IsNumericalSemigroup)
    (hSne : AddSubmonoid.closure G ≠ ⊤) {x : ℤ} :
    x ∈ (AddSubmonoid.closure G).pseudoFrobeniusSet ↔
      ∃ n : ℕ, (n : ℤ) = x ∧ n ∉ AddSubmonoid.closure G ∧
      ∀ g ∈ G, g ≠ 0 → n + g ∈ AddSubmonoid.closure G := by
  constructor
  · intro hx; have hx_pos := pos_of_mem_pseudoFrobeniusSet hS hSne hx
    have hto : (x.toNat : ℤ) = x := Int.toNat_of_nonneg hx_pos.le
    exact ⟨x.toNat, hto, fun hm ↦ (mem_pseudoFrobeniusSet_iff.mp hx).1 x.toNat hm hto,
      fun g hg _ ↦ (natCast_mem_pseudoFrobeniusSet_iff.mp (hto ▸ hx)).2 g (subset_closure hg) ‹_›⟩
  · rintro ⟨n, rfl, hnot, hstep⟩; rw [natCast_mem_pseudoFrobeniusSet_iff]
    refine ⟨hnot, fun s hs hs0 ↦ ?_⟩; induction hs using closure_induction with
    | mem g hg => exact hstep g hg hs0
    | zero => exact absurd rfl hs0
    | add a b ha hb iha ihb =>
      by_cases ha0 : a = 0
      · rw [ha0, zero_add]; exact ihb (by simpa [ha0] using hs0)
      · simpa [add_assoc] using add_mem (iha ha0) hb
private lemma minimalGenerators_eq_of_mem_iff {S : AddSubmonoid ℕ} {G : Set ℕ}
    (hclos : AddSubmonoid.closure G = S)
    (hmin : ∀ g ∈ G, 0 < g ∧ ∀ a ∈ S, ∀ b ∈ S, 0 < a → 0 < b → g ≠ a + b) :
    S.minimalGenerators = G := by
  refine Set.Subset.antisymm (minimalGenerators_subset_of_closure_eq hclos) fun g hg ↦ ?_
  rw [mem_minimalGenerators_iff, isMinimalGenerator_iff]
  exact ⟨hclos ▸ subset_closure hg, hmin g hg⟩
private lemma unionIntSubset_eq_of_mem {S T : AddSubmonoid ℕ} {A : Set ℤ}
    (hS : S.IsNumericalSemigroup) (hSne : S ≠ ⊤) (hIP : IsIPertinentSet S A)
    (hmem : ∀ n : ℕ, n ∈ T ↔ n ∈ S ∨ (n : ℤ) ∈ A) : unionIntSubset S A = T := by
  ext n; rw [mem_unionIntSubset_iff_of_isIPertinentSet hS hSne hIP, hmem]
private lemma unionIntSubset_gammaSet_eq {S T : AddSubmonoid ℕ} {m f q : ℕ}
    (hp : S.IsNumericalSemigroup ∧ S ≠ ⊤ ∧ S.numericalMultiplicity = m ∧ S.numericalFrobenius = f)
    (hq : (q : ℤ) * m ≤ f ∧ (f : ℤ) < ((q : ℤ) + 1) * m) {A : Set ℤ}
    (hA_nat : ∀ x ∈ A, ∃ n : ℕ, (n : ℤ) = x)
    (hA_iff : ∀ n : ℕ, (n : ℤ) ∈ A ↔ n ∉ S ∧ q * m ≤ n ∧ n ≤ f)
    (hT : ∀ n : ℕ, n ∈ T ↔ n ∈ S ∨ (n : ℤ) ∈ A) : unionIntSubset S (gammaSet S) = T := by
  have hmpos : 0 < m := Nat.pos_of_ne_zero fun h0 ↦ by subst h0; omega
  have hG : gammaSet S = A := by
    rw [gammaSet_def, hp.2.2.1, hp.2.2.2, (floor_div_nat_eq_iff hmpos).mpr hq]; ext x; constructor
    · rintro ⟨hnot, hx0, hxlo, hxhi⟩; have hx_to : (x.toNat : ℤ) = x := Int.toNat_of_nonneg hx0
      have hn_lo : q * m ≤ x.toNat := by zify; rw [hx_to]; exact hxlo
      exact hx_to ▸ (hA_iff x.toNat).mpr ⟨fun hm ↦ hnot x.toNat hm hx_to, hn_lo, by omega⟩
    · intro hxA; obtain ⟨n, rfl⟩ := hA_nat x hxA; obtain ⟨hnnot, hnlo, hnhi⟩ := (hA_iff n).mp hxA
      exact ⟨fun s hs hsq ↦ hnnot (Nat.cast_injective hsq ▸ hs), Int.natCast_nonneg n,
        by exact_mod_cast hnlo, by exact_mod_cast hnhi⟩
  have hIP : IsIPertinentSet S A := hG ▸ (isIPertinentMap_gammaSet S hp.1 hp.2.1).2
  rw [hG]; exact unionIntSubset_eq_of_mem hp.1 hp.2.1 hIP hT
private lemma unionIntSubset_pf_eq {G : Set ℕ} {S T : AddSubmonoid ℕ}
    (hclos : S = AddSubmonoid.closure G)
    (hS : S.IsNumericalSemigroup) (hSne : S ≠ ⊤) {A : Set ℤ}
    (hA_nat : ∀ x ∈ A, ∃ n : ℕ, (n : ℤ) = x)
    (hA_iff : ∀ n : ℕ, (n : ℤ) ∈ A ↔ n ∉ S ∧ ∀ g ∈ G, g ≠ 0 → n + g ∈ S)
    (hT : ∀ n : ℕ, n ∈ T ↔
      n ∈ S ∨ (n : ℤ) ∈ A) : iChainSeq (fun X ↦ X.pseudoFrobeniusSet) S 1 = T := by
  subst hclos; have hPF : (AddSubmonoid.closure G).pseudoFrobeniusSet = A := by
    ext x; rw [pseudoFrobenius_closure_iff hS hSne]; refine ⟨?_, fun hxA ↦ ?_⟩
    · rintro ⟨n, rfl, hnot, hstep⟩; exact (hA_iff n).mpr ⟨hnot, hstep⟩
    · obtain ⟨n, rfl⟩ := hA_nat x hxA; exact ⟨n, rfl, (hA_iff n).mp hxA⟩
  have hIP : IsIPertinentSet (AddSubmonoid.closure G) A := by
    rw [← hPF]; exact (proposition13_one _ hS hSne).2
  rw [iChainSeq_one_of_ne_top hSne, hPF]; exact unionIntSubset_eq_of_mem hS hSne hIP hT
private lemma mem_S1_five_seven_iff (n : ℕ) : n ∈ AddSubmonoid.closure ({5, 7, 23} : Set ℕ) ↔
    n = 0 ∨ n = 5 ∨ n = 7 ∨ n = 10 ∨ n = 12 ∨ n = 14 ∨ n = 15 ∨ n = 17 ∨ 19 ≤ n := by
  have h5 : (5 : ℕ) ∈ AddSubmonoid.closure ({5, 7, 23} : Set ℕ) := subset_closure (by simp)
  have h7 : (7 : ℕ) ∈ AddSubmonoid.closure ({5, 7, 23} : Set ℕ) := subset_closure (by simp)
  refine mem_closure_tail_iff
    (fun k ↦ k = 0 ∨ k = 5 ∨ k = 7 ∨ k = 10 ∨ k = 12 ∨ k = 14 ∨ k = 15 ∨ k = 17 ∨ 19 ≤ k)
    (Or.inl rfl) (fun _ _ _ _ ↦ by omega) (by rintro g (rfl | rfl | rfl) <;> omega)
    19 h5 (by decide) ?_ ?_ n
  · rintro k hk (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | h19) <;>
      first | exact zero_mem _ | exact h5 | exact h7 | exact add_mem h5 h5 | exact add_mem h5 h7 |
        exact add_mem h7 h7 | exact add_mem h5 (add_mem h5 h5) |
        exact add_mem h5 (add_mem h5 h7) | omega
  · intro k hk1 hk2; interval_cases k <;>
      [exact add_mem h5 (add_mem h7 h7); exact add_mem (add_mem h5 h5) (add_mem h5 h5);
       exact add_mem (add_mem h7 h7) h7; exact add_mem (add_mem h5 h5) (add_mem h5 h7);
       exact subset_closure (by simp)]
private lemma mem_S2_five_seven_iff (n : ℕ) : n ∈ AddSubmonoid.closure ({5, 7, 16, 18} : Set ℕ) ↔
    n = 0 ∨ n = 5 ∨ n = 7 ∨ n = 10 ∨ n = 12 ∨ 14 ≤ n := by
  have h5 : (5 : ℕ) ∈ AddSubmonoid.closure ({5, 7, 16, 18} : Set ℕ) := subset_closure (by simp)
  have h7 : (7 : ℕ) ∈ AddSubmonoid.closure ({5, 7, 16, 18} : Set ℕ) := subset_closure (by simp)
  refine mem_closure_tail_iff (fun k ↦ k = 0 ∨ k = 5 ∨ k = 7 ∨ k = 10 ∨ k = 12 ∨ 14 ≤ k)
    (Or.inl rfl) (fun _ _ _ _ ↦ by omega) (by rintro g (rfl | rfl | rfl | rfl) <;> omega)
    14 h5 (by decide) (by rintro k hk (rfl | rfl | rfl | rfl | rfl | h14) <;>
      first | exact zero_mem _ | exact h5 | exact h7 | exact add_mem h5 h5 |
        exact add_mem h5 h7 | omega)
    (by intro k hk1 hk2; interval_cases k <;> [exact add_mem h7 h7;
      exact add_mem h5 (add_mem h5 h5); exact subset_closure (by simp);
      exact add_mem h5 (add_mem h5 h7); exact subset_closure (by simp)]) n
private lemma mem_S3_five_seven_iff (n : ℕ) : n ∈ AddSubmonoid.closure ({5, 7, 11, 13} : Set ℕ) ↔
    n = 0 ∨ n = 5 ∨ n = 7 ∨ 10 ≤ n := by
  have h5 : (5 : ℕ) ∈ AddSubmonoid.closure ({5, 7, 11, 13} : Set ℕ) := subset_closure (by simp)
  have h7 : (7 : ℕ) ∈ AddSubmonoid.closure ({5, 7, 11, 13} : Set ℕ) := subset_closure (by simp)
  refine mem_closure_tail_iff (fun k ↦ k = 0 ∨ k = 5 ∨ k = 7 ∨ 10 ≤ k)
    (Or.inl rfl) (fun _ _ _ _ ↦ by omega) (by rintro g (rfl | rfl | rfl | rfl) <;> omega)
    10 h5 (by decide)
    (by rintro k hk (rfl | rfl | rfl | h10) <;> [exact zero_mem _; exact h5; exact h7; omega])
    (by intro k hk1 hk2; interval_cases k <;> [exact add_mem h5 h5; exact subset_closure (by simp);
      exact add_mem h5 h7; exact subset_closure (by simp); exact add_mem h7 h7]) n
private lemma mem_S4_five_seven_iff (n : ℕ) :
    n ∈ AddSubmonoid.closure ({5, 6, 7, 8, 9} : Set ℕ) ↔ n = 0 ∨ 5 ≤ n :=
  mem_closure_tail_iff (fun k ↦ k = 0 ∨ 5 ≤ k) (Or.inl rfl) (fun _ _ _ _ ↦ by omega)
    (by rintro g (rfl | rfl | rfl | rfl | rfl) <;> omega) 5
    (AddSubmonoid.subset_closure (by simp) : (5 : ℕ) ∈ AddSubmonoid.closure _) (by decide)
    (by rintro k hk (rfl | h5) <;> [exact zero_mem _; omega])
    (by intro k hk1 hk2; interval_cases k <;> exact subset_closure (by simp)) n
private lemma props_S1_five_seven : (AddSubmonoid.closure ({5, 7,
      23} : Set ℕ)).IsNumericalSemigroup ∧
    AddSubmonoid.closure ({5, 7, 23} : Set ℕ) ≠ ⊤ ∧
      (AddSubmonoid.closure ({5, 7, 23} : Set ℕ)).numericalMultiplicity = 5 ∧
    (AddSubmonoid.closure ({5, 7, 23} : Set ℕ)).numericalFrobenius = 18 :=
  numericalProps_of_bounds (m := 5) (f := 18) (subset_closure (by simp)) (by decide)
    (fun _ hx _ ↦ by rw [mem_S1_five_seven_iff] at hx; omega)
    (fun h18 ↦ by rw [mem_S1_five_seven_iff] at h18; omega)
    (fun n hn ↦ (mem_S1_five_seven_iff n).mpr (by omega))
private lemma props_S2_five_seven : (AddSubmonoid.closure ({5, 7, 16,
      18} : Set ℕ)).IsNumericalSemigroup ∧
    AddSubmonoid.closure ({5, 7, 16, 18} : Set ℕ) ≠ ⊤ ∧
    (AddSubmonoid.closure ({5, 7, 16, 18} : Set ℕ)).numericalMultiplicity = 5 ∧
    (AddSubmonoid.closure ({5, 7, 16, 18} : Set ℕ)).numericalFrobenius = 13 :=
  numericalProps_of_bounds (m := 5) (f := 13) (subset_closure (by simp)) (by decide)
    (fun _ hx _ ↦ by rw [mem_S2_five_seven_iff] at hx; omega)
    (fun h13 ↦ by rw [mem_S2_five_seven_iff] at h13; omega)
    (fun n hn ↦ (mem_S2_five_seven_iff n).mpr (by omega))
/-- Explicit verification of the minimal `γ`-chain for `S = ⟨5, 7⟩`. -/
theorem example25_gamma_chain_five_seven : let S := AddSubmonoid.closure ({5, 7} : Set ℕ)
    muChain gammaSet S = 5 ∧ (iChainSeq gammaSet S 1 : Set ℕ) = (S : Set ℕ) ∪ {23} ∧
      (iChainSeq gammaSet S 2 : Set ℕ) = (iChainSeq gammaSet S 1 : Set ℕ) ∪ {16, 18} ∧
      (iChainSeq gammaSet S 3 : Set ℕ) = (iChainSeq gammaSet S 2 : Set ℕ) ∪ {11, 13} ∧
      (iChainSeq gammaSet S 4 : Set ℕ) = (iChainSeq gammaSet S 3 : Set ℕ) ∪ {6, 8, 9} ∧
      iChainSeq gammaSet S 5 = ⊤ ∧ (iChainSeq gammaSet S 1).minimalGenerators = {5, 7, 23} ∧
      (iChainSeq gammaSet S 2).minimalGenerators = {5, 7, 16, 18} ∧
      (iChainSeq gammaSet S 3).minimalGenerators = {5, 7, 11, 13} ∧
      (iChainSeq gammaSet S 4).minimalGenerators = {5, 6, 7, 8, 9} ∧
      (iChainSeq gammaSet S 5).minimalGenerators = {1} := by
  intro S; obtain ⟨hm0, hF0, hC0⟩ := example23_closure_five_seven
  have hS0 : S.IsNumericalSemigroup := (isNumericalSemigroup_closure_pair_iff 5 7).mpr (by decide)
  have hS0_ne : S ≠ ⊤ := ne_top_of_one_notMem fun h ↦ by rw [mem_closure_five_seven_iff] at h; omega
  have hmu := (corollary25_numericalComplexity_eq_muChain_gammaSet hS0).symm.trans hC0
  have hp1 := props_S1_five_seven; have hp2 := props_S2_five_seven
  have hp3 := numericalProps_of_bounds (m := 5) (f := 9) (subset_closure (by simp) :
    (5 : ℕ) ∈ AddSubmonoid.closure {5, 7, 11, 13}) (by decide)
    (fun _ hx _ ↦ by rw [mem_S3_five_seven_iff] at hx; omega)
    (fun h9 ↦ by rw [mem_S3_five_seven_iff] at h9; omega)
    (fun n hn ↦ (mem_S3_five_seven_iff n).mpr (by omega))
  have hp4 := numericalProps_of_bounds (m := 5) (f := 4) (subset_closure (by simp) :
    (5 : ℕ) ∈ AddSubmonoid.closure {5, 6, 7, 8, 9}) (by decide)
    (fun _ hx _ ↦ by rw [mem_S4_five_seven_iff] at hx; omega)
    (fun h4 ↦ by rw [mem_S4_five_seven_iff] at h4; omega)
    (fun n hn ↦ (mem_S4_five_seven_iff n).mpr (by omega))
  have hstep1 : iChainSeq gammaSet S 1 = AddSubmonoid.closure ({5, 7, 23} : Set ℕ) := by
    rw [iChainSeq_one_of_ne_top hS0_ne]; exact unionIntSubset_gammaSet_eq ⟨hS0, hS0_ne, hm0, hF0⟩
      (q := 4) (A := {23}) (by norm_num) (fun _ h ↦ ⟨23, (Set.mem_singleton_iff.mp h).symm⟩)
      (fun n ↦ by dsimp [S]; rw [mem_closure_five_seven_iff]; simp; norm_cast; omega) (fun n ↦ by
        dsimp [S]; rw [mem_S1_five_seven_iff, mem_closure_five_seven_iff]; simp; norm_cast; omega)
  have hstep2 : iChainSeq gammaSet S 2 = AddSubmonoid.closure ({5, 7, 16, 18} : Set ℕ) := by
    rw [iChainSeq_add_one (k := 1), hstep1, iChainSeq_one_of_ne_top hp1.2.1]
    exact unionIntSubset_gammaSet_eq hp1 (q := 3) (A := {16, 18}) (by norm_num)
      (by rintro _ (rfl | rfl) <;> [exact ⟨16, rfl⟩; exact ⟨18, rfl⟩]) (fun n ↦ by
        rw [mem_S1_five_seven_iff]; simp; norm_cast; omega) (fun n ↦ by
        rw [mem_S2_five_seven_iff, mem_S1_five_seven_iff]; simp; norm_cast; omega)
  have hstep3 : iChainSeq gammaSet S 3 = AddSubmonoid.closure ({5, 7, 11, 13} : Set ℕ) := by
    rw [show (3 : ℕ) = 2 + 1 from rfl, iChainSeq_succ_of_ne_top (hstep2 ▸ hp2.2.1), hstep2]
    exact unionIntSubset_gammaSet_eq hp2 (q := 2) (A := {11, 13}) (by norm_num)
      (by rintro _ (rfl | rfl) <;> [exact ⟨11, rfl⟩; exact ⟨13, rfl⟩]) (fun n ↦ by
        rw [mem_S2_five_seven_iff]; simp; norm_cast; omega) (fun n ↦ by
        rw [mem_S3_five_seven_iff, mem_S2_five_seven_iff]; simp; norm_cast; omega)
  have hstep4 : iChainSeq gammaSet S 4 = AddSubmonoid.closure ({5, 6, 7, 8, 9} : Set ℕ) := by
    rw [show (4 : ℕ) = 3 + 1 from rfl, iChainSeq_succ_of_ne_top (hstep3 ▸ hp3.2.1), hstep3]
    exact unionIntSubset_gammaSet_eq hp3 (q := 1) (A := {6, 8, 9}) (by norm_num)
      (by rintro _ (rfl | rfl | rfl) <;> [exact ⟨6, rfl⟩; exact ⟨8, rfl⟩; exact ⟨9, rfl⟩])
      (fun n ↦ by rw [mem_S3_five_seven_iff]; simp; norm_cast; omega) (fun n ↦ by
        rw [mem_S4_five_seven_iff, mem_S3_five_seven_iff]; simp; norm_cast; omega)
  have hstep5 : iChainSeq gammaSet S 5 = ⊤ := by
    rw [show (5 : ℕ) = 4 + 1 from rfl, iChainSeq_succ_of_ne_top (hstep4 ▸ hp4.2.1), hstep4]
    exact unionIntSubset_gammaSet_eq hp4 (q := 0) (A := {1, 2, 3, 4}) (by norm_num)
      (by rintro _ (rfl | rfl | rfl | rfl) <;> [exact ⟨1, rfl⟩; exact ⟨2, rfl⟩; exact ⟨3, rfl⟩;
        exact ⟨4, rfl⟩]) (fun n ↦ by rw [mem_S4_five_seven_iff]; simp; omega)
      (fun n ↦ by rw [mem_S4_five_seven_iff]; simp; omega)
  have hmg1 : (AddSubmonoid.closure ({5, 7, 23} : Set ℕ)).minimalGenerators = {5, 7, 23} :=
    minimalGenerators_eq_of_mem_iff rfl fun g hg ↦ by rcases hg with rfl | rfl | rfl <;>
      exact ⟨by decide, fun a ha b hb _ _ ↦ by rw [mem_S1_five_seven_iff] at ha hb; omega⟩
  have hmg2 : (AddSubmonoid.closure ({5, 7, 16, 18} : Set ℕ)).minimalGenerators = {5, 7, 16, 18} :=
    minimalGenerators_eq_of_mem_iff rfl fun g hg ↦ by rcases hg with rfl | rfl | rfl | rfl <;>
      exact ⟨by decide, fun a ha b hb _ _ ↦ by rw [mem_S2_five_seven_iff] at ha hb; omega⟩
  have hmg3 : (AddSubmonoid.closure ({5, 7, 11, 13} : Set ℕ)).minimalGenerators = {5, 7, 11, 13} :=
    minimalGenerators_eq_of_mem_iff rfl fun g hg ↦ by rcases hg with rfl | rfl | rfl | rfl <;>
      exact ⟨by decide, fun a ha b hb _ _ ↦ by rw [mem_S3_five_seven_iff] at ha hb; omega⟩
  have hmg4 : (AddSubmonoid.closure ({5, 6, 7, 8, 9} : Set ℕ)).minimalGenerators = {5, 6, 7, 8,
      9} :=
    minimalGenerators_eq_of_mem_iff rfl fun g hg ↦ by rcases hg with rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by decide, fun a ha b hb _ _ ↦ by rw [mem_S4_five_seven_iff] at ha hb; omega⟩
  refine ⟨hmu, ?_, ?_, ?_, ?_, hstep5, hstep1 ▸ hmg1, hstep2 ▸ hmg2, hstep3 ▸ hmg3,
    hstep4 ▸ hmg4, by rw [hstep5, minimalGenerators_top]⟩ <;>
    [rw [hstep1]; rw [hstep1, hstep2]; rw [hstep2, hstep3]; rw [hstep3, hstep4]] <;>
    ext n <;> (try dsimp [S]) <;> simp only [SetLike.mem_coe, Set.mem_union, Set.mem_insert_iff,
      Set.mem_singleton_iff, mem_S1_five_seven_iff, mem_S2_five_seven_iff,
      mem_S3_five_seven_iff, mem_S4_five_seven_iff, mem_closure_five_seven_iff] <;> omega
private lemma mem_closure_two_five_iff (n : ℕ) :
    n ∈ AddSubmonoid.closure ({2, 5} : Set ℕ) ↔ n = 0 ∨ n = 2 ∨ 4 ≤ n := by
  have h2 : (2 : ℕ) ∈ AddSubmonoid.closure ({2, 5} : Set ℕ) := subset_closure (by simp)
  exact mem_closure_tail_iff (fun k ↦ k = 0 ∨ k = 2 ∨ 4 ≤ k) (Or.inl rfl) (fun _ _ _ _ ↦ by omega)
    (by rintro g (rfl | rfl) <;> omega) 4 h2 (by decide)
    (by rintro k hk (rfl | rfl | h4) <;> [exact zero_mem _; exact h2; omega])
    (by intro k hk1 hk2; interval_cases k <;> [exact add_mem h2 h2;
      exact subset_closure (by simp)]) n
private lemma chain_pf_two_five :
    iChainSeq (fun X ↦ X.pseudoFrobeniusSet) (AddSubmonoid.closure ({2,
      5} : Set ℕ)) 1 = AddSubmonoid.closure ({2, 3} : Set ℕ) ∧
      iChainSeq (fun X ↦ X.pseudoFrobeniusSet) (AddSubmonoid.closure ({2, 5} : Set ℕ)) 2 = ⊤ ∧
      muChain (fun X ↦ X.pseudoFrobeniusSet) (AddSubmonoid.closure ({2, 5} : Set ℕ)) = 2 := by
  let S := AddSubmonoid.closure ({2, 5} : Set ℕ); let T := AddSubmonoid.closure ({2, 3} : Set ℕ)
  have hS : S.IsNumericalSemigroup := (isNumericalSemigroup_closure_pair_iff 2 5).mpr (by decide)
  have hSne : S ≠ ⊤ := ne_top_of_one_notMem fun h1 ↦ by rw [mem_closure_two_five_iff] at h1; omega
  have hstep1 : iChainSeq (fun X ↦ X.pseudoFrobeniusSet) S 1 = T :=
    unionIntSubset_pf_eq rfl hS hSne (A := {3}) (fun _ h ↦ ⟨3, (Set.mem_singleton_iff.mp h).symm⟩)
      (fun n ↦ by dsimp [S]; simp [mem_closure_two_five_iff]; norm_cast; omega) (fun n ↦ by
        dsimp [S, T]; rw [mem_closure_two_three_iff, mem_closure_two_five_iff]; simp; omega)
  have hT := isNumericalSemigroup_closure_two_three
  have hTne : T ≠ ⊤ := ne_top_of_one_notMem fun h1 ↦ by rw [mem_closure_two_three_iff] at h1; omega
  have hstepT1 : iChainSeq (fun X ↦ X.pseudoFrobeniusSet) T 1 = ⊤ :=
    unionIntSubset_pf_eq rfl hT hTne (A := {1}) (fun _ h ↦ ⟨1, (Set.mem_singleton_iff.mp h).symm⟩)
      (fun n ↦ by dsimp [T]; simp [mem_closure_two_three_iff]; omega)
      (fun n ↦ by dsimp [T]; rw [mem_closure_two_three_iff]; simp; omega)
  have hstep2 : iChainSeq (fun X ↦ X.pseudoFrobeniusSet) S 2 = ⊤ := by
    rw [iChainSeq_add_one (k := 1), hstep1]; exact hstepT1
  have hmuT : muChain (fun X ↦ X.pseudoFrobeniusSet) T = 1 := by
    rw [muChain_eq_succ_of_ne_top hT hTne proposition13_one, hstepT1, muChain_top]
  exact ⟨hstep1, hstep2, by rw [muChain_eq_succ_of_ne_top hS hSne proposition13_one, hstep1, hmuT]⟩
private lemma mem_closure_four_six_nine_eleven_iff (n : ℕ) :
    n ∈ AddSubmonoid.closure ({4, 6, 9, 11} : Set ℕ) ↔ n = 0 ∨ n = 4 ∨ n = 6 ∨ 8 ≤ n := by
  have h4 : (4 : ℕ) ∈ AddSubmonoid.closure ({4, 6, 9, 11} : Set ℕ) := subset_closure (by simp)
  have h6 : (6 : ℕ) ∈ AddSubmonoid.closure ({4, 6, 9, 11} : Set ℕ) := subset_closure (by simp)
  exact mem_closure_tail_iff (fun k ↦ k = 0 ∨ k = 4 ∨ k = 6 ∨ 8 ≤ k) (Or.inl rfl)
    (fun _ _ _ _ ↦ by omega) (by rintro g (rfl | rfl | rfl | rfl) <;> omega) 8 h4 (by decide)
    (by rintro k hk (rfl | rfl | rfl | h8) <;> [exact zero_mem _; exact h4; exact h6; omega])
    (by intro k hk1 hk2; interval_cases k <;> [exact add_mem h4 h4; exact subset_closure (by simp);
       exact add_mem h4 h6; exact subset_closure (by simp)]) n
/-- For `S = ⟨4, 6, 9, 11⟩`, `C(S) = 2`,
      while `muChain (fun X ↦ X.pseudoFrobeniusSet) S = 3 ≠ 2`. -/
theorem remark_four_six_nine_eleven : let S := AddSubmonoid.closure ({4, 6, 9, 11} : Set ℕ)
    numericalComplexity S = 2 ∧
      iChainSeq (fun X ↦ X.pseudoFrobeniusSet) S 1 = AddSubmonoid.closure ({2, 5} : Set ℕ) ∧
      iChainSeq (fun X ↦ X.pseudoFrobeniusSet) S 2 = AddSubmonoid.closure ({2, 3} : Set ℕ) ∧
      iChainSeq (fun X ↦ X.pseudoFrobeniusSet) S 3 = ⊤ ∧
      muChain (fun X ↦ X.pseudoFrobeniusSet) S = 3 ∧
      muChain (fun X ↦ X.pseudoFrobeniusSet) S ≠ numericalComplexity S := by
  intro S; obtain ⟨hS, hSne, hm, hF⟩ := numericalProps_of_bounds (m := 4) (f := 7)
    (subset_closure (by simp) : (4 : ℕ) ∈ S) (by decide)
    (fun _ hx _ ↦ by rw [mem_closure_four_six_nine_eleven_iff] at hx; omega)
    (fun h7 ↦ by rw [mem_closure_four_six_nine_eleven_iff] at h7; omega)
    (fun n hn ↦ (mem_closure_four_six_nine_eleven_iff n).mpr (by omega))
  have hC : numericalComplexity S = 2 := by
    rw [theorem21_numericalComplexity_eq_iff hS hSne 2, hm, hF]; norm_num
  have hstep1 : iChainSeq (fun X ↦ X.pseudoFrobeniusSet) S 1 = AddSubmonoid.closure ({2,
      5} : Set ℕ) :=
    unionIntSubset_pf_eq rfl hS hSne (A := {2, 5, 7})
      (by rintro _ (rfl | rfl | rfl) <;> [exact ⟨2, rfl⟩; exact ⟨5, rfl⟩; exact ⟨7, rfl⟩])
      (fun n ↦ by dsimp [S]; simp [mem_closure_four_six_nine_eleven_iff]; norm_cast; omega)
      (fun n ↦ by
        dsimp [S]; rw [mem_closure_two_five_iff, mem_closure_four_six_nine_eleven_iff]; simp; omega)
  obtain ⟨h25_1, h25_2, h25_mu⟩ := chain_pf_two_five
  have hmu : muChain (fun X ↦ X.pseudoFrobeniusSet) S = 3 := by
    rw [muChain_eq_succ_of_ne_top hS hSne proposition13_one, hstep1, h25_mu]
  exact ⟨hC, hstep1, by rw [iChainSeq_add_one (k := 1), hstep1, h25_1],
    by rw [show (3 : ℕ) = 2 + 1 from rfl, iChainSeq_add_one (k := 2), hstep1, h25_2], hmu,
    by rw [hC, hmu]; decide⟩
private lemma mem_closure_five_seven_nine_eleven_thirteen_iff (n : ℕ) :
    n ∈ AddSubmonoid.closure ({5, 7, 9, 11, 13} : Set ℕ) ↔ n = 0 ∨ n = 5 ∨ n = 7 ∨ 9 ≤ n := by
  have h5 : (5 : ℕ) ∈ AddSubmonoid.closure ({5, 7, 9, 11, 13} : Set ℕ) := subset_closure (by simp)
  have h7 : (7 : ℕ) ∈ AddSubmonoid.closure ({5, 7, 9, 11, 13} : Set ℕ) := subset_closure (by simp)
  exact mem_closure_tail_iff (fun k ↦ k = 0 ∨ k = 5 ∨ k = 7 ∨ 9 ≤ k) (Or.inl rfl)
    (fun _ _ _ _ ↦ by omega) (by rintro g (rfl | rfl | rfl | rfl | rfl) <;> omega) 9 h5
    (by decide) (by rintro k hk (rfl | rfl | rfl | h9) <;> [exact zero_mem _; exact h5; exact h7;
      omega]) (by intro k hk1 hk2; interval_cases k <;> [exact subset_closure (by simp);
      exact add_mem h5 h5; exact subset_closure (by simp); exact add_mem h5 h7;
      exact subset_closure (by simp)]) n
/-- For `S = ⟨5, 7, 9, 11, 13⟩`, `F(S) = 8`, `C(S) = 2`,
      and `muChain (fun X ↦ X.pseudoFrobeniusSet) S = 3`. -/
theorem remark_five_seven_nine_eleven_thirteen :
    let S := AddSubmonoid.closure ({5, 7, 9, 11, 13} : Set ℕ)
    S.numericalFrobenius = 8 ∧ numericalComplexity S = 2 ∧
      muChain (fun X ↦ X.pseudoFrobeniusSet) S = 3 := by
  intro S; obtain ⟨hS, hSne, hm, hF⟩ := numericalProps_of_bounds (m := 5) (f := 8)
    (subset_closure (by simp) : (5 : ℕ) ∈ S) (by decide)
    (fun _ hx _ ↦ by rw [mem_closure_five_seven_nine_eleven_thirteen_iff] at hx; omega)
    (fun h8 ↦ by rw [mem_closure_five_seven_nine_eleven_thirteen_iff] at h8; omega)
    (fun n hn ↦ (mem_closure_five_seven_nine_eleven_thirteen_iff n).mpr (by omega))
  have hC : numericalComplexity S = 2 := by
    rw [theorem21_numericalComplexity_eq_iff hS hSne 2, hm, hF]; norm_num
  have hstep1 : iChainSeq (fun X ↦ X.pseudoFrobeniusSet) S 1 = AddSubmonoid.closure ({2,
      5} : Set ℕ) :=
    unionIntSubset_pf_eq rfl hS hSne (A := {2, 4, 6, 8}) (by rintro _ (rfl | rfl | rfl | rfl) <;>
        [exact ⟨2, rfl⟩; exact ⟨4, rfl⟩; exact ⟨6, rfl⟩; exact ⟨8, rfl⟩])
      (fun n ↦ by dsimp [S]; simp [mem_closure_five_seven_nine_eleven_thirteen_iff]; norm_cast;
                  omega)
      (fun n ↦ by dsimp [S]; rw [mem_closure_two_five_iff,
        mem_closure_five_seven_nine_eleven_thirteen_iff]; simp; norm_cast; omega)
  exact ⟨hF, hC, by
    rw [muChain_eq_succ_of_ne_top hS hSne proposition13_one, hstep1, chain_pf_two_five.2.2]⟩
private lemma mem_closure_four_six_nine_iff (n : ℕ) : n ∈ AddSubmonoid.closure ({4, 6, 9} : Set ℕ) ↔
    n = 0 ∨ n = 4 ∨ n = 6 ∨ n = 8 ∨ n = 9 ∨ n = 10 ∨ 12 ≤ n := by
  have h4 : (4 : ℕ) ∈ AddSubmonoid.closure ({4, 6, 9} : Set ℕ) := subset_closure (by simp)
  have h6 : (6 : ℕ) ∈ AddSubmonoid.closure ({4, 6, 9} : Set ℕ) := subset_closure (by simp)
  have h9 : (9 : ℕ) ∈ AddSubmonoid.closure ({4, 6, 9} : Set ℕ) := subset_closure (by simp)
  exact mem_closure_tail_iff (fun k ↦ k = 0 ∨ k = 4 ∨ k = 6 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ 12 ≤ k)
    (Or.inl rfl) (fun _ _ _ _ ↦ by omega) (by rintro g (rfl | rfl | rfl) <;> omega) 12 h4
    (by decide) (by rintro k hk (rfl | rfl | rfl | rfl | rfl | rfl | h12) <;>
      first | exact zero_mem _ | exact h4 | exact h6 | exact add_mem h4 h4 | exact h9 |
        exact add_mem h4 h6 | omega)
    (by intro k hk1 hk2; interval_cases k <;> [exact add_mem h6 h6; exact add_mem h4 h9;
       exact add_mem h4 (add_mem h4 h6); exact add_mem h6 h9]) n
/-- For `S = ⟨4, 6, 9⟩`, `C(S) = 3 < 4 = muChain (fun X ↦ X.pseudoFrobeniusSet) S`. -/
theorem remark_four_six_nine : let S := AddSubmonoid.closure ({4, 6, 9} : Set ℕ)
    numericalComplexity S = 3 ∧ muChain (fun X ↦ X.pseudoFrobeniusSet) S = 4 ∧
      numericalComplexity S < muChain (fun X ↦ X.pseudoFrobeniusSet) S := by
  intro S; obtain ⟨hS, hSne, hm, hF⟩ := numericalProps_of_bounds (m := 4) (f := 11)
    (subset_closure (by simp) : (4 : ℕ) ∈ S) (by decide)
    (fun _ hx _ ↦ by rw [mem_closure_four_six_nine_iff] at hx; omega)
    (fun h11 ↦ by rw [mem_closure_four_six_nine_iff] at h11; omega)
    (fun n hn ↦ (mem_closure_four_six_nine_iff n).mpr (by omega))
  have hC : numericalComplexity S = 3 := by
    rw [theorem21_numericalComplexity_eq_iff hS hSne 3, hm, hF]; norm_num
  have hstep1 : iChainSeq (fun X ↦ X.pseudoFrobeniusSet) S 1 = AddSubmonoid.closure ({4, 6, 9,
      11} : Set ℕ) :=
    unionIntSubset_pf_eq rfl hS hSne (A := {11}) (fun _ h ↦ ⟨11, (Set.mem_singleton_iff.mp h).symm⟩)
      (fun n ↦ by dsimp [S]; simp [mem_closure_four_six_nine_iff]; norm_cast; omega) (fun n ↦ by
        dsimp [S]; rw [mem_closure_four_six_nine_eleven_iff, mem_closure_four_six_nine_iff]
        simp; norm_cast; omega)
  have hmu : muChain (fun X ↦ X.pseudoFrobeniusSet) S = 4 := by
    rw [muChain_eq_succ_of_ne_top hS hSne
    proposition13_one, hstep1, remark_four_six_nine_eleven.2.2.2.2.1]
  exact ⟨hC, hmu, by rw [hC, hmu]; decide⟩
/-- For `S = ⟨5, 7⟩`, `C(S) = 5 < 6 = muChain (fun X ↦ X.pseudoFrobeniusSet) S`. -/
theorem remark_five_seven : let S := AddSubmonoid.closure ({5, 7} : Set ℕ)
    numericalComplexity S = 5 ∧ muChain (fun X ↦ X.pseudoFrobeniusSet) S = 6 ∧
      numericalComplexity S < muChain (fun X ↦ X.pseudoFrobeniusSet) S := by
  intro S; have hS : S.IsNumericalSemigroup :=
    (isNumericalSemigroup_closure_pair_iff 5 7).mpr (by decide)
  obtain ⟨_, _, hC⟩ := example23_closure_five_seven
  have hSne : S ≠ ⊤ := ne_top_of_one_notMem fun h1 ↦ by rw [mem_closure_five_seven_iff] at h1; omega
  obtain ⟨hC1, hC1_ne, _, _⟩ := props_S1_five_seven
  obtain ⟨hC2, hC2_ne, _, _⟩ := props_S2_five_seven
  have hstep1 : iChainSeq (fun X ↦ X.pseudoFrobeniusSet) S 1 = AddSubmonoid.closure ({5, 7,
      23} : Set ℕ) :=
    unionIntSubset_pf_eq rfl hS hSne (A := {23}) (fun _ h ↦ ⟨23, (Set.mem_singleton_iff.mp h).symm⟩)
      (fun n ↦ by dsimp [S]; simp [mem_closure_five_seven_iff]; norm_cast; omega) (fun n ↦ by
        dsimp [S]; rw [mem_S1_five_seven_iff, mem_closure_five_seven_iff]; simp; norm_cast; omega)
  have hstep12 : iChainSeq (fun X ↦ X.pseudoFrobeniusSet) (AddSubmonoid.closure ({5, 7,
      23} : Set ℕ)) 1 =
      AddSubmonoid.closure ({5, 7, 16, 18} : Set ℕ) :=
    unionIntSubset_pf_eq rfl hC1 hC1_ne (A := {16, 18})
    (by rintro _ (rfl | rfl) <;> [exact ⟨16, rfl⟩; exact ⟨18, rfl⟩])
    (fun n ↦ by simp [mem_S1_five_seven_iff]; norm_cast; omega)
    (fun n ↦ by rw [mem_S2_five_seven_iff, mem_S1_five_seven_iff]; simp; norm_cast; omega)
  have hstep23 : iChainSeq (fun X ↦ X.pseudoFrobeniusSet) (AddSubmonoid.closure ({5, 7, 16,
      18} : Set ℕ)) 1 =
      AddSubmonoid.closure ({5, 7, 9, 11, 13} : Set ℕ) :=
    unionIntSubset_pf_eq rfl hC2 hC2_ne (A := {9, 11, 13})
    (by rintro _ (rfl | rfl | rfl) <;> [exact ⟨9, rfl⟩; exact ⟨11, rfl⟩; exact ⟨13, rfl⟩])
    (fun n ↦ by simp [mem_S2_five_seven_iff]; norm_cast; omega) (fun n ↦ by
      rw [mem_closure_five_seven_nine_eleven_thirteen_iff, mem_S2_five_seven_iff]; simp; omega)
  have hmu : muChain (fun X ↦ X.pseudoFrobeniusSet) S = 6 := by
    rw [muChain_eq_succ_of_ne_top hS hSne proposition13_one, hstep1,
      muChain_eq_succ_of_ne_top hC1 hC1_ne proposition13_one, hstep12,
      muChain_eq_succ_of_ne_top hC2 hC2_ne proposition13_one, hstep23,
      remark_five_seven_nine_eleven_thirteen.2.2]
  exact ⟨hC, hmu, by rw [hC, hmu]; decide⟩
/-- The numerical semigroup `S_k = {0, m, 2m, ..., km} ∪ {km + 1, →}`. -/
def stepMultSubmonoid (m k : ℕ) : AddSubmonoid ℕ where
  carrier := {n : ℕ | (∃ j ≤ k, n = j * m) ∨ k * m + 1 ≤ n}
  zero_mem' := Or.inl ⟨0, Nat.zero_le k, by simp⟩
  add_mem' := by
    rintro a b (⟨ja, hja, rfl⟩ | ha) (⟨jb, hjb, rfl⟩ | hb)
    · by_cases hsum : ja + jb ≤ k; · exact Or.inl ⟨ja + jb, hsum, by ring⟩
      rcases eq_or_ne m 0 with rfl | hm0; · exact Or.inl ⟨0, Nat.zero_le k, by simp⟩
      have h2 : (k + 1) * m ≤ (ja + jb) * m := Nat.mul_le_mul_right m (by omega)
      have hadd : (ja + jb) * m = ja * m + jb * m := by ring
      rw [add_mul, one_mul, hadd] at h2; exact Or.inr (by change k * m + 1 ≤ ja * m + jb * m; omega)
    · exact Or.inr (by have : k * m + 1 ≤ b := hb; change k * m + 1 ≤ ja * m + b; omega)
    · exact Or.inr (by have : k * m + 1 ≤ a := ha; change k * m + 1 ≤ a + jb * m; omega)
    · exact Or.inr (by have : k * m + 1 ≤ a := ha; change k * m + 1 ≤ a + b; omega)
/-- Underlying-set identity for `stepMultSubmonoid`. -/
theorem coe_stepMultSubmonoid (m k : ℕ) :
    (stepMultSubmonoid m k : Set ℕ) = {n : ℕ | (∃ j ≤ k, n = j * m) ∨ k * m + 1 ≤ n} := rfl
/-- Membership characterization of `stepMultSubmonoid`. -/
@[simp, grind =] theorem mem_stepMultSubmonoid_iff (m k n : ℕ) :
    n ∈ stepMultSubmonoid m k ↔ (∃ j ≤ k, n = j * m) ∨ k * m + 1 ≤ n := Iff.rfl
/-- For `k = 0`, `stepMultSubmonoid m 0 = ⊤`. -/
@[simp] theorem stepMultSubmonoid_zero (m : ℕ) : stepMultSubmonoid m 0 = ⊤ := by
  ext n; simp only [mem_stepMultSubmonoid_iff, Nat.le_zero, exists_eq_left, zero_mul, mem_top,
    iff_true]; omega
/-- Every `stepMultSubmonoid m k` is a numerical semigroup. -/
theorem isNumericalSemigroup_stepMultSubmonoid (m k : ℕ) :
    (stepMultSubmonoid m k).IsNumericalSemigroup :=
  (isNumericalSemigroup_iff_exists_bound _).mpr ⟨k * m + 1, fun _ hn ↦ Or.inr hn⟩
private lemma stepMultSubmonoid_multiplicity {m k : ℕ} (hm : 2 ≤ m) (hk : 1 ≤ k) :
    (stepMultSubmonoid m k).numericalMultiplicity = m := by
  refine le_antisymm (numericalMultiplicity_le (Or.inl ⟨1, hk, by simp⟩) (by omega)) ?_
  have hmem := numericalMultiplicity_mem (isNumericalSemigroup_stepMultSubmonoid m k)
  have := numericalMultiplicity_pos (isNumericalSemigroup_stepMultSubmonoid m k)
  rcases (mem_stepMultSubmonoid_iff m k _).mp hmem with ⟨j, _, hj⟩ | hge
  · rcases eq_or_ne j 0 with rfl | hj0; · simp at hj; omega
    exact hj ▸ Nat.le_mul_of_pos_left m (Nat.pos_of_ne_zero hj0)
  · have := Nat.le_mul_of_pos_left m hk; omega
private lemma stepMultSubmonoid_ne_top {m k : ℕ} (hm : 2 ≤ m) (hk : 1 ≤ k) :
    stepMultSubmonoid m k ≠ ⊤ := ne_top_of_one_notMem fun h1 ↦ by
  rcases (mem_stepMultSubmonoid_iff m k 1).mp h1 with ⟨j, _, hj⟩ | hge
  · rcases eq_or_ne j 0 with rfl | hj0; · omega
    have := Nat.le_mul_of_pos_left m (Nat.pos_of_ne_zero hj0); omega
  · have : 2 ≤ k * m := (by nlinarith); omega
private lemma stepMultSubmonoid_notMem_of_ge {m k n : ℕ} (hm : 2 ≤ m) (hk : 1 ≤ k)
    (hlo : (k - 1) * m + 1 ≤ n) (hhi : n ≤ k * m - 1) : n ∉ stepMultSubmonoid m k := by
  rintro (⟨j, hj, rfl⟩ | hge)
  · have hj_lt : j < k := by
      by_contra! hjge; have := Nat.mul_le_mul_right m hjge
      have : 1 ≤ k * m := (by nlinarith); omega
    have := Nat.mul_le_mul_right m (by omega : j ≤ k - 1); omega
  · have : 1 ≤ k * m := (by nlinarith); omega
private lemma stepMultSubmonoid_pf {m k : ℕ} (hm : 2 ≤ m) (hk : 1 ≤ k) :
    (stepMultSubmonoid m k).pseudoFrobeniusSet =
      Set.Icc (((k - 1) * m + 1 : ℕ) : ℤ) ((k * m - 1 : ℕ) : ℤ) := by
  have hSk := isNumericalSemigroup_stepMultSubmonoid m k
  have hSk_ne := stepMultSubmonoid_ne_top hm hk
  have hm_eq := stepMultSubmonoid_multiplicity hm hk; have := pred_mul_add hk m
  ext x; simp only [Set.mem_Icc]; constructor
  · intro hx; have hto : (x.toNat : ℤ) = x :=
      Int.toNat_of_nonneg (pos_of_mem_pseudoFrobeniusSet hSk hSk_ne hx).le
    have hx_not : x.toNat ∉ stepMultSubmonoid m k :=
      fun hmem ↦ (mem_pseudoFrobeniusSet_iff.mp hx).1 x.toNat hmem hto
    have hx_le : x.toNat ≤ k * m - 1 := by
      by_contra! hgt; rcases eq_or_lt_of_le (by omega : k * m ≤ x.toNat) with heq | hgt'
      · exact hx_not (Or.inl ⟨k, le_rfl, heq.symm⟩)
      · exact hx_not (Or.inr (by omega))
    have hx_ge : (k - 1) * m + 1 ≤ x.toNat := by
      by_contra! hlt; have hsum := (natCast_mem_pseudoFrobeniusSet_iff.mp (hto ▸ hx)).2 m
        (Or.inl ⟨1, hk, by simp⟩) (by omega)
      rcases (mem_stepMultSubmonoid_iff m k _).mp hsum with ⟨j, _, hj⟩ | hge
      · have hj1 : 1 ≤ j := Nat.pos_of_ne_zero fun hjz ↦ by subst hjz; simp at hj; omega
        have := pred_mul_add hj1 m; have hj_le : j - 1 ≤ k := by
          by_contra! hjgt; have hmul := Nat.mul_le_mul_right m (by omega : k + 1 ≤ j - 1)
          rw [add_mul, one_mul] at hmul; omega
        exact hx_not (Or.inl ⟨j - 1, hj_le, by omega⟩)
      · omega
    omega
  · rintro ⟨hlo, hhi⟩; have hto : (x.toNat : ℤ) = x := Int.toNat_of_nonneg (by omega)
    rw [← hto, natCast_mem_pseudoFrobeniusSet_iff]
    refine ⟨stepMultSubmonoid_notMem_of_ge hm hk (by omega) (by omega), fun s hs hs0 ↦ ?_⟩
    have := hm_eq ▸ numericalMultiplicity_le hs (Nat.pos_of_ne_zero hs0); exact Or.inr (by omega)
/-- For `2 ≤ m` and `1 ≤ k`, `S_k = {0, m, 2m, ..., km} ∪ {km + 1, →}` satisfies
`PF(S_k) = {(k - 1) * m + 1, ..., k * m - 1}`, `C(S_k) = k`, and
`muChain (fun X ↦ X.pseudoFrobeniusSet) S_k = k`. -/
theorem remark_family_step_mult {m k : ℕ} (hm : 2 ≤ m) (hk : 1 ≤ k) :
    (stepMultSubmonoid m k).pseudoFrobeniusSet =
        Set.Icc (((k - 1) * m + 1 : ℕ) : ℤ) ((k * m - 1 : ℕ) : ℤ) ∧
      numericalComplexity (stepMultSubmonoid m k) = k ∧
      muChain (fun X ↦ X.pseudoFrobeniusSet) (stepMultSubmonoid m k) = k := by
  have hC : ∀ k : ℕ, 1 ≤ k → numericalComplexity (stepMultSubmonoid m k) = k := fun k hk ↦ by
    have hSk := isNumericalSemigroup_stepMultSubmonoid m k
    have hSk_ne := stepMultSubmonoid_ne_top hm hk
    have hm_eq := stepMultSubmonoid_multiplicity hm hk; have := pred_mul_add hk m
    have hkm1 : 1 ≤ k * m := (by nlinarith)
    have hF : (stepMultSubmonoid m k).numericalFrobenius = ((k * m - 1 : ℕ) : ℤ) := by
      rw [numericalFrobenius_eq_natCast_iff]
      refine ⟨stepMultSubmonoid_notMem_of_ge hm hk (by omega) le_rfl, fun t ht ↦ ?_⟩
      rcases eq_or_lt_of_le (by omega : k * m ≤ t) with rfl | hgt <;>
        [exact Or.inl ⟨k, le_rfl, rfl⟩; exact Or.inr (by omega)]
    rw [theorem21_numericalComplexity_eq_iff hSk hSk_ne k, hm_eq, hF]
    have : ((k : ℤ) - 1) * m = (k * m : ℤ) - m := (by ring); omega
  have hmu : ∀ k : ℕ, muChain (fun X ↦ X.pseudoFrobeniusSet) (stepMultSubmonoid m k) = k :=
    fun k ↦ by
    induction k with
    | zero => rw [stepMultSubmonoid_zero, muChain_top]
    | succ k ih =>
      have hk1 : 1 ≤ k + 1 := Nat.succ_pos k
      have hSk := isNumericalSemigroup_stepMultSubmonoid m (k + 1)
      have hSk_ne := stepMultSubmonoid_ne_top hm hk1; have hPFk := stepMultSubmonoid_pf hm hk1
      have hstep : iChainSeq (fun X ↦ X.pseudoFrobeniusSet) (stepMultSubmonoid m (k + 1)) 1 =
          stepMultSubmonoid m k := by
        rw [iChainSeq_one_of_ne_top hSk_ne]
        refine unionIntSubset_eq_of_mem hSk hSk_ne (proposition13_one _ hSk hSk_ne).2 fun n ↦ ?_
        rw [mem_stepMultSubmonoid_iff, mem_stepMultSubmonoid_iff, hPFk, Set.mem_Icc]
        simp only [Nat.add_sub_cancel]; have : (k + 1) * m = k * m + m := by ring
        refine ⟨?_, ?_⟩
        · rintro (⟨j, hj, rfl⟩ | hge); · exact Or.inl (Or.inl ⟨j, by omega, rfl⟩)
          · by_cases hlt : n ≤ (k + 1) * m - 1
            · exact Or.inr ⟨by exact_mod_cast hge, by exact_mod_cast hlt⟩
            · rcases eq_or_lt_of_le (by omega : (k + 1) * m ≤ n) with rfl | hgt <;>
                [exact Or.inl (Or.inl ⟨k + 1, le_rfl, rfl⟩); exact Or.inl (Or.inr (by omega))]
        · rintro ((⟨j, hj, rfl⟩ | hge) | ⟨hlo, _⟩)
          · rcases lt_or_eq_of_le hj with hlt | rfl <;>
              [exact Or.inl ⟨j, by omega, rfl⟩; exact Or.inr (by omega)]
          · exact Or.inr (by omega)
          · exact Or.inr (by omega)
      rw [muChain_eq_succ_of_ne_top hSk hSk_ne proposition13_one, hstep, ih]
  exact ⟨stepMultSubmonoid_pf hm hk, hC k hk, hmu k⟩
/-- The numerical semigroup `S = {0, 2k, 3k, 4k, →}` from Section 3 Remark. -/
def twoThreeFourMultSubmonoid (k : ℕ) : AddSubmonoid ℕ where
  carrier := {n : ℕ | n = 0 ∨ n = 2 * k ∨ n = 3 * k ∨ 4 * k ≤ n}; zero_mem' := Or.inl rfl
  add_mem' := by
    intro a b ha hb; rcases ha with rfl | rfl | rfl | ha; · simpa using hb
    · rcases hb with rfl | rfl | rfl | hb <;> [exact Or.inr (Or.inl (by simp));
        exact Or.inr (Or.inr (Or.inr (by omega))); exact Or.inr (Or.inr (Or.inr (by omega)));
        exact Or.inr (Or.inr (Or.inr (by omega)))]
    · rcases hb with rfl | rfl | rfl | hb <;> [exact Or.inr (Or.inr (Or.inl (by simp)));
        exact Or.inr (Or.inr (Or.inr (by omega))); exact Or.inr (Or.inr (Or.inr (by omega)));
        exact Or.inr (Or.inr (Or.inr (by omega)))]
    · exact Or.inr (Or.inr (Or.inr (by have : 4 * k ≤ a := ha; omega)))
/-- Underlying-set identity for `twoThreeFourMultSubmonoid`. -/
theorem coe_twoThreeFourMultSubmonoid (k : ℕ) :
    (twoThreeFourMultSubmonoid k : Set ℕ) =
      {n : ℕ | n = 0 ∨ n = 2 * k ∨ n = 3 * k ∨ 4 * k ≤ n} := rfl
/-- Membership characterization of `twoThreeFourMultSubmonoid`. -/
@[simp, grind =] theorem mem_twoThreeFourMultSubmonoid_iff (k n : ℕ) :
    n ∈ twoThreeFourMultSubmonoid k ↔ n = 0 ∨ n = 2 * k ∨ n = 3 * k ∨ 4 * k ≤ n := Iff.rfl
/-- For `k ≥ 2`, `S = {0, 2k, 3k, 4k, →}` satisfies
`PF(S) = {k} ∪ ([2k + 1, 4k - 1] \ {3k})`, `C(S) = 2`,
`iChainSeq (fun X ↦ X.pseudoFrobeniusSet) S 1 = stepMultSubmonoid k 2`,
      and `muChain (fun X ↦ X.pseudoFrobeniusSet) S = 3`. -/
theorem remark_family_two_three_four_mult {k : ℕ} (hk : 2 ≤ k) :
    let S := twoThreeFourMultSubmonoid k
    S.pseudoFrobeniusSet = {(k : ℤ)} ∪
        (Set.Icc ((2 * k + 1 : ℕ) : ℤ) ((4 * k - 1 : ℕ) : ℤ) \ {((3 * k : ℕ) : ℤ)}) ∧
      numericalComplexity S = 2 ∧
      iChainSeq (fun X ↦ X.pseudoFrobeniusSet) S 1 = stepMultSubmonoid k 2 ∧
      muChain (fun X ↦ X.pseudoFrobeniusSet) S = 3 ∧
      numericalComplexity S < muChain (fun X ↦ X.pseudoFrobeniusSet) S := by
  intro S; have hmem_S : ∀ n, n ∈ S ↔ n = 0 ∨ n = 2 * k ∨ n = 3 * k ∨ 4 * k ≤ n := fun _ ↦ Iff.rfl
  have hS : S.IsNumericalSemigroup :=
    (isNumericalSemigroup_iff_exists_bound _).mpr ⟨4 * k, fun _ hn ↦ Or.inr (Or.inr (Or.inr hn))⟩
  have hSne : S ≠ ⊤ := ne_top_of_one_notMem fun h1 ↦ by rw [hmem_S] at h1; omega
  have hm : S.numericalMultiplicity = 2 * k := by
    refine le_antisymm (numericalMultiplicity_le (Or.inr (Or.inl rfl)) (by omega)) ?_
    have hmem := numericalMultiplicity_mem hS; have := numericalMultiplicity_pos hS
    rw [hmem_S] at hmem; rcases hmem with h | h | h | h <;> omega
  have hF : S.numericalFrobenius = ((4 * k - 1 : ℕ) : ℤ) :=
    (numericalFrobenius_eq_natCast_iff S _).mpr
      ⟨by rw [hmem_S]; omega, fun _ hn ↦ Or.inr (Or.inr (Or.inr (by omega)))⟩
  have hC : numericalComplexity S = 2 := by
    rw [theorem21_numericalComplexity_eq_iff hS hSne 2, hm, hF]; omega
  have hPF : S.pseudoFrobeniusSet = {(k : ℤ)} ∪
      (Set.Icc ((2 * k + 1 : ℕ) : ℤ) ((4 * k - 1 : ℕ) : ℤ) \ {((3 * k : ℕ) : ℤ)}) := by
    ext x; simp only [Set.mem_union, Set.mem_sdiff, Set.mem_singleton_iff, Set.mem_Icc]; constructor
    · intro hx; have hto : (x.toNat : ℤ) = x :=
        Int.toNat_of_nonneg (pos_of_mem_pseudoFrobeniusSet hS hSne hx).le
      have hxnot : x.toNat ∉ S := fun hm ↦ (mem_pseudoFrobeniusSet_iff.mp hx).1 x.toNat hm hto
      have hs2 := (natCast_mem_pseudoFrobeniusSet_iff.mp (hto ▸ hx)).2 (2 * k)
        (Or.inr (Or.inl rfl)) (by omega); rw [hmem_S] at hxnot hs2; omega
    · rintro (rfl | ⟨⟨hlo, hhi⟩, hne3⟩)
      · rw [natCast_mem_pseudoFrobeniusSet_iff]; refine ⟨by rw [hmem_S]; omega, fun s hs hs0 ↦ ?_⟩
        rw [hmem_S] at hs; rw [hmem_S]; rcases hs with rfl | rfl | rfl | hge <;> [exact absurd rfl
          hs0; exact Or.inr (Or.inr (Or.inl (by ring))); exact Or.inr (Or.inr (Or.inr (by omega)));
          exact Or.inr (Or.inr (Or.inr (by omega)))]
      · have hto : (x.toNat : ℤ) = x := Int.toNat_of_nonneg (by omega)
        rw [← hto, natCast_mem_pseudoFrobeniusSet_iff]
        refine ⟨by rw [hmem_S]; omega, fun s hs hs0 ↦ ?_⟩
        have := hm ▸ numericalMultiplicity_le hs (Nat.pos_of_ne_zero hs0)
        rw [hmem_S]; exact Or.inr (Or.inr (Or.inr (by omega)))
  have hstep1 : iChainSeq (fun X ↦ X.pseudoFrobeniusSet) S 1 = stepMultSubmonoid k 2 := by
    rw [iChainSeq_one_of_ne_top hSne]
    refine unionIntSubset_eq_of_mem hS hSne (proposition13_one _ hS hSne).2 fun n ↦ ?_
    simp only [mem_stepMultSubmonoid_iff, hmem_S, hPF, Set.mem_union, Set.mem_sdiff,
      Set.mem_singleton_iff, Set.mem_Icc]; constructor
    · rintro (⟨j, hj, rfl⟩ | hge)
      · interval_cases j <;> [exact Or.inl (Or.inl (by simp)); exact Or.inr (Or.inl (by simp));
          exact Or.inl (Or.inr (Or.inl rfl))]
      · by_cases h2k : n ≤ 2 * k; · exact Or.inl (Or.inr (Or.inl (by omega)))
        · by_cases h3k : n = 3 * k; · exact Or.inl (Or.inr (Or.inr (Or.inl h3k)))
          · by_cases h4k : n ≤ 4 * k - 1
            · exact Or.inr (Or.inr ⟨⟨by exact_mod_cast (by omega : 2 * k + 1 ≤ n),
                by exact_mod_cast h4k⟩, by exact_mod_cast h3k⟩)
            · exact Or.inl (Or.inr (Or.inr (Or.inr (by omega))))
    · rintro ((rfl | rfl | rfl | hge) | (hk_eq | ⟨⟨hlo, _⟩, _⟩)) <;>
        [exact Or.inl ⟨0, by decide, by simp⟩; exact Or.inl ⟨2, by decide, by ring⟩;
          exact Or.inr (by omega); exact Or.inr (by omega);
          exact Or.inl ⟨1, by decide, by exact_mod_cast (by omega : n = 1 * k)⟩;
          exact Or.inr (by omega)]
  have hmu : muChain (fun X ↦ X.pseudoFrobeniusSet) S = 3 := by
    rw [muChain_eq_succ_of_ne_top hS hSne
    proposition13_one, hstep1, (remark_family_step_mult hk (by decide)).2.2]
  exact ⟨hPF, hC, hstep1, hmu, by omega⟩
end ExamplesAndRemark
end Papers.arxiv_2202_00920
