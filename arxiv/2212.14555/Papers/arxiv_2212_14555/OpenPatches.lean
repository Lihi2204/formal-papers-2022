module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Max Sklar, "Relative Probability on Finite Outcome Spaces: A Systematic Examination of its
Axiomatization, Properties, and Applications", arXiv:2212.14555 (v3),
https://arxiv.org/abs/2212.14555. Original paper copyright (c) 2022 the author, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Papers.arxiv_2212_14555.Composition
public import Papers.arxiv_2212_14555.Topology

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Open Patches and Recursive Basis Topology on Relative Probability Space (`arXiv:2212.14555v3`)

Formalization of Appendix A (`\section{Topology and Limits in Relative Probability Space}`,
`main.tex:1444–1656`) of Max Sklar, *Relative Probability on Finite Outcome Spaces: A Systematic
Examination of its Axiomatization, Properties, and Applications*
(`main.tex`, `arXiv:2212.14555v3`), under standard Lean axioms.

## Main declarations

- `rpfFinTwo_eq_of_apply_zero_one`, `rpfFinTwoEquiv`, `totalRPFFinTwoEquiv`,
  `totalRPFFinTwoHomeomorph`: `RelProbFun (Fin 2) ≃ WildcardMagnitude` and `TotalRPF 2 ≃ₜ ℝ≥0∞`.
- `compFinset`, `extractSub`, `extractTop`, `continuous_extractSub`, `continuous_extractTop`,
  `composeTotalRPF`, `extractSub_composeTotalRPF`, `extractTop_composeTotalRPF`,
  `composeTotalRPF_extract`, `patchCompSet`, `patchCompSet_eq_image`: component extraction,
  composition, continuity, and round-trip identities on `TotalRPF K`.
- `IsInteriorOpenPatch`, `IsFacetPatch`, `IsExteriorOpenPatch`, `IsOpenPatch`,
  `openPatchTopology`: recursive open-patch predicates and topology (`main.tex:1484–1653`).
- `totallyMutuallyPossible_of_mem_isInteriorOpenPatch`, `possible_of_mem_isFacetPatch`,
  `isOpen_of_isInteriorOpenPatch`, `isOpen_of_isFacetPatch`, `isOpen_of_isExteriorOpenPatch`,
  `isOpen_of_isOpenPatch`, `openPatchTopology_le_induced`, `openPatchTopology_eq_induced_two`.
- `fig10InteriorPatch`, `fig11FacetPatch`, `fig11EdgeCornerExteriorPatch`,
  `fig11CornerExteriorPatch`, `loseInfoLimitTotalRPF_mem_fig11CornerExteriorPatch`,
  `altCornerTotalRPF_certain_and_not_mem_fig11CornerExteriorPatch`: concrete `Fin 3` witnesses.

## Source correspondence

- `main.tex` (`arXiv:2212.14555v3`, Appendix A, lines 1444–1656):
  - Two-outcome characterization (`main.tex:1474–1482`): `rpfFinTwo_eq_of_apply_zero_one`,
    `rpfFinTwoEquiv`, `totalRPFFinTwoHomeomorph`.
  - Interior, facet, exterior, and open patches (`main.tex:1484–1655`): `IsInteriorOpenPatch`,
    `IsFacetPatch`, `IsExteriorOpenPatch`, `IsOpenPatch`, `openPatchTopology`,
    `isOpen_of_isOpenPatch`, `openPatchTopology_eq_induced_two`, and `section FinThreeWitnesses`.

## Formalization Notes

- In Appendix A (`main.tex:1540–1547`), the base-case facet-patch interval is written with strict
  lower bound $0 < P(h_1, h_2) < a$, which excludes boundary facets where $P(h_1, h_2) = 0$;
  `IsFacetPatch.two` uses $\{P \in \mathrm{RPF}(2) \mid P(h_1, h_2) < a\}$ (counterexample in
  `Papers/arxiv_2212_14555/Errata.lean`; see `README.md#formalization-notes`).
-/

@[expose] public section

namespace Papers.arxiv_2212_14555

open scoped ENNReal NNReal Topology BigOperators

/-! ### Coordinate Continuity and Determination of `RPF(2)` -/

section FinTwo

/-- The unique totally comparable relative probability function on `Fin 1`. -/
noncomputable def unitTotalRPF : TotalRPF 1 :=
  ⟨RelProbFun.unit (Fin 1), fun h₁ h₂ ↦ by
    rw [Subsingleton.elim h₁ h₂, RelProbFun.comparable_iff, RelProbFun.apply_self]
    exact WildcardMagnitude.one_ne_wildcard⟩

/-- `TotalRPF 1` is a subsingleton space. -/
instance instSubsingletonTotalRPFOne : Subsingleton (TotalRPF 1) :=
  ⟨fun P Q ↦ TotalRPF.ext fun h₁ h₂ ↦ by
    rw [Subsingleton.elim h₁ h₂, P.1.apply_self, Q.1.apply_self]⟩

/-- `TotalRPF 1` has a unique inhabitant `unitTotalRPF`. -/
noncomputable instance instUniqueTotalRPFOne : Unique (TotalRPF 1) where
  default := unitTotalRPF
  uniq P := Subsingleton.elim P unitTotalRPF

/-- Each Euclidean coordinate `P ↦ totalRPFToEuclidean K P ij` is continuous on `TotalRPF K`. -/
theorem continuous_totalRPFToEuclidean_apply (K : ℕ) (ij : Fin K × Fin K) :
    Continuous (fun P : TotalRPF K ↦ totalRPFToEuclidean K P ij) :=
  (continuous_apply ij).comp ((PiLp.homeomorph 2 (fun _ : Fin K × Fin K ↦ ℝ)).continuous.comp
    (continuous_totalRPFToEuclidean K))

/-- For each `(i, j)`, `P ↦ invOdds (P.1 i j).toENNReal` is continuous on `TotalRPF K`. -/
theorem continuous_invOdds_entry (K : ℕ) (i j : Fin K) :
    Continuous (fun P : TotalRPF K ↦ invOdds (P.1 i j).toENNReal) :=
  Topology.IsInducing.subtypeVal.continuous_iff.mpr (continuous_totalRPFToEuclidean_apply K (i, j))

/-- For each `(i, j)`, `P ↦ (P.1 i j).toENNReal` is continuous from `TotalRPF K` to `ℝ≥0∞`. -/
theorem continuous_entry_toENNReal (K : ℕ) (i j : Fin K) :
    Continuous (fun P : TotalRPF K ↦ (P.1 i j).toENNReal) := by
  have h : (fun P : TotalRPF K ↦ (P.1 i j).toENNReal) =
      odds ∘ (fun P : TotalRPF K ↦ invOdds (P.1 i j).toENNReal) :=
    funext fun _ ↦ (odds_invOdds _).symm
  exact h ▸ continuous_odds.comp (continuous_invOdds_entry K i j)

/-- A relative probability function on `Fin 2` is completely determined by its value at `(0, 1)`. -/
theorem rpfFinTwo_eq_of_apply_zero_one {P Q : RelProbFun (Fin 2)} (h : P 0 1 = Q 0 1) : P = Q := by
  ext i j; fin_cases i <;> fin_cases j
  · change P 0 0 = Q 0 0; rw [P.apply_self, Q.apply_self]
  · exact h
  · change P 1 0 = Q 1 0; rw [P.apply_inv 1 0, Q.apply_inv 1 0, h]
  · change P 1 1 = Q 1 1; rw [P.apply_self, Q.apply_self]

/-- Equivalence between `RelProbFun (Fin 2)` and `WildcardMagnitude` sending `P ↦ P 0 1`. -/
noncomputable def rpfFinTwoEquiv : RelProbFun (Fin 2) ≃ WildcardMagnitude where
  toFun P := P 0 1
  invFun q :=
    { toFun := fun i j ↦ if i = j then 1 else if i = 0 then q else q⁻¹
      id_axiom := fun h ↦ by simp
      inv_axiom := fun h₁ h₂ ↦ by fin_cases h₁ <;> fin_cases h₂ <;> simp
      comp_axiom := fun h₁ h₂ h₃ ↦ by
        fin_cases h₁ <;> fin_cases h₂ <;> fin_cases h₃ <;>
          simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, ↓reduceIte, zero_ne_one, one_ne_zero,
            one_mul, mul_one, WildcardMagnitude.matchedBy_refl, mul_comm q⁻¹ q] <;>
          exact WildcardMagnitude.one_matchedBy_mul_inv q }
  left_inv P := rpfFinTwo_eq_of_apply_zero_one (by simp)
  right_inv q := by simp

/-- Evaluating `rpfFinTwoEquiv` returns the `(0, 1)` entry. -/
@[simp] theorem rpfFinTwoEquiv_apply (P : RelProbFun (Fin 2)) : rpfFinTwoEquiv P = P 0 1 := rfl

/-- At `(0, 1)`, `rpfFinTwoEquiv.symm q` evaluates to `q`. -/
@[simp] theorem rpfFinTwoEquiv_symm_zero_one (q : WildcardMagnitude) :
    rpfFinTwoEquiv.symm q 0 1 = q := by simp [rpfFinTwoEquiv]

/-- At `(1, 0)`, `rpfFinTwoEquiv.symm q` evaluates to `q⁻¹`. -/
@[simp] theorem rpfFinTwoEquiv_symm_one_zero (q : WildcardMagnitude) :
    rpfFinTwoEquiv.symm q 1 0 = q⁻¹ := by simp [rpfFinTwoEquiv]

/-- Equivalence between `TotalRPF 2` and `ℝ≥0∞` sending `P ↦ (P.1 0 1).toENNReal`. -/
noncomputable def totalRPFFinTwoEquiv : TotalRPF 2 ≃ ℝ≥0∞ where
  toFun P := (P.1 0 1).toENNReal
  invFun x := ⟨rpfFinTwoEquiv.symm (.val x), fun h₁ h₂ ↦ by
    fin_cases h₁ <;> fin_cases h₂
    · exact (rpfFinTwoEquiv.symm (.val x)).comparable_self 0
    · change (rpfFinTwoEquiv.symm (.val x)).Comparable 0 1
      rw [RelProbFun.comparable_iff, rpfFinTwoEquiv_symm_zero_one]
      exact WildcardMagnitude.val_ne_wildcard x
    · change (rpfFinTwoEquiv.symm (.val x)).Comparable 1 0
      rw [RelProbFun.comparable_iff, rpfFinTwoEquiv_symm_one_zero, WildcardMagnitude.inv_val]
      exact WildcardMagnitude.val_ne_wildcard x⁻¹
    · exact (rpfFinTwoEquiv.symm (.val x)).comparable_self 1⟩
  left_inv P := Subtype.ext (rpfFinTwo_eq_of_apply_zero_one
    ((rpfFinTwoEquiv_symm_zero_one _).trans (P.val_toENNReal 0 1)))
  right_inv x := by
    change ((rpfFinTwoEquiv.symm (.val x)) 0 1).toENNReal = x
    rw [rpfFinTwoEquiv_symm_zero_one, WildcardMagnitude.toENNReal_val]

/-- Evaluating `totalRPFFinTwoEquiv` projects the `(0, 1)` entry to `ℝ≥0∞`. -/
@[simp] theorem totalRPFFinTwoEquiv_apply (P : TotalRPF 2) :
    totalRPFFinTwoEquiv P = (P.1 0 1).toENNReal := rfl

/-- At `(0, 1)`, `totalRPFFinTwoEquiv.symm x` evaluates to `.val x`. -/
@[simp] theorem totalRPFFinTwoEquiv_symm_zero_one (x : ℝ≥0∞) :
    (totalRPFFinTwoEquiv.symm x).1 0 1 = .val x := rpfFinTwoEquiv_symm_zero_one (.val x)

/-- At `(1, 0)`, `totalRPFFinTwoEquiv.symm x` evaluates to `.val x⁻¹`. -/
@[simp] theorem totalRPFFinTwoEquiv_symm_one_zero (x : ℝ≥0∞) :
    (totalRPFFinTwoEquiv.symm x).1 1 0 = .val x⁻¹ :=
  (rpfFinTwoEquiv_symm_one_zero (.val x)).trans (WildcardMagnitude.inv_val x)

/-- Homeomorphism between `TotalRPF 2` (with the Euclidean induced topology) and `ℝ≥0∞`. -/
noncomputable def totalRPFFinTwoHomeomorph : TotalRPF 2 ≃ₜ ℝ≥0∞ where
  toEquiv := totalRPFFinTwoEquiv
  continuous_toFun := continuous_entry_toENNReal 2 0 1
  continuous_invFun := by
    rw [(isInducing_totalRPFToEuclidean 2).continuous_iff,
      (PiLp.homeomorph 2 (fun _ : Fin 2 × Fin 2 ↦ ℝ)).isInducing.continuous_iff, continuous_pi_iff]
    rintro ⟨i, j⟩; fin_cases i <;> fin_cases j
    · refine (continuous_const (y := (1 / 2 : ℝ))).congr fun x ↦ ?_
      change (1 / 2 : ℝ) = totalRPFToEuclidean 2 (totalRPFFinTwoEquiv.symm x) (0, 0)
      rw [totalRPFToEuclidean_apply, TotalRPF.toENNReal_self, coe_invOdds_one]
    · refine (continuous_subtype_val.comp continuous_invOdds).congr fun x ↦ ?_
      change (invOdds x : ℝ) = totalRPFToEuclidean 2 (totalRPFFinTwoEquiv.symm x) (0, 1)
      rw [totalRPFToEuclidean_apply, totalRPFFinTwoEquiv_symm_zero_one,
        WildcardMagnitude.toENNReal_val]
    · refine ((continuous_const (y := (1 : ℝ))).sub
        (continuous_subtype_val.comp continuous_invOdds)).congr fun x ↦ ?_
      change 1 - (invOdds x : ℝ) = totalRPFToEuclidean 2 (totalRPFFinTwoEquiv.symm x) (1, 0)
      rw [totalRPFToEuclidean_swap, totalRPFToEuclidean_apply,
        totalRPFFinTwoEquiv_symm_zero_one, WildcardMagnitude.toENNReal_val]
    · refine (continuous_const (y := (1 / 2 : ℝ))).congr fun x ↦ ?_
      change (1 / 2 : ℝ) = totalRPFToEuclidean 2 (totalRPFFinTwoEquiv.symm x) (1, 1)
      rw [totalRPFToEuclidean_apply, TotalRPF.toENNReal_self, coe_invOdds_one]

/-- Evaluating `totalRPFFinTwoHomeomorph` agrees with `totalRPFFinTwoEquiv`. -/
@[simp] theorem totalRPFFinTwoHomeomorph_apply (P : TotalRPF 2) :
    totalRPFFinTwoHomeomorph P = (P.1 0 1).toENNReal := rfl

/-- Evaluating `totalRPFFinTwoHomeomorph.symm` agrees with `totalRPFFinTwoEquiv.symm`. -/
@[simp] theorem totalRPFFinTwoHomeomorph_symm_apply (x : ℝ≥0∞) :
    totalRPFFinTwoHomeomorph.symm x = totalRPFFinTwoEquiv.symm x := rfl

end FinTwo

/-! ### Component Extraction, Recomposition, and Continuity -/

section ExtractionAndComposition

/-- The `k`-th component event in `Fin K` induced by `e : (Σ k : Fin m, Fin (n k)) ≃ Fin K`. -/
def compFinset {m K : ℕ} {n : Fin m → ℕ} (e : (Σ k : Fin m, Fin (n k)) ≃ Fin K)
    (k : Fin m) : Finset (Fin K) := Finset.univ.image (fun i : Fin (n k) ↦ e ⟨k, i⟩)

/-- Unfolding formula for `compFinset`. -/
theorem compFinset_def {m K : ℕ} {n : Fin m → ℕ} (e : (Σ k : Fin m, Fin (n k)) ≃ Fin K)
    (k : Fin m) : compFinset e k = Finset.univ.image (fun i : Fin (n k) ↦ e ⟨k, i⟩) := rfl

/-- Membership in `compFinset e k` holds iff `h = e ⟨k, i⟩` for some `i : Fin (n k)`. -/
@[simp] theorem mem_compFinset {m K : ℕ} {n : Fin m → ℕ} (e : (Σ k : Fin m, Fin (n k)) ≃ Fin K)
    (k : Fin m) {h : Fin K} : h ∈ compFinset e k ↔ ∃ i : Fin (n k), e ⟨k, i⟩ = h := by
  simp [compFinset_def]

/-- When `1 ≤ n k`, the component event `compFinset e k` is nonempty. -/
theorem compFinset_nonempty {m K : ℕ} {n : Fin m → ℕ} (e : (Σ k : Fin m, Fin (n k)) ≃ Fin K)
    (hn : ∀ k, 1 ≤ n k) (k : Fin m) : (compFinset e k).Nonempty :=
  ⟨e ⟨k, ⟨0, hn k⟩⟩, (mem_compFinset e k).mpr ⟨⟨0, hn k⟩, rfl⟩⟩

/-- Summing a function over `compFinset e k` equals summing over `i : Fin (n k)`. -/
theorem sum_compFinset {m K : ℕ} {n : Fin m → ℕ} {M : Type*} [AddCommMonoid M]
    (e : (Σ k : Fin m, Fin (n k)) ≃ Fin K) (k : Fin m) (g : Fin K → M) :
    ∑ h ∈ compFinset e k, g h = ∑ i : Fin (n k), g (e ⟨k, i⟩) := by
  rw [compFinset_def, Finset.sum_image]
  exact fun _ _ _ _ heq ↦ eq_of_heq (Sigma.mk.inj (e.injective heq)).2

/-- Restriction of `P : TotalRPF K` to its `k`-th subcomponent `TotalRPF (n k)` along `e`. -/
def extractSub {m K : ℕ} {n : Fin m → ℕ} (e : (Σ k : Fin m, Fin (n k)) ≃ Fin K)
    (P : TotalRPF K) (k : Fin m) : TotalRPF (n k) :=
  ⟨{ toFun := fun i j ↦ P.1 (e ⟨k, i⟩) (e ⟨k, j⟩)
     id_axiom := fun i ↦ P.1.id_axiom (e ⟨k, i⟩)
     inv_axiom := fun i j ↦ P.1.inv_axiom (e ⟨k, i⟩) (e ⟨k, j⟩)
     comp_axiom := fun i j l ↦ P.1.comp_axiom (e ⟨k, i⟩) (e ⟨k, j⟩) (e ⟨k, l⟩) },
   fun i j ↦ P.2 (e ⟨k, i⟩) (e ⟨k, j⟩)⟩

/-- Entrywise evaluation of `extractSub e P k`. -/
@[simp] theorem extractSub_apply {m K : ℕ} {n : Fin m → ℕ} (e : (Σ k : Fin m, Fin (n k)) ≃ Fin K)
    (P : TotalRPF K) (k : Fin m) (i j : Fin (n k)) :
    (extractSub e P k).1 i j = P.1 (e ⟨k, i⟩) (e ⟨k, j⟩) := rfl

/-- Extracting the `k`-th subcomponent is continuous on `TotalRPF K`. -/
theorem continuous_extractSub {m K : ℕ} {n : Fin m → ℕ} (e : (Σ k : Fin m, Fin (n k)) ≃ Fin K)
    (k : Fin m) : Continuous (fun P : TotalRPF K ↦ extractSub e P k) := by
  rw [(isInducing_totalRPFToEuclidean (n k)).continuous_iff,
    (PiLp.homeomorph 2 (fun _ : Fin (n k) × Fin (n k) ↦ ℝ)).isInducing.continuous_iff,
    continuous_pi_iff]
  exact fun ⟨i, j⟩ ↦ continuous_totalRPFToEuclidean_apply K (e ⟨k, i⟩, e ⟨k, j⟩)

/-- At the internal anchor of `A ∪ B`, `eventRatio A B` agrees with `eventRPF`. -/
theorem eventRatio_internalAnchor_eq_eventRPF {K : ℕ} (P : TotalRPF K)
    {A B : Finset (Fin K)} (hAB : (A ∪ B).Nonempty) :
    P.1.eventRatio A B (P.1.internalAnchor P.2 hAB) = P.1.eventRPF P.2 A B := by
  set r := P.1.internalAnchor P.2 hAB
  have hA_lt : ∑ h ∈ A, P.1 h r < ⊤ := (WildcardMagnitude.finset_sum_lt_top_iff A _).mpr
    fun h hh ↦ P.1.internalAnchor_lt_top P.2 hAB (Finset.mem_union_left B hh)
  have hB_lt : ∑ h ∈ B, P.1 h r < ⊤ := (WildcardMagnitude.finset_sum_lt_top_iff B _).mpr
    fun h hh ↦ P.1.internalAnchor_lt_top P.2 hAB (Finset.mem_union_right A hh)
  have hpos : 0 < ∑ h ∈ A, P.1 h r ∨ 0 < ∑ h ∈ B, P.1 h r := by
    have h1 : (0 : WildcardMagnitude) < P.1 r r := by
      rw [P.1.apply_self, ← WildcardMagnitude.val_one, WildcardMagnitude.zero_lt_val]
      exact zero_lt_one
    rcases Finset.mem_union.mp (P.1.internalAnchor_mem P.2 hAB) with hrA | hrB
    · exact Or.inl ((WildcardMagnitude.finset_sum_pos_iff A _).mpr
        ⟨fun h _ ↦ P.ne_wildcard h r, r, hrA, h1⟩)
    · exact Or.inr ((WildcardMagnitude.finset_sum_pos_iff B _).mpr
        ⟨fun h _ ↦ P.ne_wildcard h r, r, hrB, h1⟩)
  have hne_wild : P.1.eventRatio A B r ≠ .wildcard := by
    rw [RelProbFun.eventRatio_def]; intro hw
    rcases (WildcardMagnitude.div_eq_wildcard_iff _ _).mp hw with h1 | h2 | ⟨h0A, h0B⟩ | ⟨htA, _⟩
    · exact WildcardMagnitude.ne_wildcard_of_lt_top hA_lt h1
    · exact WildcardMagnitude.ne_wildcard_of_lt_top hB_lt h2
    · exact hpos.elim (fun hp ↦ hp.ne' h0A) (fun hp ↦ hp.ne' h0B)
    · exact hA_lt.ne htA
  exact (P.1.eventRPF_eq_eventRatio_of_ne_wildcard P.2 hne_wild).symm

/-- Extraction of the top-level RPF `TotalRPF m` comparing component events of `P : TotalRPF K`. -/
noncomputable def extractTop {m K : ℕ} {n : Fin m → ℕ} (e : (Σ k : Fin m, Fin (n k)) ≃ Fin K)
    (hn : ∀ k, 1 ≤ n k) (P : TotalRPF K) : TotalRPF m :=
  let hU : ∀ k₁ k₂ : Fin m, (compFinset e k₁ ∪ compFinset e k₂).Nonempty := fun k₁ k₂ ↦
    (compFinset_nonempty e hn k₁).mono (Finset.subset_union_left (s₂ := compFinset e k₂))
  ⟨{ toFun := fun k₁ k₂ ↦
       P.1.eventRatio (compFinset e k₁) (compFinset e k₂) (P.1.internalAnchor P.2 (hU k₁ k₂))
     id_axiom := fun k ↦
       (eventRatio_internalAnchor_eq_eventRPF P (hU k k)).trans ((P.1.eventRPF P.2).id_axiom _)
     inv_axiom := fun k₁ k₂ ↦ by
       rw [eventRatio_internalAnchor_eq_eventRPF P (hU k₁ k₂),
         eventRatio_internalAnchor_eq_eventRPF P (hU k₂ k₁)]
       exact (P.1.eventRPF P.2).inv_axiom _ _
     comp_axiom := fun k₁ k₂ k₃ ↦ by
       rw [eventRatio_internalAnchor_eq_eventRPF P (hU k₁ k₃),
         eventRatio_internalAnchor_eq_eventRPF P (hU k₁ k₂),
         eventRatio_internalAnchor_eq_eventRPF P (hU k₂ k₃)]
       exact (P.1.eventRPF P.2).comp_axiom _ _ _ },
   fun k₁ k₂ ↦ by
     change P.1.eventRatio (compFinset e k₁) (compFinset e k₂)
       (P.1.internalAnchor P.2 (hU k₁ k₂)) ≠ .wildcard
     rw [eventRatio_internalAnchor_eq_eventRPF P (hU k₁ k₂)]
     exact P.1.eventRPF_ne_wildcard P.2 _ _⟩

/-- Evaluating `extractTop e hn P` yields `P.1.eventRPF P.2` on the component events. -/
@[simp] theorem extractTop_apply {m K : ℕ} {n : Fin m → ℕ} (e : (Σ k : Fin m, Fin (n k)) ≃ Fin K)
    (hn : ∀ k, 1 ≤ n k) (P : TotalRPF K) (k₁ k₂ : Fin m) :
    (extractTop e hn P).1 k₁ k₂ = P.1.eventRPF P.2 (compFinset e k₁) (compFinset e k₂) :=
  eventRatio_internalAnchor_eq_eventRPF P
    ((compFinset_nonempty e hn k₁).mono (Finset.subset_union_left (s₂ := compFinset e k₂)))

private theorem toReal_eq_div_sub_invOdds {x : ℝ≥0∞} (hx : x ≠ ⊤) :
    x.toReal = (invOdds x : ℝ) / (1 - (invOdds x : ℝ)) := by
  rw [coe_invOdds_of_ne_top hx]
  have h1 : x.toReal + 1 ≠ 0 := by positivity
  have h2 : 1 - x.toReal / (x.toReal + 1) = 1 / (x.toReal + 1) := by field_simp; ring
  rw [h2]; field_simp

private theorem invOdds_val_ofReal_div {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : 1 ≤ a + b) :
    (invOdds (WildcardMagnitude.val (ENNReal.ofReal a) /
      WildcardMagnitude.val (ENNReal.ofReal b)).toENNReal : ℝ) = a / (a + b) ∧
    WildcardMagnitude.val (ENNReal.ofReal a) /
      WildcardMagnitude.val (ENNReal.ofReal b) ≠ .wildcard := by
  rcases eq_or_lt_of_le hb with rfl | hb_pos
  · have ha_pos : 0 < a := by linarith
    have hdiv : WildcardMagnitude.val (ENNReal.ofReal a) /
        WildcardMagnitude.val (ENNReal.ofReal 0) = ⊤ := by
      rw [ENNReal.ofReal_zero, WildcardMagnitude.div_eq_mul_inv, WildcardMagnitude.val_zero,
        WildcardMagnitude.inv_zero, ← WildcardMagnitude.val_top,
        WildcardMagnitude.val_mul_val_of_ne_zero (ENNReal.ofReal_pos.mpr ha_pos).ne'
          ENNReal.top_ne_zero,
        ENNReal.mul_top (ENNReal.ofReal_pos.mpr ha_pos).ne', WildcardMagnitude.val_top]
    rw [hdiv, WildcardMagnitude.toENNReal_top, invOdds_top, Set.Icc.coe_one, add_zero,
      div_self ha_pos.ne']
    exact ⟨rfl, WildcardMagnitude.top_ne_wildcard⟩
  · have hdiv : WildcardMagnitude.val (ENNReal.ofReal a) /
        WildcardMagnitude.val (ENNReal.ofReal b) =
        .val (ENNReal.ofReal a / ENNReal.ofReal b) := by
      rw [WildcardMagnitude.div_eq_mul_inv, WildcardMagnitude.inv_val,
        WildcardMagnitude.val_mul_val_of_ne (by
          rintro (⟨_, h⟩ | ⟨h, _⟩)
          · exact (ENNReal.ofReal_pos.mpr hb_pos).ne' (ENNReal.inv_eq_top.mp h)
          · exact ENNReal.ofReal_ne_top h), div_eq_mul_inv]
    rw [hdiv, WildcardMagnitude.toENNReal_val, ← ENNReal.ofReal_div_of_pos hb_pos,
      coe_invOdds_of_ne_top ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal (div_nonneg ha hb_pos.le)]
    refine ⟨?_, WildcardMagnitude.val_ne_wildcard _⟩
    have hb_ne : b ≠ 0 := hb_pos.ne'
    have hab_ne : a + b ≠ 0 := by linarith
    have hden_ne : a / b + 1 ≠ 0 := by positivity
    field_simp

/-- For any two finite events `A, B` whose union is nonempty, the inverse-odds coordinate of
`P.1.eventRPF P.2 A B` is continuous on `TotalRPF K`. -/
theorem continuous_invOdds_eventRPF {K : ℕ} {A B : Finset (Fin K)} (hAB : (A ∪ B).Nonempty) :
    Continuous (fun P : TotalRPF K ↦ (invOdds (P.1.eventRPF P.2 A B).toENNReal : ℝ)) := by
  rw [continuous_iff_continuousAt]; intro P₀
  set r : Fin K := P₀.1.internalAnchor P₀.2 hAB
  have hr_mem : r ∈ A ∪ B := P₀.1.internalAnchor_mem P₀.2 hAB
  let W : Set (TotalRPF K) := {P : TotalRPF K | ∀ h ∈ A ∪ B, (P.1 h r).toENNReal < ⊤}
  have hW_open : IsOpen W := by
    have hW_eq : W = ⋂ h ∈ (A ∪ B : Finset (Fin K)),
        (fun P : TotalRPF K ↦ (P.1 h r).toENNReal) ⁻¹' Set.Iio ⊤ := by ext P; simp [W]
    exact hW_eq ▸ isOpen_biInter_finset fun h _ ↦
      isOpen_Iio.preimage (continuous_entry_toENNReal K h r)
  have hP₀_W : P₀ ∈ W := fun h hh ↦ by
    have hlt := P₀.1.internalAnchor_lt_top P₀.2 hAB hh
    rwa [← P₀.val_toENNReal h r, WildcardMagnitude.val_lt_top] at hlt
  let g : Fin K → TotalRPF K → ℝ := fun h P ↦
    totalRPFToEuclidean K P (h, r) / (1 - totalRPFToEuclidean K P (h, r))
  have hg_cont : ∀ h ∈ A ∪ B, ContinuousAt (g h) P₀ := fun h hh ↦ by
    have hlt_real : totalRPFToEuclidean K P₀ (h, r) < 1 := invOdds_lt_one_iff.mpr (hP₀_W h hh)
    exact (continuous_totalRPFToEuclidean_apply K (h, r)).continuousAt.div
      (continuousAt_const.sub (continuous_totalRPFToEuclidean_apply K (h, r)).continuousAt)
      (by linarith)
  let N : TotalRPF K → ℝ := fun P ↦ ∑ h ∈ A, g h P
  let D : TotalRPF K → ℝ := fun P ↦ ∑ h ∈ B, g h P
  have hsum_cont : ∀ S : Finset (Fin K), S ⊆ A ∪ B →
      ContinuousAt (fun P ↦ ∑ h ∈ S, g h P) P₀ := fun S hS ↦ by
    classical
    induction S using Finset.induction_on with
    | empty =>
      have hemp : (fun P : TotalRPF K ↦ ∑ h ∈ (∅ : Finset (Fin K)), g h P) = fun _ ↦ 0 := by
        ext P; simp
      exact hemp ▸ continuousAt_const
    | insert a s ha ih =>
      have hins : (fun P : TotalRPF K ↦ ∑ h ∈ insert a s, g h P) =
          fun P ↦ g a P + ∑ h ∈ s, g h P := funext fun _ ↦ Finset.sum_insert ha
      exact hins ▸ (hg_cont a (hS (Finset.mem_insert_self a s))).add
        (ih (Set.Subset.trans (Finset.subset_insert a s) hS))
  have hN_cont : ContinuousAt N P₀ := hsum_cont A Finset.subset_union_left
  have hD_cont : ContinuousAt D P₀ := hsum_cont B Finset.subset_union_right
  have hg_eq : ∀ P ∈ W, ∀ h ∈ A ∪ B, g h P = ((P.1 h r).toENNReal).toReal := fun P hP h hh ↦
    (toReal_eq_div_sub_invOdds (hP h hh).ne).symm
  have hsum_val : ∀ (P : TotalRPF K), P ∈ W → ∀ (S : Finset (Fin K)), S ⊆ A ∪ B →
      0 ≤ ∑ h ∈ S, g h P ∧
      ∑ h ∈ S, P.1 h r = .val (ENNReal.ofReal (∑ h ∈ S, g h P)) := fun P hP S hS ↦ by
    have hnn : ∀ h ∈ S, 0 ≤ g h P := fun h hh ↦ by
      rw [hg_eq P hP h (hS hh)]; exact ENNReal.toReal_nonneg
    refine ⟨Finset.sum_nonneg hnn, ?_⟩
    have hterm : ∀ h ∈ S, P.1 h r = ((ENNReal.ofReal (g h P) : ℝ≥0∞) : WildcardMagnitude) :=
      fun h hh ↦ by
        rw [hg_eq P hP h (hS hh), ENNReal.ofReal_toReal (hP h (hS hh)).ne,
          WildcardMagnitude.coe_eq_val, P.val_toENNReal h r]
    rw [Finset.sum_congr rfl hterm, WildcardMagnitude.finset_sum_val,
      WildcardMagnitude.coe_eq_val, ← ENNReal.ofReal_sum_of_nonneg hnn]
  have hND_one : ∀ P ∈ W, 1 ≤ N P + D P := fun P hP ↦ by
    have hN0 := (hsum_val P hP A Finset.subset_union_left).1
    have hD0 := (hsum_val P hP B Finset.subset_union_right).1
    have hr_val : g r P = 1 := by
      rw [hg_eq P hP r hr_mem, P.toENNReal_self r, ENNReal.toReal_one]
    rcases Finset.mem_union.mp hr_mem with hrA | hrB
    · have h1 : 1 ≤ N P := hr_val ▸ Finset.single_le_sum (f := fun h ↦ g h P) (fun h hh ↦ by
        rw [hg_eq P hP h (Finset.mem_union_left B hh)]; exact ENNReal.toReal_nonneg) hrA
      linarith
    · have h1 : 1 ≤ D P := hr_val ▸ Finset.single_le_sum (f := fun h ↦ g h P) (fun h hh ↦ by
        rw [hg_eq P hP h (Finset.mem_union_right A hh)]; exact ENNReal.toReal_nonneg) hrB
      linarith
  have hfrac_cont : ContinuousAt (fun P : TotalRPF K ↦ N P / (N P + D P)) P₀ :=
    hN_cont.div (hN_cont.add hD_cont) (by have := hND_one P₀ hP₀_W; linarith)
  refine hfrac_cont.congr (Filter.mem_of_superset (hW_open.mem_nhds hP₀_W) fun P hP ↦ ?_)
  change N P / (N P + D P) = (invOdds (P.1.eventRPF P.2 A B).toENNReal : ℝ)
  obtain ⟨hN0, hsumA⟩ := hsum_val P hP A Finset.subset_union_left
  obtain ⟨hD0, hsumB⟩ := hsum_val P hP B Finset.subset_union_right
  obtain ⟨hinv_eq, hne_wild⟩ := invOdds_val_ofReal_div hN0 hD0 (hND_one P hP)
  have hrat_eq : P.1.eventRatio A B r = WildcardMagnitude.val (ENNReal.ofReal (N P)) /
      WildcardMagnitude.val (ENNReal.ofReal (D P)) := by
    rw [RelProbFun.eventRatio_def, hsumA, hsumB]
  rw [P.1.eventRPF_eq_eventRatio_of_ne_wildcard P.2 (hrat_eq ▸ hne_wild), hrat_eq]
  exact hinv_eq.symm

/-- Extracting the top-level component RPF `extractTop e hn` is continuous on `TotalRPF K`. -/
theorem continuous_extractTop {m K : ℕ} {n : Fin m → ℕ} (e : (Σ k : Fin m, Fin (n k)) ≃ Fin K)
    (hn : ∀ k, 1 ≤ n k) : Continuous (extractTop e hn) := by
  rw [(isInducing_totalRPFToEuclidean m).continuous_iff,
    (PiLp.homeomorph 2 (fun _ : Fin m × Fin m ↦ ℝ)).isInducing.continuous_iff, continuous_pi_iff]
  rintro ⟨k₁, k₂⟩
  have hAB : (compFinset e k₁ ∪ compFinset e k₂).Nonempty :=
    (compFinset_nonempty e hn k₁).mono (Finset.subset_union_left (s₂ := compFinset e k₂))
  refine (continuous_invOdds_eventRPF hAB).congr fun P ↦ ?_
  change (invOdds (P.1.eventRPF P.2 (compFinset e k₁) (compFinset e k₂)).toENNReal : ℝ) =
    totalRPFToEuclidean m (extractTop e hn P) (k₁, k₂)
  rw [totalRPFToEuclidean_apply, extractTop_apply]

/-- Compatibility of `P_top` and `P_sub` ensures `composeRPF` is comparable everywhere. -/
theorem composeRPF_comparable_of_compat {m : ℕ} {n : Fin m → ℕ}
    (P_top : TotalRPF m) (P_sub : ∀ k, TotalRPF (n k))
    (hcompat : Set.Subsingleton {k : Fin m | ¬ (P_sub k).1.TotallyMutuallyPossible} ∧
      ∀ k, ¬ (P_sub k).1.TotallyMutuallyPossible → ∀ j : Fin m, P_top.1.Possible j k)
    (x y : Σ k : Fin m, Fin (n k)) :
    (composeRPF P_top.1 (fun k ↦ (P_sub k).1) (fun k ↦ (P_sub k).2)).Comparable x y := by
  rcases x with ⟨k₁, i₁⟩; rcases y with ⟨k₂, i₂⟩
  change composeFun P_top.1 (fun k ↦ (P_sub k).1) ⟨k₁, i₁⟩ ⟨k₂, i₂⟩ ≠ .wildcard
  by_cases hk : k₁ = k₂
  · subst hk; rw [composeFun_mk_same]; exact (P_sub k₁).ne_wildcard i₁ i₂
  · rw [composeFun_mk_of_ne _ _ hk]
    set a := outcomeToSpace (P_sub k₁).1 i₁
    set b := P_top.1 k₁ k₂
    set c := branchMass (P_sub k₂).1 i₂
    have ha_lt : a < ⊤ := outcomeToSpace_lt_top (P_sub k₁).1 (P_sub k₁).2 i₁
    have hc_pos : 0 < c := branchMass_pos (P_sub k₂).1 (P_sub k₂).2 i₂
    have hab_nw : a * b ≠ .wildcard := fun hw ↦ by
      rcases (WildcardMagnitude.mul_eq_wildcard_iff a b).mp hw with
        h1 | h2 | ⟨ha0, hbt⟩ | ⟨hat, _⟩
      · exact WildcardMagnitude.ne_wildcard_of_lt_top ha_lt h1
      · exact P_top.ne_wildcard k₁ k₂ h2
      · have hntmp1 : ¬ (P_sub k₁).1.TotallyMutuallyPossible := fun htmp ↦
          ((forall_outcomeToSpace_pos_iff_totallyMutuallyPossible (P_sub k₁).1).mpr htmp i₁).ne'
            ha0
        exact ((P_top.1.possible_iff_inv_lt_top k₂ k₁).mp (hcompat.2 k₁ hntmp1 k₂)).ne hbt
      · exact ha_lt.ne hat
    intro hw
    rcases (WildcardMagnitude.mul_eq_wildcard_iff (a * b) c).mp hw with
      h1 | h2 | ⟨hab0, hct⟩ | ⟨_, hc0⟩
    · exact hab_nw h1
    · exact WildcardMagnitude.ne_wildcard_of_pos hc_pos h2
    · have hntmp2 : ¬ (P_sub k₂).1.TotallyMutuallyPossible := fun htmp ↦
        ((forall_branchMass_lt_top_iff_totallyMutuallyPossible (P_sub k₂).1).mpr htmp i₂).ne hct
      have htmp1 : (P_sub k₁).1.TotallyMutuallyPossible := by
        by_contra hntmp1; exact hk (hcompat.1 hntmp1 hntmp2)
      have ha_pos : 0 < a :=
        (forall_outcomeToSpace_pos_iff_totallyMutuallyPossible (P_sub k₁).1).mpr htmp1 i₁
      exact (WildcardMagnitude.mul_pos_of_pos ha_pos (hcompat.2 k₂ hntmp2 k₁)).ne' hab0
    · exact hc_pos.ne' hc0

/-- Hierarchical composition on `TotalRPF K` along `e : (Σ k : Fin m, Fin (n k)) ≃ Fin K`. -/
noncomputable def composeTotalRPF {m K : ℕ} {n : Fin m → ℕ} (e : (Σ k : Fin m, Fin (n k)) ≃ Fin K)
    (P_top : TotalRPF m) (P_sub : ∀ k, TotalRPF (n k))
    (hcompat : Set.Subsingleton {k : Fin m | ¬ (P_sub k).1.TotallyMutuallyPossible} ∧
      ∀ k, ¬ (P_sub k).1.TotallyMutuallyPossible → ∀ j : Fin m, P_top.1.Possible j k) :
    TotalRPF K :=
  let C := composeRPF P_top.1 (fun k ↦ (P_sub k).1) (fun k ↦ (P_sub k).2)
  ⟨{ toFun := fun h₁ h₂ ↦ C (e.symm h₁) (e.symm h₂)
     id_axiom := fun h ↦ C.id_axiom (e.symm h)
     inv_axiom := fun h₁ h₂ ↦ C.inv_axiom (e.symm h₁) (e.symm h₂)
     comp_axiom := fun h₁ h₂ h₃ ↦ C.comp_axiom (e.symm h₁) (e.symm h₂) (e.symm h₃) },
   fun h₁ h₂ ↦ composeRPF_comparable_of_compat P_top P_sub hcompat (e.symm h₁) (e.symm h₂)⟩

/-- Evaluating `composeTotalRPF` reduces to `composeRPF` along `e.symm`. -/
@[simp] theorem composeTotalRPF_apply {m K : ℕ} {n : Fin m → ℕ}
    (e : (Σ k : Fin m, Fin (n k)) ≃ Fin K) (P_top : TotalRPF m) (P_sub : ∀ k, TotalRPF (n k))
    (hcompat : Set.Subsingleton {k : Fin m | ¬ (P_sub k).1.TotallyMutuallyPossible} ∧
      ∀ k, ¬ (P_sub k).1.TotallyMutuallyPossible → ∀ j : Fin m, P_top.1.Possible j k)
    (h₁ h₂ : Fin K) : (composeTotalRPF e P_top P_sub hcompat).1 h₁ h₂ =
      composeRPF P_top.1 (fun k ↦ (P_sub k).1) (fun k ↦ (P_sub k).2) (e.symm h₁) (e.symm h₂) :=
  rfl

/-- Within component `k`, `composeTotalRPF` agrees with `(P_sub k).1`. -/
theorem composeTotalRPF_same {m K : ℕ} {n : Fin m → ℕ}
    (e : (Σ k : Fin m, Fin (n k)) ≃ Fin K) (P_top : TotalRPF m) (P_sub : ∀ k, TotalRPF (n k))
    (hcompat : Set.Subsingleton {k : Fin m | ¬ (P_sub k).1.TotallyMutuallyPossible} ∧
      ∀ k, ¬ (P_sub k).1.TotallyMutuallyPossible → ∀ j : Fin m, P_top.1.Possible j k)
    (k : Fin m) (i j : Fin (n k)) :
    (composeTotalRPF e P_top P_sub hcompat).1 (e ⟨k, i⟩) (e ⟨k, j⟩) = (P_sub k).1 i j :=
  (congrArg₂ (composeRPF P_top.1 (fun k' ↦ (P_sub k').1) (fun k' ↦ (P_sub k').2))
    (e.symm_apply_apply ⟨k, i⟩) (e.symm_apply_apply ⟨k, j⟩)).trans
    (composeRPF_same P_top.1 (fun k' ↦ (P_sub k').1) (fun k' ↦ (P_sub k').2) k i j)

/-- Across `k₁ ≠ k₂`, `composeTotalRPF` factors via `outcomeToSpace`, `P_top`, and `branchMass`. -/
theorem composeTotalRPF_of_ne {m K : ℕ} {n : Fin m → ℕ}
    (e : (Σ k : Fin m, Fin (n k)) ≃ Fin K) (P_top : TotalRPF m) (P_sub : ∀ k, TotalRPF (n k))
    (hcompat : Set.Subsingleton {k : Fin m | ¬ (P_sub k).1.TotallyMutuallyPossible} ∧
      ∀ k, ¬ (P_sub k).1.TotallyMutuallyPossible → ∀ j : Fin m, P_top.1.Possible j k)
    {k₁ k₂ : Fin m} (hk : k₁ ≠ k₂) (i : Fin (n k₁)) (j : Fin (n k₂)) :
    (composeTotalRPF e P_top P_sub hcompat).1 (e ⟨k₁, i⟩) (e ⟨k₂, j⟩) =
      outcomeToSpace (P_sub k₁).1 i * P_top.1 k₁ k₂ * branchMass (P_sub k₂).1 j :=
  (congrArg₂ (composeRPF P_top.1 (fun k' ↦ (P_sub k').1) (fun k' ↦ (P_sub k').2))
    (e.symm_apply_apply ⟨k₁, i⟩) (e.symm_apply_apply ⟨k₂, j⟩)).trans
    (composeRPF_of_ne P_top.1 (fun k' ↦ (P_sub k').1) (fun k' ↦ (P_sub k').2) hk i j)

/-- Extracting the `k`-th subcomponent from `composeTotalRPF` recovers `P_sub k`. -/
@[simp] theorem extractSub_composeTotalRPF {m K : ℕ} {n : Fin m → ℕ}
    (e : (Σ k : Fin m, Fin (n k)) ≃ Fin K) (P_top : TotalRPF m) (P_sub : ∀ k, TotalRPF (n k))
    (hcompat : Set.Subsingleton {k : Fin m | ¬ (P_sub k).1.TotallyMutuallyPossible} ∧
      ∀ k, ¬ (P_sub k).1.TotallyMutuallyPossible → ∀ j : Fin m, P_top.1.Possible j k)
    (k : Fin m) : extractSub e (composeTotalRPF e P_top P_sub hcompat) k = P_sub k := by
  ext i j; exact composeTotalRPF_same e P_top P_sub hcompat k i j

/-- On any nonempty `TotalRPF N`, the sum of outcome-to-space ratios equals `1`. -/
theorem sum_outcomeToSpace_eq_one {N : ℕ} (hN : 1 ≤ N) (R : TotalRPF N) :
    ∑ i : Fin N, outcomeToSpace R.1 i = 1 := by
  have h := @RelProbFun.eventRPF_univ_eq_sum_inv_sum (Fin N) inferInstance ⟨⟨0, hN⟩⟩ R.1 R.2
    Finset.univ
  rw [(R.1.eventRPF R.2).apply_self Finset.univ] at h; exact h.symm

private theorem extractTop_composeTotalRPF_of_lt_top {m K : ℕ} {n : Fin m → ℕ}
    (e : (Σ k : Fin m, Fin (n k)) ≃ Fin K) (hn : ∀ k, 1 ≤ n k)
    (P_top : TotalRPF m) (P_sub : ∀ k, TotalRPF (n k))
    (hcompat : Set.Subsingleton {k : Fin m | ¬ (P_sub k).1.TotallyMutuallyPossible} ∧
      ∀ k, ¬ (P_sub k).1.TotallyMutuallyPossible → ∀ j : Fin m, P_top.1.Possible j k)
    {k₁ k₂ : Fin m} (hk : k₁ ≠ k₂) (hlt : P_top.1 k₁ k₂ < ⊤) :
    (extractTop e hn (composeTotalRPF e P_top P_sub hcompat)).1 k₁ k₂ = P_top.1 k₁ k₂ := by
  let Q := composeTotalRPF e P_top P_sub hcompat
  obtain ⟨j₀, hj₀⟩ := @RelProbFun.totallyComparable_anchored (Fin (n k₂)) inferInstance
    ⟨⟨0, hn k₂⟩⟩ (P_sub k₂).1 (P_sub k₂).2
  set r : Fin K := e ⟨k₂, j₀⟩
  set M : WildcardMagnitude := branchMass (P_sub k₂).1 j₀
  have hM_pos : 0 < M := branchMass_pos (P_sub k₂).1 (P_sub k₂).2 j₀
  have hM_lt : M < ⊤ := (branchMass_lt_top_iff_isAnchor (P_sub k₂).1 j₀).mpr hj₀
  have hden : ∑ h₂ ∈ compFinset e k₂, Q.1 h₂ r = M :=
    (sum_compFinset e k₂ _).trans
      (Finset.sum_congr rfl fun j _ ↦ composeTotalRPF_same e P_top P_sub hcompat k₂ j j₀)
  have hinner : ∑ i : Fin (n k₁), outcomeToSpace (P_sub k₁).1 i * P_top.1 k₁ k₂ =
      P_top.1 k₁ k₂ := by
    obtain ⟨t, ht_eq, _⟩ := (WildcardMagnitude.lt_top_iff_exists_val _).mp hlt
    rcases eq_or_ne t 0 with rfl | ht0
    · rw [ht_eq, WildcardMagnitude.val_zero]
      refine (WildcardMagnitude.finset_sum_eq_zero_iff _ _).mpr fun i _ ↦ ?_
      obtain ⟨s, hs_eq, hs_lt⟩ := (WildcardMagnitude.lt_top_iff_exists_val _).mp
        (outcomeToSpace_lt_top (P_sub k₁).1 (P_sub k₁).2 i)
      rw [hs_eq, ← WildcardMagnitude.val_zero,
        WildcardMagnitude.val_mul_val_of_ne_top hs_lt.ne ENNReal.zero_ne_top, mul_zero,
        WildcardMagnitude.val_zero]
    · have hb_pos : 0 < P_top.1 k₁ k₂ := ht_eq ▸ WildcardMagnitude.zero_lt_val.mpr ht0.bot_lt
      rw [← WildcardMagnitude.finset_sum_mul_of_pos_of_lt_top _ _ hb_pos hlt,
        sum_outcomeToSpace_eq_one (hn k₁) (P_sub k₁), one_mul]
  have hnum : ∑ h₁ ∈ compFinset e k₁, Q.1 h₁ r = P_top.1 k₁ k₂ * M := by
    rw [sum_compFinset, Finset.sum_congr rfl fun i _ ↦
        composeTotalRPF_of_ne e P_top P_sub hcompat hk i j₀,
      ← WildcardMagnitude.finset_sum_mul_of_pos_of_lt_top _ _ hM_pos hM_lt, hinner]
  have hrat : Q.1.eventRatio (compFinset e k₁) (compFinset e k₂) r = P_top.1 k₁ k₂ := by
    rw [RelProbFun.eventRatio_def, hnum, hden]; nth_rw 2 [← one_mul M]
    rw [WildcardMagnitude.mul_div_mul_cancel_of_pos_of_lt_top (P_top.1 k₁ k₂) 1 hM_pos hM_lt,
      div_one]
  rw [extractTop_apply, Q.1.eventRPF_eq_eventRatio_of_ne_wildcard Q.2
    (hrat ▸ P_top.ne_wildcard k₁ k₂), hrat]

/-- Extracting the top-level component RPF from `composeTotalRPF` recovers `P_top`. -/
@[simp] theorem extractTop_composeTotalRPF {m K : ℕ} {n : Fin m → ℕ}
    (e : (Σ k : Fin m, Fin (n k)) ≃ Fin K) (hn : ∀ k, 1 ≤ n k)
    (P_top : TotalRPF m) (P_sub : ∀ k, TotalRPF (n k))
    (hcompat : Set.Subsingleton {k : Fin m | ¬ (P_sub k).1.TotallyMutuallyPossible} ∧
      ∀ k, ¬ (P_sub k).1.TotallyMutuallyPossible → ∀ j : Fin m, P_top.1.Possible j k) :
    extractTop e hn (composeTotalRPF e P_top P_sub hcompat) = P_top := by
  ext k₁ k₂; by_cases hk : k₁ = k₂
  · subst hk; rw [RelProbFun.apply_self, RelProbFun.apply_self]
  · obtain ⟨t, ht⟩ := (WildcardMagnitude.ne_wildcard_iff_exists_val _).mp (P_top.ne_wildcard k₁ k₂)
    rcases eq_or_ne t ⊤ with rfl | htt
    · have hzero : P_top.1 k₂ k₁ = 0 :=
        (P_top.1.eq_top_iff_symm_eq_zero k₁ k₂).mp (ht.trans WildcardMagnitude.val_top)
      have hlt21 : P_top.1 k₂ k₁ < ⊤ := by
        rw [hzero, ← WildcardMagnitude.val_zero, WildcardMagnitude.val_lt_top]
        exact ENNReal.zero_lt_top
      rw [((extractTop e hn (composeTotalRPF e P_top P_sub hcompat)).1).apply_inv k₁ k₂,
        extractTop_composeTotalRPF_of_lt_top e hn P_top P_sub hcompat (Ne.symm hk) hlt21,
        P_top.1.inv_apply]
    · exact extractTop_composeTotalRPF_of_lt_top e hn P_top P_sub hcompat hk
        (ht ▸ WildcardMagnitude.val_lt_top.mpr htt.lt_top)

/-- Recomposing the extracted top-level and subcomponent RPFs of `P : TotalRPF K` recovers `P`
whenever the extracted components satisfy the total-comparability compatibility conditions. -/
theorem composeTotalRPF_extract {m K : ℕ} {n : Fin m → ℕ} (e : (Σ k : Fin m, Fin (n k)) ≃ Fin K)
    (hn : ∀ k, 1 ≤ n k) (P : TotalRPF K)
    (hcompat : Set.Subsingleton {k : Fin m | ¬ (extractSub e P k).1.TotallyMutuallyPossible} ∧
      ∀ k, ¬ (extractSub e P k).1.TotallyMutuallyPossible →
        ∀ j : Fin m, (extractTop e hn P).1.Possible j k) :
    composeTotalRPF e (extractTop e hn P) (extractSub e P) hcompat = P := by
  let Q := composeTotalRPF e (extractTop e hn P) (extractSub e P) hcompat
  ext x y; rw [← e.apply_symm_apply x, ← e.apply_symm_apply y]
  rcases e.symm x with ⟨k₁, i₁⟩; rcases e.symm y with ⟨k₂, i₂⟩
  by_cases hk : k₁ = k₂
  · subst hk
    exact (composeTotalRPF_same e _ _ hcompat k₁ i₁ i₂).trans (extractSub_apply e P k₁ i₁ i₂)
  · have hQ_ne : Q.1 (e ⟨k₁, i₁⟩) (e ⟨k₂, i₂⟩) ≠ .wildcard := Q.ne_wildcard _ _
    have hbm : ∀ (k : Fin m) (i : Fin (n k)), branchMass (extractSub e P k).1 i =
        P.1.eventRPF P.2 (compFinset e k) {e ⟨k, i⟩} := fun k i ↦ by
      rw [branchMass_def, P.1.eventRPF_singleton_right P.2, sum_compFinset]; rfl
    have hQ_eq : Q.1 (e ⟨k₁, i₁⟩) (e ⟨k₂, i₂⟩) =
        P.1.eventRPF P.2 {e ⟨k₁, i₁⟩} (compFinset e k₁) *
          P.1.eventRPF P.2 (compFinset e k₁) (compFinset e k₂) *
          P.1.eventRPF P.2 (compFinset e k₂) {e ⟨k₂, i₂⟩} := by
      refine (composeTotalRPF_of_ne e (extractTop e hn P) (extractSub e P) hcompat hk i₁ i₂).trans
        ?_
      rw [extractTop_apply, outcomeToSpace_def, hbm k₁ i₁, (P.1.eventRPF P.2).inv_apply,
        hbm k₂ i₂]
    let E := P.1.eventRPF P.2
    have hm : E {e ⟨k₁, i₁⟩} {e ⟨k₂, i₂⟩} :≅
        (E {e ⟨k₁, i₁⟩} (compFinset e k₁) * E (compFinset e k₁) (compFinset e k₂)) *
          E (compFinset e k₂) {e ⟨k₂, i₂⟩} :=
      WildcardMagnitude.matchedBy_trans (E.comp_axiom _ (compFinset e k₂) _)
        ((E.comp_axiom _ (compFinset e k₁) _).mul (WildcardMagnitude.matchedBy_refl _))
    have heq := WildcardMagnitude.eq_of_matchedBy_of_ne_wildcard hm (hQ_eq ▸ hQ_ne)
    rw [P.1.eventRPF_singleton P.2] at heq; exact hQ_eq.trans heq.symm

/-- Composite patch subset of `TotalRPF K` constraining `extractTop` and each `extractSub`. -/
def patchCompSet {m K : ℕ} {n : Fin m → ℕ} (e : (Σ k : Fin m, Fin (n k)) ≃ Fin K)
    (hn : ∀ k, 1 ≤ n k) (U_top : Set (TotalRPF m)) (U_sub : ∀ k, Set (TotalRPF (n k))) :
    Set (TotalRPF K) :=
  {P : TotalRPF K | extractTop e hn P ∈ U_top ∧ ∀ k, extractSub e P k ∈ U_sub k}

/-- Unfolding formula for `patchCompSet`. -/
theorem patchCompSet_def {m K : ℕ} {n : Fin m → ℕ} (e : (Σ k : Fin m, Fin (n k)) ≃ Fin K)
    (hn : ∀ k, 1 ≤ n k) (U_top : Set (TotalRPF m)) (U_sub : ∀ k, Set (TotalRPF (n k))) :
    patchCompSet e hn U_top U_sub =
      {P : TotalRPF K | extractTop e hn P ∈ U_top ∧ ∀ k, extractSub e P k ∈ U_sub k} := rfl

/-- Membership characterization for `patchCompSet`. -/
@[simp] theorem mem_patchCompSet {m K : ℕ} {n : Fin m → ℕ} (e : (Σ k : Fin m, Fin (n k)) ≃ Fin K)
    (hn : ∀ k, 1 ≤ n k) {U_top : Set (TotalRPF m)} {U_sub : ∀ k, Set (TotalRPF (n k))}
    {P : TotalRPF K} : P ∈ patchCompSet e hn U_top U_sub ↔
      extractTop e hn P ∈ U_top ∧ ∀ k, extractSub e P k ∈ U_sub k := Iff.rfl

/-- Whenever `(U_top, U_sub)` satisfy total-comparability compatibility, `patchCompSet` equals the
composition image under `composeTotalRPF e`. -/
theorem patchCompSet_eq_image {m K : ℕ} {n : Fin m → ℕ} (e : (Σ k : Fin m, Fin (n k)) ≃ Fin K)
    (hn : ∀ k, 1 ≤ n k) {U_top : Set (TotalRPF m)} {U_sub : ∀ k, Set (TotalRPF (n k))}
    (hcompat : ∀ P_top ∈ U_top, ∀ (P_sub : ∀ k, TotalRPF (n k)), (∀ k, P_sub k ∈ U_sub k) →
      Set.Subsingleton {k : Fin m | ¬ (P_sub k).1.TotallyMutuallyPossible} ∧
      ∀ k, ¬ (P_sub k).1.TotallyMutuallyPossible → ∀ j : Fin m, P_top.1.Possible j k) :
    patchCompSet e hn U_top U_sub =
      {P : TotalRPF K | ∃ P_top ∈ U_top, ∃ P_sub : ∀ k, TotalRPF (n k),
        (∀ k, P_sub k ∈ U_sub k) ∧ ∃ hc, P = composeTotalRPF e P_top P_sub hc} := by
  ext P; constructor
  · exact fun ⟨htop, hsub⟩ ↦ ⟨extractTop e hn P, htop, extractSub e P, hsub,
      hcompat (extractTop e hn P) htop (extractSub e P) hsub,
      (composeTotalRPF_extract e hn P _).symm⟩
  · rintro ⟨P_top, htop, P_sub, hsub, hc, rfl⟩
    exact ⟨(extractTop_composeTotalRPF e hn P_top P_sub hc).symm ▸ htop,
      fun k ↦ (extractSub_composeTotalRPF e P_top P_sub hc k).symm ▸ hsub k⟩

/-- `patchCompSet e hn U_top U_sub` is open whenever `U_top` and every `U_sub k` are open. -/
theorem isOpen_patchCompSet {m K : ℕ} {n : Fin m → ℕ} (e : (Σ k : Fin m, Fin (n k)) ≃ Fin K)
    (hn : ∀ k, 1 ≤ n k) {U_top : Set (TotalRPF m)} {U_sub : ∀ k, Set (TotalRPF (n k))}
    (hU_top : IsOpen U_top) (hU_sub : ∀ k, IsOpen (U_sub k)) :
    IsOpen (patchCompSet e hn U_top U_sub) := by
  have heq : patchCompSet e hn U_top U_sub =
      (extractTop e hn) ⁻¹' U_top ∩ ⋂ k : Fin m, (fun P ↦ extractSub e P k) ⁻¹' (U_sub k) := by
    ext P; simp [patchCompSet_def]
  exact heq ▸ IsOpen.inter (hU_top.preimage (continuous_extractTop e hn))
    (isOpen_iInter_of_finite fun k ↦ (hU_sub k).preimage (continuous_extractSub e k))

end ExtractionAndComposition

/-! ### Recursive Definitions of Interior, Facet, and Exterior Open Patches -/

section PatchDefinitions

/-- Recursive predicate characterizing interior open patches on `TotalRPF K`. -/
inductive IsInteriorOpenPatch : ∀ {K : ℕ}, Set (TotalRPF K) → Prop
  /-- The full singleton space `TotalRPF 1` is the trivial leaf interior patch. -/
  | one : IsInteriorOpenPatch (Set.univ : Set (TotalRPF 1))
  /-- On `TotalRPF 2`, `{P | .val a < P.1 h₁ h₂ ∧ P.1 h₁ h₂ < .val b}` (`h₁ ≠ h₂`) is interior. -/
  | two {h₁ h₂ : Fin 2} (hne : h₁ ≠ h₂) (a b : ℝ≥0∞) :
      IsInteriorOpenPatch
        {P : TotalRPF 2 | WildcardMagnitude.val a < P.1 h₁ h₂ ∧ P.1 h₁ h₂ < WildcardMagnitude.val b}
  /-- Composition of interior open patches along `e` with `2 ≤ m` and `1 ≤ n k`. -/
  | comp {m K : ℕ} {n : Fin m → ℕ} (hm : 2 ≤ m) (hn : ∀ k, 1 ≤ n k) (e : (Σ k, Fin (n k)) ≃ Fin K)
      {U_top : Set (TotalRPF m)} {U_sub : ∀ k, Set (TotalRPF (n k))} :
      IsInteriorOpenPatch U_top → (∀ k, IsInteriorOpenPatch (U_sub k)) →
      IsInteriorOpenPatch (patchCompSet e hn U_top U_sub)

/-- Recursive predicate characterizing facet patches on `TotalRPF K` at facet outcome `i₀`. -/
inductive IsFacetPatch : ∀ {K : ℕ}, Fin K → Set (TotalRPF K) → Prop
  /-- On `TotalRPF 2`, `{P | P.1 h₁ h₂ < .val a}` (`h₁ ≠ h₂`) is a facet patch at `h₁`. -/
  | two {h₁ h₂ : Fin 2} (hne : h₁ ≠ h₂) (a : ℝ≥0∞) :
      IsFacetPatch h₁ {P : TotalRPF 2 | P.1 h₁ h₂ < WildcardMagnitude.val a}
  /-- Composition where `U_top` is interior, `U_sub k₀` is a facet patch at `i₀`, and `k ≠ k₀`
  are interior open patches. -/
  | comp {m K : ℕ} {n : Fin m → ℕ} (hm : 2 ≤ m) (hn : ∀ k, 1 ≤ n k) (e : (Σ k, Fin (n k)) ≃ Fin K)
      (k₀ : Fin m) (i₀ : Fin (n k₀)) {U_top : Set (TotalRPF m)}
      {U_sub : ∀ k, Set (TotalRPF (n k))} :
      IsInteriorOpenPatch U_top → IsFacetPatch i₀ (U_sub k₀) →
      (∀ k, k ≠ k₀ → IsInteriorOpenPatch (U_sub k)) →
      IsFacetPatch (e ⟨k₀, i₀⟩) (patchCompSet e hn U_top U_sub)

/-- Recursive predicate characterizing exterior open patches on `TotalRPF K`. -/
inductive IsExteriorOpenPatch : ∀ {K : ℕ}, Set (TotalRPF K) → Prop
  /-- Every facet patch is an exterior open patch. -/
  | of_facet {K : ℕ} {i₀ : Fin K} {U : Set (TotalRPF K)} :
      IsFacetPatch i₀ U → IsExteriorOpenPatch U
  /-- Composition with facet `U_top` at `k₀`, interior `U_sub k₀`, and interior `U_sub k`
  (`k ≠ k₀`). -/
  | comp_interior {m K : ℕ} {n : Fin m → ℕ} (hm : 2 ≤ m) (hn : ∀ k, 1 ≤ n k)
      (e : (Σ k, Fin (n k)) ≃ Fin K) (k₀ : Fin m)
      {U_top : Set (TotalRPF m)} {U_sub : ∀ k, Set (TotalRPF (n k))} :
      IsFacetPatch k₀ U_top → IsInteriorOpenPatch (U_sub k₀) →
      (∀ k, k ≠ k₀ → IsInteriorOpenPatch (U_sub k)) →
      IsExteriorOpenPatch (patchCompSet e hn U_top U_sub)
  /-- Composition with facet `U_top` at `k₀`, exterior `U_sub k₀`, and interior `U_sub k`
  (`k ≠ k₀`). -/
  | comp_exterior {m K : ℕ} {n : Fin m → ℕ} (hm : 2 ≤ m) (hn : ∀ k, 1 ≤ n k)
      (e : (Σ k, Fin (n k)) ≃ Fin K) (k₀ : Fin m)
      {U_top : Set (TotalRPF m)} {U_sub : ∀ k, Set (TotalRPF (n k))} :
      IsFacetPatch k₀ U_top → IsExteriorOpenPatch (U_sub k₀) →
      (∀ k, k ≠ k₀ → IsInteriorOpenPatch (U_sub k)) →
      IsExteriorOpenPatch (patchCompSet e hn U_top U_sub)

/-- Unified composition rule for `IsExteriorOpenPatch` accepting any open patch on `U_sub k₀`. -/
theorem IsExteriorOpenPatch.comp {m K : ℕ} {n : Fin m → ℕ}
    (hm : 2 ≤ m) (hn : ∀ k, 1 ≤ n k) (e : (Σ k, Fin (n k)) ≃ Fin K) (k₀ : Fin m)
    {U_top : Set (TotalRPF m)} {U_sub : ∀ k, Set (TotalRPF (n k))} (htop : IsFacetPatch k₀ U_top)
    (hk₀ : IsInteriorOpenPatch (U_sub k₀) ∨ IsExteriorOpenPatch (U_sub k₀))
    (hother : ∀ k, k ≠ k₀ → IsInteriorOpenPatch (U_sub k)) :
    IsExteriorOpenPatch (patchCompSet e hn U_top U_sub) :=
  hk₀.elim (fun h ↦ .comp_interior hm hn e k₀ htop h hother)
    (fun h ↦ .comp_exterior hm hn e k₀ htop h hother)

/-- An open patch of `TotalRPF K` is either an interior open patch or an exterior open patch. -/
def IsOpenPatch {K : ℕ} (U : Set (TotalRPF K)) : Prop :=
  IsInteriorOpenPatch U ∨ IsExteriorOpenPatch U

/-- Unfolding formula for `IsOpenPatch`. -/
theorem isOpenPatch_def {K : ℕ} (U : Set (TotalRPF K)) :
    IsOpenPatch U = (IsInteriorOpenPatch U ∨ IsExteriorOpenPatch U) := rfl

/-- Equivalence characterization for `IsOpenPatch`. -/
@[simp] theorem isOpenPatch_iff {K : ℕ} (U : Set (TotalRPF K)) :
    IsOpenPatch U ↔ IsInteriorOpenPatch U ∨ IsExteriorOpenPatch U := Iff.rfl

/-- Topology on `TotalRPF K` generated by the collection of all open patches. -/
@[instance_reducible]
def openPatchTopology (K : ℕ) : TopologicalSpace (TotalRPF K) :=
  TopologicalSpace.generateFrom {U : Set (TotalRPF K) | IsOpenPatch U}

/-- Unfolding formula for `openPatchTopology`. -/
theorem openPatchTopology_def (K : ℕ) :
    openPatchTopology K = TopologicalSpace.generateFrom {U : Set (TotalRPF K) | IsOpenPatch U} :=
  rfl

end PatchDefinitions

/-! ### Structural Possibility Invariants and Topological Comparison -/

section PatchProperties

private theorem totallyMutuallyPossible_composeTotalRPF {m K : ℕ} {n : Fin m → ℕ}
    (e : (Σ k : Fin m, Fin (n k)) ≃ Fin K) (P_top : TotalRPF m) (P_sub : ∀ k, TotalRPF (n k))
    (htop : P_top.1.TotallyMutuallyPossible) (hsub : ∀ k, (P_sub k).1.TotallyMutuallyPossible)
    (hcompat : Set.Subsingleton {k : Fin m | ¬ (P_sub k).1.TotallyMutuallyPossible} ∧
      ∀ k, ¬ (P_sub k).1.TotallyMutuallyPossible → ∀ j : Fin m, P_top.1.Possible j k) :
    (composeTotalRPF e P_top P_sub hcompat).1.TotallyMutuallyPossible := by
  intro x y; rw [← e.apply_symm_apply x, ← e.apply_symm_apply y]
  rcases e.symm x with ⟨k₁, i₁⟩; rcases e.symm y with ⟨k₂, i₂⟩
  by_cases hk : k₁ = k₂
  · subst hk; rw [RelProbFun.mutuallyPossible_iff, composeTotalRPF_same e P_top P_sub hcompat]
    exact (RelProbFun.mutuallyPossible_iff _ _ _).mp (hsub k₁ i₁ i₂)
  · rw [RelProbFun.mutuallyPossible_iff, composeTotalRPF_of_ne e P_top P_sub hcompat hk]
    have ha0 : 0 < outcomeToSpace (P_sub k₁).1 i₁ :=
      (forall_outcomeToSpace_pos_iff_totallyMutuallyPossible _).mpr (hsub k₁) i₁
    have hat : outcomeToSpace (P_sub k₁).1 i₁ < ⊤ :=
      outcomeToSpace_lt_top (P_sub k₁).1 (P_sub k₁).2 i₁
    have hb := (P_top.1.mutuallyPossible_iff k₁ k₂).mp (htop k₁ k₂)
    have hc0 : 0 < branchMass (P_sub k₂).1 i₂ := branchMass_pos (P_sub k₂).1 (P_sub k₂).2 i₂
    have hct : branchMass (P_sub k₂).1 i₂ < ⊤ :=
      (forall_branchMass_lt_top_iff_totallyMutuallyPossible _).mpr (hsub k₂) i₂
    exact ⟨WildcardMagnitude.mul_pos_of_pos (WildcardMagnitude.mul_pos_of_pos ha0 hb.1) hc0,
      WildcardMagnitude.mul_lt_top_of_lt_top (WildcardMagnitude.mul_lt_top_of_lt_top hat hb.2)
        hct⟩

/-- Every element of an interior open patch is totally mutually possible. -/
theorem totallyMutuallyPossible_of_mem_isInteriorOpenPatch {K : ℕ} {U : Set (TotalRPF K)}
    (hU : IsInteriorOpenPatch U) {P : TotalRPF K} (hP : P ∈ U) :
    P.1.TotallyMutuallyPossible := by
  induction hU with
  | one => intro i j; rw [Subsingleton.elim i j]; exact P.1.mutuallyPossible_self j
  | @two h₁ h₂ hne a b =>
    have hmp : P.1.MutuallyPossible h₁ h₂ := (P.1.mutuallyPossible_iff h₁ h₂).mpr
      ⟨lt_of_le_of_lt (WildcardMagnitude.zero_le_val a) hP.1,
       lt_of_lt_of_le hP.2 (WildcardMagnitude.val_le_top b)⟩
    intro i j; by_cases hij : i = j
    · exact hij ▸ P.1.mutuallyPossible_self i
    · have hcases : (i = h₁ ∧ j = h₂) ∨ (i = h₂ ∧ j = h₁) := by
        fin_cases h₁ <;> fin_cases h₂ <;> fin_cases i <;> fin_cases j <;> simp_all
      exact hcases.elim (fun ⟨hi, hj⟩ ↦ hi ▸ hj ▸ hmp)
        (fun ⟨hi, hj⟩ ↦ hi ▸ hj ▸ P.1.mutuallyPossible_symm hmp)
  | @comp m' K' n' hm hn e U_top U_sub _ _ ih_top ih_sub =>
    have htop_tmp : (extractTop e hn P).1.TotallyMutuallyPossible := ih_top hP.1
    have hsub_tmp : ∀ k, (extractSub e P k).1.TotallyMutuallyPossible := fun k ↦ ih_sub k (hP.2 k)
    have hcompat : Set.Subsingleton {k | ¬ (extractSub e P k).1.TotallyMutuallyPossible} ∧
        ∀ k, ¬ (extractSub e P k).1.TotallyMutuallyPossible →
          ∀ j, (extractTop e hn P).1.Possible j k :=
      ⟨fun k hk ↦ False.elim (hk (hsub_tmp k)), fun k hk ↦ False.elim (hk (hsub_tmp k))⟩
    rw [← composeTotalRPF_extract e hn P hcompat]
    exact totallyMutuallyPossible_composeTotalRPF e _ _ htop_tmp hsub_tmp hcompat

/-- Every element `P` of a facet patch at `i₀` satisfies `P.1.Possible j i₀` for all `j`. -/
theorem possible_of_mem_isFacetPatch {K : ℕ} {i₀ : Fin K} {U : Set (TotalRPF K)}
    (hU : IsFacetPatch i₀ U) {P : TotalRPF K} (hP : P ∈ U) (j : Fin K) :
    P.1.Possible j i₀ := by
  induction hU with
  | @two h₁ h₂ hne a =>
    by_cases hj : j = h₁
    · exact hj ▸ P.1.possible_self j
    · have hj₂ : j = h₂ := by fin_cases h₁ <;> fin_cases h₂ <;> fin_cases j <;> simp_all
      exact hj₂ ▸ (P.1.possible_iff_inv_lt_top h₂ h₁).mpr
        (lt_of_lt_of_le hP (WildcardMagnitude.val_le_top a))
  | @comp m' K' n' hm hn e k₀ i₀ U_top U_sub htop hk₀ hother ih =>
    have htop_tmp : (extractTop e hn P).1.TotallyMutuallyPossible :=
      totallyMutuallyPossible_of_mem_isInteriorOpenPatch htop hP.1
    have hother_tmp : ∀ k, k ≠ k₀ → (extractSub e P k).1.TotallyMutuallyPossible :=
      fun k hk ↦ totallyMutuallyPossible_of_mem_isInteriorOpenPatch (hother k hk) (hP.2 k)
    have hcompat : Set.Subsingleton {k | ¬ (extractSub e P k).1.TotallyMutuallyPossible} ∧
        ∀ k, ¬ (extractSub e P k).1.TotallyMutuallyPossible →
          ∀ j', (extractTop e hn P).1.Possible j' k := by
      refine ⟨fun k₁ hk₁ k₂ hk₂ ↦ ?_, fun k _ j' ↦ (RelProbFun.possible_iff _ _ _).mpr
        ((RelProbFun.mutuallyPossible_iff _ _ _).mp (htop_tmp j' k)).1⟩
      have h1 : k₁ = k₀ := by by_contra hne1; exact hk₁ (hother_tmp k₁ hne1)
      have h2 : k₂ = k₀ := by by_contra hne2; exact hk₂ (hother_tmp k₂ hne2)
      exact h1.trans h2.symm
    have hP_eq : P = composeTotalRPF e (extractTop e hn P) (extractSub e P) hcompat :=
      (composeTotalRPF_extract e hn P hcompat).symm
    rw [← e.apply_symm_apply j]; rcases e.symm j with ⟨k₁, i₁⟩
    have h1 : P.1 (e ⟨k₁, i₁⟩) (e ⟨k₀, i₀⟩) =
        (composeTotalRPF e (extractTop e hn P) (extractSub e P) hcompat).1
          (e ⟨k₁, i₁⟩) (e ⟨k₀, i₀⟩) := congrArg (fun R : TotalRPF K' ↦ R.1 _ _) hP_eq
    by_cases hk : k₁ = k₀
    · subst hk; rw [RelProbFun.possible_iff, h1.trans (composeTotalRPF_same e _ _ hcompat k₁ i₁ i₀)]
      exact (RelProbFun.possible_iff _ _ _).mp (ih (hP.2 k₁) i₁)
    · rw [RelProbFun.possible_iff, h1.trans (composeTotalRPF_of_ne e _ _ hcompat hk i₁ i₀)]
      have ha_pos : 0 < outcomeToSpace (extractSub e P k₁).1 i₁ :=
        (forall_outcomeToSpace_pos_iff_totallyMutuallyPossible _).mpr (hother_tmp k₁ hk) i₁
      have hb_pos : 0 < (extractTop e hn P).1 k₁ k₀ :=
        ((RelProbFun.mutuallyPossible_iff _ _ _).mp (htop_tmp k₁ k₀)).1
      have hc_pos : 0 < branchMass (extractSub e P k₀).1 i₀ :=
        branchMass_pos (extractSub e P k₀).1 (extractSub e P k₀).2 i₀
      exact WildcardMagnitude.mul_pos_of_pos (WildcardMagnitude.mul_pos_of_pos ha_pos hb_pos) hc_pos

/-- For any exterior-patch composition step (`IsFacetPatch k₀ U_top` and interior patches for
`k ≠ k₀`), `patchCompSet` coincides with the composition image under `composeTotalRPF e`. -/
theorem patchCompSet_eq_image_of_isFacetPatch_top {m K : ℕ} {n : Fin m → ℕ}
    (e : (Σ k : Fin m, Fin (n k)) ≃ Fin K) (hn : ∀ k, 1 ≤ n k) (k₀ : Fin m)
    {U_top : Set (TotalRPF m)} {U_sub : ∀ k, Set (TotalRPF (n k))}
    (htop : IsFacetPatch k₀ U_top) (hother : ∀ k, k ≠ k₀ → IsInteriorOpenPatch (U_sub k)) :
    patchCompSet e hn U_top U_sub =
      {P : TotalRPF K | ∃ P_top ∈ U_top, ∃ P_sub : ∀ k, TotalRPF (n k),
        (∀ k, P_sub k ∈ U_sub k) ∧ ∃ hc, P = composeTotalRPF e P_top P_sub hc} := by
  refine patchCompSet_eq_image e hn fun P_top hP_top P_sub hP_sub ↦ ?_
  have hother_tmp : ∀ k, k ≠ k₀ → (P_sub k).1.TotallyMutuallyPossible :=
    fun k hk ↦ totallyMutuallyPossible_of_mem_isInteriorOpenPatch (hother k hk) (hP_sub k)
  refine ⟨fun k₁ hk₁ k₂ hk₂ ↦ ?_, fun k hk j ↦ ?_⟩
  · have h1 : k₁ = k₀ := by by_contra hne1; exact hk₁ (hother_tmp k₁ hne1)
    have h2 : k₂ = k₀ := by by_contra hne2; exact hk₂ (hother_tmp k₂ hne2)
    exact h1.trans h2.symm
  · have hk_eq : k = k₀ := by by_contra hne; exact hk (hother_tmp k hne)
    exact hk_eq ▸ possible_of_mem_isFacetPatch htop hP_top j

/-- Every interior open patch is open in the Euclidean induced topology on `TotalRPF K`. -/
theorem isOpen_of_isInteriorOpenPatch {K : ℕ} {U : Set (TotalRPF K)}
    (hU : IsInteriorOpenPatch U) : IsOpen U := by
  induction hU with
  | one => exact isOpen_univ
  | @two h₁ h₂ _ a b =>
    have heq : {P : TotalRPF 2 | WildcardMagnitude.val a < P.1 h₁ h₂ ∧
        P.1 h₁ h₂ < WildcardMagnitude.val b} =
        (fun P : TotalRPF 2 ↦ (P.1 h₁ h₂).toENNReal) ⁻¹' Set.Ioo a b := by
      ext P; change (WildcardMagnitude.val a < P.1 h₁ h₂ ∧ P.1 h₁ h₂ < WildcardMagnitude.val b) ↔
        (a < (P.1 h₁ h₂).toENNReal ∧ (P.1 h₁ h₂).toENNReal < b)
      conv_lhs => rw [← P.val_toENNReal h₁ h₂]
      simp only [WildcardMagnitude.val_lt_val]
    exact heq ▸ isOpen_Ioo.preimage (continuous_entry_toENNReal 2 h₁ h₂)
  | comp _ hn e _ _ ih_top ih_sub => exact isOpen_patchCompSet e hn ih_top ih_sub

/-- Every facet patch is open in the Euclidean induced topology on `TotalRPF K`. -/
theorem isOpen_of_isFacetPatch {K : ℕ} {i₀ : Fin K} {U : Set (TotalRPF K)}
    (hU : IsFacetPatch i₀ U) : IsOpen U := by
  induction hU with
  | @two h₁ h₂ _ a =>
    have heq : {P : TotalRPF 2 | P.1 h₁ h₂ < WildcardMagnitude.val a} =
        (fun P : TotalRPF 2 ↦ (P.1 h₁ h₂).toENNReal) ⁻¹' Set.Iio a := by
      ext P; change P.1 h₁ h₂ < WildcardMagnitude.val a ↔ (P.1 h₁ h₂).toENNReal < a
      conv_lhs => rw [← P.val_toENNReal h₁ h₂]
      simp only [WildcardMagnitude.val_lt_val]
    exact heq ▸ isOpen_Iio.preimage (continuous_entry_toENNReal 2 h₁ h₂)
  | comp _ hn e k₀ _ htop _ hother ih =>
    refine isOpen_patchCompSet e hn (isOpen_of_isInteriorOpenPatch htop) fun k ↦ ?_
    by_cases hk : k = k₀
    · exact hk ▸ ih
    · exact isOpen_of_isInteriorOpenPatch (hother k hk)

/-- Every exterior open patch is open in the Euclidean induced topology on `TotalRPF K`. -/
theorem isOpen_of_isExteriorOpenPatch {K : ℕ} {U : Set (TotalRPF K)}
    (hU : IsExteriorOpenPatch U) : IsOpen U := by
  induction hU with
  | of_facet hf => exact isOpen_of_isFacetPatch hf
  | comp_interior _ hn e k₀ htop hk₀ hother =>
    refine isOpen_patchCompSet e hn (isOpen_of_isFacetPatch htop) fun k ↦ ?_
    by_cases hk : k = k₀
    · exact hk ▸ isOpen_of_isInteriorOpenPatch hk₀
    · exact isOpen_of_isInteriorOpenPatch (hother k hk)
  | comp_exterior _ hn e k₀ htop _ hother ih =>
    refine isOpen_patchCompSet e hn (isOpen_of_isFacetPatch htop) fun k ↦ ?_
    by_cases hk : k = k₀
    · exact hk ▸ ih
    · exact isOpen_of_isInteriorOpenPatch (hother k hk)

/-- Every open patch is open in the Euclidean induced topology on `TotalRPF K`. -/
theorem isOpen_of_isOpenPatch {K : ℕ} {U : Set (TotalRPF K)} (hU : IsOpenPatch U) : IsOpen U :=
  hU.elim isOpen_of_isInteriorOpenPatch isOpen_of_isExteriorOpenPatch

/-- Every set open in `openPatchTopology K` is open in `instTopologicalSpaceTotalRPF K`. -/
theorem isOpen_of_isOpen_openPatchTopology {K : ℕ} {U : Set (TotalRPF K)}
    (hU : @IsOpen (TotalRPF K) (openPatchTopology K) U) : IsOpen U := by
  induction hU with
  | basic s hs => exact isOpen_of_isOpenPatch hs
  | univ => exact isOpen_univ
  | inter s t _ _ ihs iht => exact ihs.inter iht
  | sUnion S _ ih => exact isOpen_sUnion ih

/-- On every `TotalRPF K`, `instTopologicalSpaceTotalRPF K` refines `openPatchTopology K`. -/
theorem openPatchTopology_le_induced (K : ℕ) :
    instTopologicalSpaceTotalRPF K ≤ openPatchTopology K :=
  TopologicalSpace.le_def.mpr fun _ hU ↦ isOpen_of_isOpen_openPatchTopology hU

/-- On `TotalRPF 2`, `openPatchTopology 2` equals `instTopologicalSpaceTotalRPF 2`. -/
theorem openPatchTopology_eq_induced_two :
    openPatchTopology 2 = instTopologicalSpaceTotalRPF 2 := by
  refine le_antisymm ?_ (openPatchTopology_le_induced 2)
  have hcont : @Continuous (TotalRPF 2) ℝ≥0∞ (openPatchTopology 2) inferInstance
      totalRPFFinTwoEquiv := by
    rw [OrderTopology.topology_eq_generate_intervals (α := ℝ≥0∞), continuous_generateFrom_iff]
    rintro s ⟨a, rfl | rfl⟩
    · have hgt : (totalRPFFinTwoEquiv ⁻¹' Set.Ioi a) =
          {P : TotalRPF 2 | P.1 1 0 < WildcardMagnitude.val a⁻¹} := by
        ext P; change a < (P.1 0 1).toENNReal ↔ P.1 1 0 < WildcardMagnitude.val a⁻¹
        conv_rhs => rw [← P.val_toENNReal 1 0]
        rw [WildcardMagnitude.val_lt_val, P.toENNReal_inv 1 0, ENNReal.inv_lt_inv]
      exact hgt ▸ TopologicalSpace.isOpen_generateFrom_of_mem
        (Or.inr (.of_facet (IsFacetPatch.two (by decide : (1 : Fin 2) ≠ 0) a⁻¹)))
    · have hlt : (totalRPFFinTwoEquiv ⁻¹' Set.Iio a) =
          {P : TotalRPF 2 | P.1 0 1 < WildcardMagnitude.val a} := by
        ext P; change (P.1 0 1).toENNReal < a ↔ P.1 0 1 < WildcardMagnitude.val a
        conv_rhs => rw [← P.val_toENNReal 0 1]
        rw [WildcardMagnitude.val_lt_val]
      exact hlt ▸ TopologicalSpace.isOpen_generateFrom_of_mem
        (Or.inr (.of_facet (IsFacetPatch.two (by decide : (0 : Fin 2) ≠ 1) a)))
  refine TopologicalSpace.le_def.mpr fun U hU ↦ ?_
  have himg_open : IsOpen (totalRPFFinTwoHomeomorph.symm ⁻¹' U) :=
    hU.preimage totalRPFFinTwoHomeomorph.continuous_symm
  have hpre : totalRPFFinTwoEquiv ⁻¹' (totalRPFFinTwoHomeomorph.symm ⁻¹' U) = U := by
    ext P; change totalRPFFinTwoHomeomorph.symm (totalRPFFinTwoHomeomorph P) ∈ U ↔ P ∈ U
    rw [totalRPFFinTwoHomeomorph.symm_apply_apply]
  exact hpre ▸ @IsOpen.preimage _ _ (openPatchTopology 2) _ _ hcont _ himg_open

end PatchProperties

/-! ### Concrete `Fin 3` Open Patch Witnesses (Figures 10 and 11) -/

section FinThreeWitnesses

/-- Component sizes `(2, 1)` for the binary partition `{1, 2} ⊔ {0}` of `Fin 3`. -/
abbrev finThreeCompSize (k : Fin 2) : ℕ := if k.1 = 0 then 2 else 1

/-- Each component of `finThreeCompSize` has size at least `1`. -/
theorem finThreeCompSize_pos (k : Fin 2) : 1 ≤ finThreeCompSize k := by fin_cases k <;> decide

/-- Equivalence `(Σ k : Fin 2, Fin (finThreeCompSize k)) ≃ Fin 3` grouping `{1, 2}` and `{0}`. -/
abbrev finThreeSplitEquiv : (Σ k : Fin 2, Fin (finThreeCompSize k)) ≃ Fin 3 where
  toFun x := match x.1.1, x.2.1 with
    | 0, 0 => 1
    | 0, _ => 2
    | _, _ => 0
  invFun y := if y = 0 then ⟨1, 0⟩ else if y = 1 then ⟨0, 0⟩ else ⟨0, 1⟩
  left_inv x := by rcases x with ⟨k, i⟩; fin_cases k <;> fin_cases i <;> rfl
  right_inv y := by fin_cases y <;> rfl

/-- Component `0` under `finThreeSplitEquiv` is `{1, 2}`. -/
theorem compFinset_finThreeSplitEquiv_zero :
    compFinset finThreeSplitEquiv 0 = ({1, 2} : Finset (Fin 3)) := by decide

/-- Component `1` under `finThreeSplitEquiv` is `{0}`. -/
theorem compFinset_finThreeSplitEquiv_one :
    compFinset finThreeSplitEquiv 1 = ({0} : Finset (Fin 3)) := by decide

/-- Subcomponent patch family pairing `S₀` on component `0` with `Set.univ` on `{0}`. -/
abbrev finThreeSubSet (S₀ : Set (TotalRPF 2)) : ∀ k : Fin 2, Set (TotalRPF (finThreeCompSize k))
  | ⟨0, _⟩ => S₀ | ⟨1, _⟩ => Set.univ

/-- Subcomponent RPF family pairing `P₀` on component `0` with `unitTotalRPF` on `{0}`. -/
noncomputable abbrev finThreeSubRPF (P₀ : TotalRPF 2) : ∀ k : Fin 2, TotalRPF (finThreeCompSize k)
  | ⟨0, _⟩ => P₀ | ⟨1, _⟩ => unitTotalRPF

/-- Concrete interior open patch on `TotalRPF 3` composing `(1/2, 4)` with `(1/2, 4)` and `univ`. -/
def fig10InteriorPatch : Set (TotalRPF 3) :=
  patchCompSet finThreeSplitEquiv finThreeCompSize_pos
    {P : TotalRPF 2 | WildcardMagnitude.val (1 / 2 : ℝ≥0∞) < P.1 0 1 ∧ P.1 0 1 < .val 4}
    (finThreeSubSet
      {P : TotalRPF 2 | WildcardMagnitude.val (1 / 2 : ℝ≥0∞) < P.1 0 1 ∧ P.1 0 1 < .val 4})

/-- `fig10InteriorPatch` is an interior open patch on `TotalRPF 3`. -/
theorem isInteriorOpenPatch_fig10InteriorPatch : IsInteriorOpenPatch fig10InteriorPatch := by
  refine IsInteriorOpenPatch.comp (by decide) finThreeCompSize_pos finThreeSplitEquiv
    (IsInteriorOpenPatch.two (by decide : (0 : Fin 2) ≠ 1) (1 / 2) 4) fun k ↦ ?_
  fin_cases k <;> dsimp only [finThreeSubSet]
  · exact IsInteriorOpenPatch.two (by decide : (0 : Fin 2) ≠ 1) (1 / 2) 4
  · exact IsInteriorOpenPatch.one

/-- The uniform totally comparable RPF on `Fin K`. -/
noncomputable def uniformTotalRPF (K : ℕ) : TotalRPF K :=
  ⟨RelProbFun.uniform (Fin K), fun h₁ h₂ ↦ by
    rw [RelProbFun.comparable_iff, RelProbFun.uniform_apply]
    exact WildcardMagnitude.one_ne_wildcard⟩

/-- `uniformTotalRPF 3` belongs to `fig10InteriorPatch` (establishing nonemptiness). -/
theorem uniformTotalRPF_mem_fig10InteriorPatch : uniformTotalRPF 3 ∈ fig10InteriorPatch := by
  have hhalf : (1 / 2 : ℝ≥0∞) < 1 :=
    (ENNReal.div_lt_iff (Or.inl two_ne_zero) (Or.inl ENNReal.ofNat_ne_top)).mpr (by norm_num)
  refine ⟨?_, fun k ↦ ?_⟩
  · change WildcardMagnitude.val (1 / 2 : ℝ≥0∞) <
        (extractTop finThreeSplitEquiv finThreeCompSize_pos (uniformTotalRPF 3)).1 0 1 ∧
      (extractTop finThreeSplitEquiv finThreeCompSize_pos (uniformTotalRPF 3)).1 0 1 < .val 4
    rw [extractTop_apply, compFinset_finThreeSplitEquiv_zero, compFinset_finThreeSplitEquiv_one]
    have hrat : (uniformTotalRPF 3).1.eventRatio ({1, 2} : Finset (Fin 3)) {0} 0 = .val 2 := by
      rw [RelProbFun.eventRatio_def, Finset.sum_pair (by decide), Finset.sum_singleton]
      change ((1 : WildcardMagnitude) + 1) / 1 = .val 2
      rw [div_one, ← WildcardMagnitude.val_one, WildcardMagnitude.val_add_val]; norm_num
    rw [(uniformTotalRPF 3).1.eventRPF_eq_eventRatio_of_ne_wildcard (uniformTotalRPF 3).2
      (hrat ▸ WildcardMagnitude.val_ne_wildcard 2), hrat,
      WildcardMagnitude.val_lt_val, WildcardMagnitude.val_lt_val]
    exact ⟨hhalf.trans (by norm_num), by norm_num⟩
  · fin_cases k <;> dsimp only [finThreeSubSet]
    · change WildcardMagnitude.val (1 / 2 : ℝ≥0∞) < 1 ∧ (1 : WildcardMagnitude) < .val 4
      rw [← WildcardMagnitude.val_one, WildcardMagnitude.val_lt_val, WildcardMagnitude.val_lt_val]
      exact ⟨hhalf, by norm_num⟩
    · trivial

/-- Concrete facet patch on `TotalRPF 3` at outcome `1` (touching a simplex side). -/
def fig11FacetPatch : Set (TotalRPF 3) :=
  patchCompSet finThreeSplitEquiv finThreeCompSize_pos
    {P : TotalRPF 2 | WildcardMagnitude.val (1 / 2 : ℝ≥0∞) < P.1 0 1 ∧ P.1 0 1 < .val 4}
    (finThreeSubSet {P : TotalRPF 2 | P.1 0 1 < WildcardMagnitude.val 2})

/-- `fig11FacetPatch` is a facet patch at outcome `1 : Fin 3`. -/
theorem isFacetPatch_fig11FacetPatch : IsFacetPatch 1 fig11FacetPatch := by
  change IsFacetPatch (finThreeSplitEquiv ⟨0, 0⟩) fig11FacetPatch
  refine IsFacetPatch.comp (by decide) finThreeCompSize_pos finThreeSplitEquiv 0 0
    (IsInteriorOpenPatch.two (by decide : (0 : Fin 2) ≠ 1) (1 / 2) 4)
    (IsFacetPatch.two (by decide : (0 : Fin 2) ≠ 1) 2) fun k hk ↦ ?_
  fin_cases k <;> dsimp only [finThreeSubSet] <;> [exact absurd rfl hk; exact .one]

/-- Concrete exterior open patch on `TotalRPF 3` touching both an edge and corner `0`. -/
def fig11EdgeCornerExteriorPatch : Set (TotalRPF 3) :=
  patchCompSet finThreeSplitEquiv finThreeCompSize_pos
    {P : TotalRPF 2 | P.1 0 1 < .val 1} (finThreeSubSet {P : TotalRPF 2 | P.1 0 1 < .val 3})

/-- `fig11EdgeCornerExteriorPatch` is an exterior open patch on `TotalRPF 3`. -/
theorem isExteriorOpenPatch_fig11EdgeCornerExteriorPatch :
    IsExteriorOpenPatch fig11EdgeCornerExteriorPatch := by
  refine IsExteriorOpenPatch.comp (by decide) finThreeCompSize_pos finThreeSplitEquiv 0
    (IsFacetPatch.two (by decide : (0 : Fin 2) ≠ 1) 1)
    (Or.inr (.of_facet (IsFacetPatch.two (by decide : (0 : Fin 2) ≠ 1) 3))) fun k hk ↦ ?_
  fin_cases k <;> dsimp only [finThreeSubSet] <;> [exact absurd rfl hk; exact .one]

/-- Corner-touching exterior open patch with `P({1, 2}, {0}) < 1` and `1 < P(1, 2) < 3`. -/
def fig11CornerExteriorPatch : Set (TotalRPF 3) :=
  patchCompSet finThreeSplitEquiv finThreeCompSize_pos {P : TotalRPF 2 | P.1 0 1 < .val 1}
    (finThreeSubSet {P : TotalRPF 2 | .val 1 < P.1 0 1 ∧ P.1 0 1 < .val 3})

/-- `fig11CornerExteriorPatch` is an exterior open patch on `TotalRPF 3`. -/
theorem isExteriorOpenPatch_fig11CornerExteriorPatch :
    IsExteriorOpenPatch fig11CornerExteriorPatch := by
  refine IsExteriorOpenPatch.comp (by decide) finThreeCompSize_pos finThreeSplitEquiv 0
    (IsFacetPatch.two (by decide : (0 : Fin 2) ≠ 1) 1)
    (Or.inl (IsInteriorOpenPatch.two (by decide : (0 : Fin 2) ≠ 1) 1 3)) fun k hk ↦ ?_
  fin_cases k <;> dsimp only [finThreeSubSet] <;> [exact absurd rfl hk; exact .one]

/-- The boundary limit `loseInfoLimitTotalRPF` belongs to `fig11CornerExteriorPatch`. -/
theorem loseInfoLimitTotalRPF_mem_fig11CornerExteriorPatch :
    loseInfoLimitTotalRPF ∈ fig11CornerExteriorPatch := by
  refine ⟨?_, fun k ↦ ?_⟩
  · change (extractTop finThreeSplitEquiv finThreeCompSize_pos loseInfoLimitTotalRPF).1 0 1 < .val 1
    rw [extractTop_apply, compFinset_finThreeSplitEquiv_zero, compFinset_finThreeSplitEquiv_one]
    have hrat : loseInfoLimitTotalRPF.1.eventRatio ({1, 2} : Finset (Fin 3)) {0} 0 = 0 := by
      rw [RelProbFun.eventRatio_def, Finset.sum_pair (by decide), Finset.sum_singleton,
        loseInfoLimitTotalRPF_one_zero, loseInfoLimitTotalRPF_two_zero,
        loseInfoLimitTotalRPF.1.apply_self 0, add_zero, div_one]
    rw [loseInfoLimitTotalRPF.1.eventRPF_eq_eventRatio_of_ne_wildcard loseInfoLimitTotalRPF.2
      (hrat ▸ WildcardMagnitude.zero_ne_wildcard), hrat, WildcardMagnitude.zero_lt_val]
    exact zero_lt_one
  · fin_cases k <;> dsimp only [finThreeSubSet]
    · change .val 1 < loseInfoLimitTotalRPF.1 1 2 ∧ loseInfoLimitTotalRPF.1 1 2 < .val 3
      rw [loseInfoLimitTotalRPF_one_two, WildcardMagnitude.val_lt_val, WildcardMagnitude.val_lt_val]
      exact ⟨by norm_num, by norm_num⟩
    · trivial

/-- As `ε → 0⁺`, `loseInfoFamily ε` eventually belongs to `fig11CornerExteriorPatch`. -/
theorem eventually_loseInfoFamily_mem_fig11CornerExteriorPatch :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), loseInfoFamily ε ∈ fig11CornerExteriorPatch :=
  tendsto_loseInfoFamily.eventually
    ((isOpen_of_isExteriorOpenPatch isExteriorOpenPatch_fig11CornerExteriorPatch).mem_nhds
      loseInfoLimitTotalRPF_mem_fig11CornerExteriorPatch)

private theorem totallyMutuallyPossible_finTwoSymm {x : ℝ≥0∞} (hx0 : 0 < x) (hxt : x < ⊤) :
    (totalRPFFinTwoEquiv.symm x).1.TotallyMutuallyPossible := by
  intro i j; fin_cases i <;> fin_cases j
  · exact (totalRPFFinTwoEquiv.symm x).1.mutuallyPossible_self 0
  · rw [RelProbFun.mutuallyPossible_iff]
    change 0 < (totalRPFFinTwoEquiv.symm x).1 0 1 ∧ (totalRPFFinTwoEquiv.symm x).1 0 1 < ⊤
    rw [totalRPFFinTwoEquiv_symm_zero_one]
    exact ⟨WildcardMagnitude.zero_lt_val.mpr hx0, WildcardMagnitude.val_lt_top.mpr hxt⟩
  · rw [RelProbFun.mutuallyPossible_iff]
    change 0 < (totalRPFFinTwoEquiv.symm x).1 1 0 ∧ (totalRPFFinTwoEquiv.symm x).1 1 0 < ⊤
    rw [totalRPFFinTwoEquiv_symm_one_zero]
    exact ⟨WildcardMagnitude.zero_lt_val.mpr (ENNReal.inv_pos.mpr hxt.ne),
      WildcardMagnitude.val_lt_top.mpr (ENNReal.inv_lt_top.mpr hx0)⟩
  · exact (totalRPFFinTwoEquiv.symm x).1.mutuallyPossible_self 1

/-- Boundary point concentrated at corner `0` with secondary ratio `P(1, 2) = 4` instead of `2`. -/
noncomputable def altCornerTotalRPF : TotalRPF 3 :=
  composeTotalRPF finThreeSplitEquiv (totalRPFFinTwoEquiv.symm 0)
    (finThreeSubRPF (totalRPFFinTwoEquiv.symm 4))
    (by
      have htmp : ∀ k : Fin 2,
          (finThreeSubRPF (totalRPFFinTwoEquiv.symm 4) k).1.TotallyMutuallyPossible := fun k ↦ by
        fin_cases k <;> dsimp only [finThreeSubRPF]
        · exact totallyMutuallyPossible_finTwoSymm (by norm_num) ENNReal.ofNat_ne_top.lt_top
        · intro i j; rw [Fin.eq_zero i, Fin.eq_zero j]; exact unitTotalRPF.1.mutuallyPossible_self 0
      exact ⟨fun k hk ↦ False.elim (hk (htmp k)), fun k hk ↦ False.elim (hk (htmp k))⟩)

/-- `altCornerTotalRPF` is certain at `0`, yet `altCornerTotalRPF ∉ fig11CornerExteriorPatch`. -/
theorem altCornerTotalRPF_certain_and_not_mem_fig11CornerExteriorPatch :
    (∀ h : Fin 3, h ≠ 0 → altCornerTotalRPF.1 0 h = ⊤) ∧
      altCornerTotalRPF ∉ fig11CornerExteriorPatch := by
  refine ⟨fun h hh ↦ ?_, fun hmem ↦ ?_⟩
  · have htop10 : (totalRPFFinTwoEquiv.symm 0).1 1 0 = ⊤ := by
      rw [totalRPFFinTwoEquiv_symm_one_zero, ENNReal.inv_zero, WildcardMagnitude.val_top]
    have hout1 : outcomeToSpace unitTotalRPF.1 0 = 1 := by
      simpa using sum_outcomeToSpace_eq_one (by decide) unitTotalRPF
    have hmul_top : ∀ i : Fin 2, outcomeToSpace unitTotalRPF.1 0 *
        (totalRPFFinTwoEquiv.symm 0).1 1 0 * branchMass (totalRPFFinTwoEquiv.symm 4).1 i = ⊤ :=
      fun i ↦ by
        rw [hout1, htop10, one_mul]
        obtain ⟨c, hc_eq, hc_pos⟩ := (WildcardMagnitude.pos_iff_exists_val _).mp
          (branchMass_pos _ (totalRPFFinTwoEquiv.symm 4).2 i)
        rw [hc_eq, ← WildcardMagnitude.val_top,
          WildcardMagnitude.val_mul_val_of_ne_zero ENNReal.top_ne_zero hc_pos.ne',
          ENNReal.top_mul hc_pos.ne', WildcardMagnitude.val_top]
    fin_cases h
    · exact absurd rfl hh
    · change altCornerTotalRPF.1 (finThreeSplitEquiv ⟨1, 0⟩) (finThreeSplitEquiv ⟨0, 0⟩) = ⊤
      exact (composeTotalRPF_of_ne _ _ _ _ (by decide : (1 : Fin 2) ≠ 0) 0 0).trans (hmul_top 0)
    · change altCornerTotalRPF.1 (finThreeSplitEquiv ⟨1, 0⟩) (finThreeSplitEquiv ⟨0, 1⟩) = ⊤
      exact (composeTotalRPF_of_ne _ _ _ _ (by decide : (1 : Fin 2) ≠ 0) 0 1).trans (hmul_top 1)
  · have hsub0 := hmem.2 0
    rw [altCornerTotalRPF, extractSub_composeTotalRPF] at hsub0
    have hlt : (totalRPFFinTwoEquiv.symm 4).1 0 1 < WildcardMagnitude.val 3 := hsub0.2
    rw [totalRPFFinTwoEquiv_symm_zero_one, WildcardMagnitude.val_lt_val] at hlt; norm_num at hlt

end FinThreeWitnesses

end Papers.arxiv_2212_14555
