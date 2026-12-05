module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
A. M. Vershik, "One-dimensional central measures on numberings of ordered sets",
arXiv:2210.08543 (v1), https://arxiv.org/abs/2210.08543. Original paper copyright (c) 2022
A. M. Vershik, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import Papers.arxiv_2210_08543.PosetIdeals
public import Papers.arxiv_2210_08543.LatticeSequences
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.ConditionalProbability
public import TauCeti.Algebra.GroupAction.FiniteSupportPerm
public import TauCeti.Probability.DeFinetti
public import TauCeti.Probability.Exchangeability
public import TauCeti.Probability.Process.PathLaw.FinitaryAction
public import TauCeti.Probability.Process.Tail.Basic

import Mathlib.Probability.Independence.InfinitePi
import TauCeti.Probability.DeFinetti.ExchangeableSigma.Basic
import TauCeti.Probability.Exchangeability.PathSpace.Exchangeable.Ergodic
import TauCeti.Probability.Exchangeability.PathSpace.Exchangeable.Sigma
import TauCeti.Probability.Exchangeability.PathSpace.Exchangeable.ToContractable
import TauCeti.Probability.Process.Tail.ShiftInvariant
import TauCeti.Probability.StrongLaw

/-!
# Central Measures, de Finetti Partitions, Tail Ergodicity, and Spectra (`arXiv:2210.08543`)

Formalization of central measures, de Finetti partitions, tail ergodicity, empirical frequencies,
and ideal-numbering spectra from `arXiv:2210.08543v1` (`main.tex`,
Sections 1.1, 1.3, and 2, before `\end{document}`):
1. **de Finetti partitions**: `SamePrefixMultiset`, `deFinettiSetoid`, `deFinettiSubsetSetoid`,
   `prefixFiber`, `isFinitePrefixFiber`.
2. **Central measures**: `IsSetCentral`, `IsSeqCentral`, `IsOffsetLatticeCentral`,
   `IsLatticeCentral`, `isSetCentral_cond`, `isOffsetLatticeCentral_iff`, `isLatticeCentral_iff`,
   `isSeqCentral_iff_exchangeableLaw`.
3. **Tail ergodicity and frequencies**: `tailSigma`, `IsTailErgodic`, `isTailErgodic_cond`,
   `isSeqCentral_and_isTailErgodic_iff_infinitePi`, `HasEmpiricalFreqs`, `hasEmpiricalFreqs_cond`,
   `AgreesWithOrder`, `hasEmpiricalFreqs_infinitePi`.
4. **Ideal-numbering centrality and spectrum**: `IdealNumberingSeq`,
   `measurableSet_idealNumberingSeq`, `IsIdealCentral`, `HasChainFreq`, `HasChainSpectrum`,
   `hasChainSpectrum_cond`, `IsNondegenerateSpectrum`.

## Formalization notes
None in this module (uses the non-strict `latticeSequences` from `LatticeSequences.lean`).
-/

public section

noncomputable section

namespace Papers.arxiv_2210_08543

open Filter MeasureTheory ProbabilityTheory TauCeti TauCeti.Probability
open scoped Topology

/-! ### 1. de Finetti partitions -/

section DeFinettiPartition

/-- Two sequences agree up to a permutation of their first `n` coordinates and equality beyond
`n`. -/
def SamePrefixMultiset {α : Type*} (n : ℕ) (x y : ℕ → α) : Prop :=
  prefixMultiset (fun i : Fin n ↦ x i) = prefixMultiset (fun i : Fin n ↦ y i) ∧
    ∀ m, n ≤ m → x m = y m

/-- Definitional characterization of `SamePrefixMultiset`. -/
theorem samePrefixMultiset_iff {α : Type*} (n : ℕ) (x y : ℕ → α) :
    SamePrefixMultiset n x y ↔
      prefixMultiset (fun i : Fin n ↦ x i) = prefixMultiset (fun i : Fin n ↦ y i) ∧
        ∀ m, n ≤ m → x m = y m := Iff.rfl

/-- `SamePrefixMultiset` is monotone in the cutoff `n`. -/
theorem SamePrefixMultiset.mono {α : Type*} {m n : ℕ} (hmn : m ≤ n) {x y : ℕ → α}
    (h : SamePrefixMultiset m x y) : SamePrefixMultiset n x y := by
  rcases h with ⟨hmult, htail⟩
  refine ⟨?_, fun k hk ↦ htail k (hmn.trans hk)⟩
  rw [prefixMultiset_eq_iff_exists_perm] at hmult ⊢
  obtain ⟨σ, hσ⟩ := hmult
  let extPerm (ρ : Equiv.Perm (Fin m)) (i : Fin n) : Fin n :=
    if hi : (i : ℕ) < m then Fin.castLE hmn (ρ ⟨i, hi⟩) else i
  have hext : ∀ (ρ : Equiv.Perm (Fin m)) (i : Fin n), extPerm ρ (extPerm ρ.symm i) = i := by
    intro ρ i; by_cases hi : (i : ℕ) < m
    · simp [extPerm, hi, (ρ.symm ⟨i, hi⟩).isLt]
    · simp [extPerm, hi]
  refine ⟨⟨extPerm σ, extPerm σ.symm, hext σ.symm, hext σ⟩, funext fun i ↦ ?_⟩
  by_cases hi : (i : ℕ) < m
  · simpa [extPerm, hi] using congrFun hσ ⟨i, hi⟩
  · simp [extPerm, hi, htail i (Nat.le_of_not_lt hi)]

/-- The de Finetti partition (equivalence relation) on `ℕ → α`: two sequences are equivalent iff
they agree up to a permutation of some finite initial segment. -/
def deFinettiSetoid (α : Type*) : Setoid (ℕ → α) where
  r x y := ∃ n : ℕ, SamePrefixMultiset n x y
  iseqv :=
    { refl x := ⟨0, rfl, fun _ _ ↦ rfl⟩
      symm := fun ⟨n, hm, ht⟩ ↦ ⟨n, hm.symm, fun m hnm ↦ (ht m hnm).symm⟩
      trans := fun {x y z} ⟨m, hxy⟩ ⟨n, hyz⟩ ↦ by
        obtain ⟨h1m, h1t⟩ := hxy.mono (le_max_left m n)
        obtain ⟨h2m, h2t⟩ := hyz.mono (le_max_right m n)
        exact ⟨max m n, h1m.trans h2m, fun k hk ↦ (h1t k hk).trans (h2t k hk)⟩ }

/-- Membership in `deFinettiSetoid`. -/
@[simp, grind =]
theorem deFinettiSetoid_iff {α : Type*} (x y : ℕ → α) :
    (deFinettiSetoid α).r x y ↔ ∃ n : ℕ, SamePrefixMultiset n x y := Iff.rfl

/-- Two sequences belong to the same class of the de Finetti partition iff they lie in the same
orbit of `TauCeti.FinitaryPerm` acting on `ℕ → α`. -/
theorem deFinettiSetoid_iff_exists_finitaryPerm {α : Type*} (x y : ℕ → α) :
    (deFinettiSetoid α).r x y ↔ ∃ g : TauCeti.FinitaryPerm, g • x = y := by
  constructor
  · rintro ⟨n, hmult, htail⟩
    obtain ⟨σ, hσ⟩ := (prefixMultiset_eq_iff_exists_perm _ _).mp hmult
    let π : Equiv.Perm ℕ := Equiv.Perm.viaFintypeEmbedding σ Fin.valEmbedding
    have hnot : ∀ m, n ≤ m → m ∉ Set.range (Fin.valEmbedding : Fin n ↪ ℕ) := by
      rintro m hm ⟨i, rfl⟩; exact i.isLt.not_ge hm
    have hπfin : (MulAction.fixedBy ℕ π)ᶜ.Finite :=
      finite_compl_fixedBy_of_eventually_eq_self ⟨n, fun m hm ↦
        Equiv.Perm.viaFintypeEmbedding_apply_notMem_range σ _ (hnot m hm)⟩
    refine ⟨FinitaryPerm.ofPerm π hπfin, funext fun m ↦ ?_⟩
    rw [finitaryPerm_smul_path_apply, FinitaryPerm.toPerm_ofPerm]
    rcases lt_or_ge m n with hm | hm
    · have hinv : π⁻¹ m = (σ.symm ⟨m, hm⟩ : ℕ) := by
        rw [Equiv.Perm.inv_def, Equiv.symm_apply_eq]
        simpa [π] using (Equiv.Perm.viaFintypeEmbedding_apply_image σ Fin.valEmbedding
          (σ.symm ⟨m, hm⟩)).symm
      rw [hinv]; simpa using congrFun hσ (σ.symm ⟨m, hm⟩)
    · have hfix : π⁻¹ m = m := by
        rw [Equiv.Perm.inv_def, Equiv.symm_apply_eq]
        exact (Equiv.Perm.viaFintypeEmbedding_apply_notMem_range σ _ (hnot m hm)).symm
      rw [hfix]; exact htail m hm
  · rintro ⟨g, rfl⟩
    obtain ⟨n, hn⟩ :=
      eventually_eq_self_of_finite_compl_fixedBy (FinitaryPerm.finite_compl_fixedBy_toPerm g)
    have hinv : ∀ m, n ≤ m → (FinitaryPerm.toPerm g)⁻¹ m = m := fun m hm ↦ by
      rw [Equiv.Perm.inv_def, Equiv.symm_apply_eq]; exact (hn m hm).symm
    have hlt : ∀ i : Fin n, ((FinitaryPerm.toPerm g)⁻¹ i : ℕ) < n := fun i ↦ by
      by_contra hge
      have h1 := hn _ (Nat.le_of_not_lt hge)
      rw [Equiv.Perm.inv_def, Equiv.apply_symm_apply] at h1
      exact i.isLt.not_ge (h1 ▸ Nat.le_of_not_lt hge)
    let σ : Equiv.Perm (Fin n) :=
      Equiv.ofBijective (fun i : Fin n ↦ ⟨(FinitaryPerm.toPerm g)⁻¹ i, hlt i⟩)
        (Finite.injective_iff_bijective.mp fun i j hij ↦ Fin.ext <|
          (FinitaryPerm.toPerm g)⁻¹.injective (congrArg Fin.val hij))
    refine ⟨n, ?_, fun m hm ↦ by simp [hinv m hm]⟩
    rw [show (fun i : Fin n ↦ (g • x) i) = (fun i : Fin n ↦ x i) ∘ σ from
      funext fun i ↦ by simp [σ]]
    exact (prefixMultiset_comp_perm (fun i : Fin n ↦ x i) σ).symm

/-- The induced de Finetti partition on a subset `S : Set (ℕ → α)`. -/
def deFinettiSubsetSetoid {α : Type*} (S : Set (ℕ → α)) : Setoid S :=
  Setoid.comap Subtype.val (deFinettiSetoid α)

/-- Unfolding characterization of `deFinettiSubsetSetoid`. -/
@[simp, grind =]
theorem deFinettiSubsetSetoid_iff {α : Type*} {S : Set (ℕ → α)} (x y : S) :
    (deFinettiSubsetSetoid S).r x y ↔ (deFinettiSetoid α).r x.1 y.1 := Iff.rfl

/-- The fiber of valid length-`n` prefixes that extend a tail `t` into `S`. -/
def prefixFiber {α : Type*} (S : Set (ℕ → α)) (n : ℕ) (t : ℕ → α) : Set (Fin n → α) :=
  { w | prependPrefix w t ∈ S }

/-- Membership in `prefixFiber`. -/
@[simp, grind =]
theorem mem_prefixFiber {α : Type*} {S : Set (ℕ → α)} {n : ℕ} {t : ℕ → α} {w : Fin n → α} :
    w ∈ prefixFiber S n t ↔ prependPrefix w t ∈ S := Iff.rfl

/-- On a finite alphabet, every prefix fiber `prefixFiber S n t` is finite. -/
theorem isFinitePrefixFiber {α : Type*} [Finite α] (S : Set (ℕ → α)) (n : ℕ) (t : ℕ → α) :
    (prefixFiber S n t).Finite := Set.toFinite _

end DeFinettiPartition

/-! ### 2. Central measures -/

section CentralMeasures

/-- A measure `μ` on `ℕ → α` is central on `S` if `μ Sᶜ = 0` and any two length-`n` prefixes
`w₁, w₂` with the same multiset of values assign equal mass to tail events restricted to tails
extending both `w₁` and `w₂` into `S`. -/
def IsSetCentral {α : Type*} [MeasurableSpace α] (S : Set (ℕ → α))
    (μ : Measure (ℕ → α)) : Prop :=
  μ Sᶜ = 0 ∧
    ∀ (n : ℕ) (w₁ w₂ : Fin n → α), prefixMultiset w₁ = prefixMultiset w₂ →
      ∀ ⦃B : Set (ℕ → α)⦄, MeasurableSet B →
        μ (prefixCyl w₁ ∩ (shiftTail n) ⁻¹'
            (B ∩ { t | prependPrefix w₁ t ∈ S ∧ prependPrefix w₂ t ∈ S })) =
          μ (prefixCyl w₂ ∩ (shiftTail n) ⁻¹'
            (B ∩ { t | prependPrefix w₁ t ∈ S ∧ prependPrefix w₂ t ∈ S }))

/-- Unfolding characterization of `IsSetCentral`. -/
theorem isSetCentral_iff {α : Type*} [MeasurableSpace α] (S : Set (ℕ → α))
    (μ : Measure (ℕ → α)) :
    IsSetCentral S μ ↔
      μ Sᶜ = 0 ∧
        ∀ (n : ℕ) (w₁ w₂ : Fin n → α), prefixMultiset w₁ = prefixMultiset w₂ →
          ∀ ⦃B : Set (ℕ → α)⦄, MeasurableSet B →
            μ (prefixCyl w₁ ∩ (shiftTail n) ⁻¹'
                (B ∩ { t | prependPrefix w₁ t ∈ S ∧ prependPrefix w₂ t ∈ S })) =
              μ (prefixCyl w₂ ∩ (shiftTail n) ⁻¹'
                (B ∩ { t | prependPrefix w₁ t ∈ S ∧ prependPrefix w₂ t ∈ S })) := Iff.rfl

/-- A measure `μ` on `ℕ → α` is central on the full sequence space `ℕ → α`. -/
def IsSeqCentral {α : Type*} [MeasurableSpace α] (μ : Measure (ℕ → α)) : Prop :=
  IsSetCentral Set.univ μ

/-- Unfolding characterization of `IsSeqCentral`. -/
theorem isSeqCentral_iff {α : Type*} [MeasurableSpace α] (μ : Measure (ℕ → α)) :
    IsSeqCentral μ ↔
      ∀ (n : ℕ) (w₁ w₂ : Fin n → α), prefixMultiset w₁ = prefixMultiset w₂ →
        ∀ ⦃B : Set (ℕ → α)⦄, MeasurableSet B →
          μ (prefixCyl w₁ ∩ (shiftTail n) ⁻¹' B) = μ (prefixCyl w₂ ∩ (shiftTail n) ⁻¹' B) := by
  simp [IsSeqCentral, IsSetCentral]

/-- A measure `μ` on `ℕ → P` is `k₀`-offset lattice central if it is central on
`offsetLatticeSequences P k₀`. -/
def IsOffsetLatticeCentral (P : Type*) [PartialOrder P] [MeasurableSpace P] (k₀ : P → ℕ)
    (μ : Measure (ℕ → P)) : Prop := IsSetCentral (offsetLatticeSequences P k₀) μ

/-- Definitional unfolding of `IsOffsetLatticeCentral`. -/
theorem isOffsetLatticeCentral_def (P : Type*) [PartialOrder P] [MeasurableSpace P] (k₀ : P → ℕ)
    (μ : Measure (ℕ → P)) :
    IsOffsetLatticeCentral P k₀ μ = IsSetCentral (offsetLatticeSequences P k₀) μ := by rfl

/-- A measure `μ` on `ℕ → P` is central on the space `latticeSequences P` of lattice sequences. -/
def IsLatticeCentral (P : Type*) [PartialOrder P] [MeasurableSpace P]
    (μ : Measure (ℕ → P)) : Prop := IsOffsetLatticeCentral P (fun _ ↦ 0) μ

/-- `IsLatticeCentral` is the zero-offset specialization of `IsOffsetLatticeCentral`. -/
@[simp]
theorem isLatticeCentral_eq_offset_zero (P : Type*) [PartialOrder P] [MeasurableSpace P]
    (μ : Measure (ℕ → P)) :
    IsLatticeCentral P μ = IsOffsetLatticeCentral P (fun _ ↦ 0) μ := by rfl

/-- Conditioning a central measure on `ℕ → α` on a measurable set `S` with `0 < μ S` and
`μ S ≠ ⊤` produces a central probability measure on `S`. -/
theorem isSetCentral_cond {α : Type*} [MeasurableSpace α] {μ : Measure (ℕ → α)}
    {S : Set (ℕ → α)} (hμ : IsSeqCentral μ) (hS : MeasurableSet S)
    (hS₀ : 0 < μ S) (hS_top : μ S ≠ ⊤) :
    IsProbabilityMeasure (μ[|S]) ∧ IsSetCentral S (μ[|S]) := by
  refine ⟨cond_isProbabilityMeasure_of_finite hS₀.ne' hS_top, ?_, ?_⟩
  · rw [cond_apply hS, Set.inter_compl_self, measure_empty, mul_zero]
  · intro n w₁ w₂ hm B hB
    let A : Set (ℕ → α) := { t | prependPrefix w₁ t ∈ S ∧ prependPrefix w₂ t ∈ S }
    have hA : MeasurableSet A :=
      ((measurable_prependPrefix w₁) hS).inter ((measurable_prependPrefix w₂) hS)
    have hsub : ∀ {w : Fin n → α}, (∀ t, t ∈ A → prependPrefix w t ∈ S) →
        S ∩ (prefixCyl w ∩ (shiftTail n) ⁻¹' (B ∩ A)) =
          prefixCyl w ∩ (shiftTail n) ⁻¹' (B ∩ A) := fun hw ↦
      Set.inter_eq_right.mpr fun x hx ↦ (prependPrefix_shiftTail_eq hx.1).symm ▸ hw _ hx.2.2
    rw [cond_apply hS, cond_apply hS, hsub fun _ ht ↦ ht.1, hsub fun _ ht ↦ ht.2]
    congr 1; exact (isSeqCentral_iff μ).mp hμ n w₁ w₂ hm (hB.inter hA)

/-- Simplified characterization of `IsOffsetLatticeCentral` in terms of `k₀`-offset lattice
prefixes. -/
theorem isOffsetLatticeCentral_iff {P : Type*} [PartialOrder P] [MeasurableSpace P]
    {k₀ : P → ℕ} {μ : Measure (ℕ → P)} :
    IsOffsetLatticeCentral P k₀ μ ↔
      μ (offsetLatticeSequences P k₀)ᶜ = 0 ∧
        ∀ (n : ℕ) (w₁ w₂ : Fin n → P),
          IsOffsetLatticePrefix k₀ w₁ → IsOffsetLatticePrefix k₀ w₂ →
          prefixMultiset w₁ = prefixMultiset w₂ →
          ∀ ⦃B : Set (ℕ → P)⦄, MeasurableSet B →
            μ (prefixCyl w₁ ∩ (shiftTail n) ⁻¹' B) =
              μ (prefixCyl w₂ ∩ (shiftTail n) ⁻¹' B) := by
  rw [isOffsetLatticeCentral_def, isSetCentral_iff]
  have hinter : ∀ {n : ℕ} {w₁ w₂ : Fin n → P} {B : Set (ℕ → P)},
      IsOffsetLatticePrefix k₀ w₁ → IsOffsetLatticePrefix k₀ w₂ →
      prefixMultiset w₁ = prefixMultiset w₂ →
      (prefixCyl w₁ ∩ (shiftTail n) ⁻¹' B) ∩ offsetLatticeSequences P k₀ =
        prefixCyl w₁ ∩ (shiftTail n) ⁻¹'
          (B ∩ { t | prependPrefix w₁ t ∈ offsetLatticeSequences P k₀ ∧
            prependPrefix w₂ t ∈ offsetLatticeSequences P k₀ }) := by
    intro n w₁ w₂ B hw₁ hw₂ hm; ext x
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq]
    refine ⟨fun ⟨⟨hx1, hxB⟩, hxL⟩ ↦ ?_, fun ⟨hx1, hxB, h1, _⟩ ↦
      ⟨⟨hx1, hxB⟩, (prependPrefix_shiftTail_eq hx1) ▸ h1⟩⟩
    have h1 : prependPrefix w₁ (shiftTail n x) ∈ offsetLatticeSequences P k₀ := by
      rwa [prependPrefix_shiftTail_eq hx1]
    exact ⟨hx1, hxB, h1, (prependPrefix_mem_offsetLatticeSequences_iff hw₁ hw₂ hm _).mp h1⟩
  have hand : ∀ {n : ℕ} (w₁ w₂ : Fin n → P),
      { t : ℕ → P | prependPrefix w₁ t ∈ offsetLatticeSequences P k₀ ∧
          prependPrefix w₂ t ∈ offsetLatticeSequences P k₀ } =
        { t : ℕ → P | prependPrefix w₂ t ∈ offsetLatticeSequences P k₀ ∧
          prependPrefix w₁ t ∈ offsetLatticeSequences P k₀ } := fun w₁ w₂ ↦ by ext t; exact and_comm
  constructor
  · rintro ⟨hcompl, hcent⟩; refine ⟨hcompl, fun n w₁ w₂ hw₁ hw₂ hm B hB ↦ ?_⟩
    rw [← measure_inter_conull (s := prefixCyl w₁ ∩ (shiftTail n) ⁻¹' B) hcompl,
      ← measure_inter_conull (s := prefixCyl w₂ ∩ (shiftTail n) ⁻¹' B) hcompl,
      hinter hw₁ hw₂ hm, hinter hw₂ hw₁ hm.symm, hand w₂ w₁]
    exact hcent n w₁ w₂ hm hB
  · rintro ⟨hcompl, hsimple⟩; refine ⟨hcompl, fun n w₁ w₂ hm B hB ↦ ?_⟩
    by_cases hpair : IsOffsetLatticePrefix k₀ w₁ ∧ IsOffsetLatticePrefix k₀ w₂
    · rw [← hinter hpair.1 hpair.2 hm, hand w₁ w₂, ← hinter hpair.2 hpair.1 hm.symm,
        measure_inter_conull hcompl, measure_inter_conull hcompl]
      exact hsimple n w₁ w₂ hpair.1 hpair.2 hm hB
    · have hempty : { t : ℕ → P | prependPrefix w₁ t ∈ offsetLatticeSequences P k₀ ∧
          prependPrefix w₂ t ∈ offsetLatticeSequences P k₀ } = ∅ := by
        ext t; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
        exact fun h1 h2 ↦ hpair
          ⟨isOffsetLatticePrefix_of_prependPrefix_mem h1,
            isOffsetLatticePrefix_of_prependPrefix_mem h2⟩
      rw [hempty, Set.inter_empty, Set.preimage_empty, Set.inter_empty, Set.inter_empty]

/-- Simplified characterization of `IsLatticeCentral` in terms of lattice prefixes. -/
theorem isLatticeCentral_iff {P : Type*} [PartialOrder P] [MeasurableSpace P]
    {μ : Measure (ℕ → P)} :
    IsLatticeCentral P μ ↔
      μ (latticeSequences P)ᶜ = 0 ∧
        ∀ (n : ℕ) (w₁ w₂ : Fin n → P),
          IsLatticePrefix w₁ → IsLatticePrefix w₂ →
          prefixMultiset w₁ = prefixMultiset w₂ →
          ∀ ⦃B : Set (ℕ → P)⦄, MeasurableSet B →
            μ (prefixCyl w₁ ∩ (shiftTail n) ⁻¹' B) =
              μ (prefixCyl w₂ ∩ (shiftTail n) ⁻¹' B) := by
  rw [isLatticeCentral_eq_offset_zero, latticeSequences_eq_offset_zero]
  simp only [isLatticePrefix_eq_isOffsetLatticePrefix_zero]
  exact isOffsetLatticeCentral_iff

private theorem smulInvariantMeasure_of_isSeqCentral {α : Type*} [MeasurableSpace α]
    [DiscreteMeasurableSpace α] [Countable α] {μ : Measure (ℕ → α)} [IsFiniteMeasure μ]
    (hμ : IsSeqCentral μ) : SMulInvariantMeasure FinitaryPerm (ℕ → α) μ := by
  refine ⟨fun g _ hs ↦ ?_⟩
  rw [preimage_finitaryPerm_smul_path]
  set π := (FinitaryPerm.toPerm g)⁻¹
  have hπfin : (MulAction.fixedBy ℕ π)ᶜ.Finite := by
    simpa only [π, MulAction.fixedBy_inv ℕ] using FinitaryPerm.finite_compl_fixedBy_toPerm g
  obtain ⟨N₀, hN₀⟩ := eventually_eq_self_of_finite_compl_fixedBy hπfin
  have hπm : Measurable (permReindex (α := α) π) := measurable_reindex π
  have hmap : μ.map (permReindex (α := α) π) = μ := by
    refine measure_eq_of_fin_marginals_eq fun m S hS ↦ ?_
    let N := max m N₀
    have hmN : m ≤ N := le_max_left m N₀
    have hlt : ∀ i : Fin N, (π i : ℕ) < N := fun i ↦ by
      by_contra hge
      have h1 := hN₀ (π i) ((le_max_right m N₀).trans (Nat.le_of_not_lt hge))
      exact i.isLt.not_ge (π.injective h1 ▸ Nat.le_of_not_lt hge)
    let σ : Equiv.Perm (Fin N) :=
      Equiv.ofBijective (fun i : Fin N ↦ ⟨π i, hlt i⟩)
        (Finite.injective_iff_bijective.mp fun i j hij ↦ Fin.ext <|
          π.injective (congrArg Fin.val hij))
    let S' : Set (Fin N → α) := { w | (fun i : Fin m ↦ w (Fin.castLE hmN i)) ∈ S }
    have hpre : prefixProj α m ⁻¹' S = ⋃ w ∈ S', prefixCyl w := by
      ext x
      simp only [Set.mem_preimage, Set.mem_iUnion, mem_prefixCyl, exists_prop, S',
        Set.mem_ofPred_eq]
      exact ⟨fun hx ↦ ⟨fun i : Fin N ↦ x i, hx, fun _ ↦ rfl⟩, fun ⟨w, hw, hxw⟩ ↦
        (show prefixProj α m x = fun i : Fin m ↦ w (Fin.castLE hmN i) from
          funext fun i ↦ hxw (Fin.castLE hmN i)) ▸ hw⟩
    have hdisj : S'.PairwiseDisjoint prefixCyl := fun w₁ _ w₂ _ hne ↦
      Set.disjoint_left.mpr fun x hx₁ hx₂ ↦ hne <| funext fun i ↦
        (mem_prefixCyl.mp hx₁ i).symm.trans (mem_prefixCyl.mp hx₂ i)
    have hperm_cyl : ∀ w : Fin N → α,
        permReindex (α := α) π ⁻¹' prefixCyl w = prefixCyl (w ∘ σ.symm) := fun w ↦ by
      ext x
      simp only [Set.mem_preimage, mem_prefixCyl, permReindex_apply, Function.comp_apply]
      refine ⟨fun h j ↦ ?_, fun h i ↦ by simpa [show (σ i : ℕ) = π i from rfl] using h (σ i)⟩
      have hσj : (π (σ.symm j : Fin N) : ℕ) = (j : ℕ) :=
        congrArg Fin.val (σ.apply_symm_apply j)
      simpa [hσj] using h (σ.symm j)
    have hdisj_perm : S'.PairwiseDisjoint (fun w ↦ permReindex (α := α) π ⁻¹' prefixCyl w) :=
      fun w₁ _ w₂ _ hne ↦ by
        rw [Function.onFun, hperm_cyl, hperm_cyl, Set.disjoint_left]
        intro x hx₁ hx₂; apply hne; funext i
        simpa using (mem_prefixCyl.mp hx₁ (σ i)).symm.trans (mem_prefixCyl.mp hx₂ (σ i))
    have hcyl_eq : ∀ w : Fin N → α,
        μ (permReindex (α := α) π ⁻¹' prefixCyl w) = μ (prefixCyl w) := fun w ↦ by
      rw [hperm_cyl]
      simpa using (isSeqCentral_iff μ).mp hμ N (w ∘ σ.symm) w
        (prefixMultiset_comp_perm w σ.symm) MeasurableSet.univ
    rw [Measure.map_map (measurable_prefixProj m) hπm,
      Measure.map_apply ((measurable_prefixProj m).comp hπm) hS,
      Measure.map_apply (measurable_prefixProj m) hS,
      Set.preimage_comp, hpre, Set.preimage_iUnion₂]
    have hS'_count : S'.Countable := Set.to_countable S'
    rw [measure_biUnion hS'_count hdisj_perm (fun w _ ↦ hπm (measurableSet_prefixCyl w)),
      measure_biUnion hS'_count hdisj (fun w _ ↦ measurableSet_prefixCyl w)]
    exact tsum_congr fun w ↦ hcyl_eq w.1
  rw [← Measure.map_apply hπm hs, hmap]

/-- A finite measure on `ℕ → α` (with `α` countable and discrete) is central iff it is
exchangeable. -/
theorem isSeqCentral_iff_exchangeableLaw {α : Type*} [MeasurableSpace α]
    [DiscreteMeasurableSpace α] [Countable α] {μ : Measure (ℕ → α)} [IsFiniteMeasure μ] :
    IsSeqCentral μ ↔ ExchangeableLaw μ := by
  constructor
  · intro hμ
    have : SMulInvariantMeasure FinitaryPerm (ℕ → α) μ := smulInvariantMeasure_of_isSeqCentral hμ
    exact exchangeableLaw_iff_smulInvariantMeasure.mpr this
  · intro hμ
    rw [isSeqCentral_iff]
    intro n w₁ w₂ hm B hB
    obtain ⟨σ, rfl⟩ := (prefixMultiset_eq_iff_exists_perm _ _).mp hm
    let π : Equiv.Perm ℕ := Equiv.Perm.viaFintypeEmbedding σ Fin.valEmbedding
    have hπ : ∀ m, n ≤ m → π m = m := fun m hm ↦
      Equiv.Perm.viaFintypeEmbedding_apply_notMem_range _ _ <| by
        rintro ⟨i, rfl⟩; exact i.isLt.not_ge hm
    have hpre : permReindex (α := α) π ⁻¹' (prefixCyl (w₂ ∘ σ) ∩ (shiftTail n) ⁻¹' B) =
        prefixCyl w₂ ∩ (shiftTail n) ⁻¹' B := by
      ext x
      simp only [Set.mem_preimage, Set.mem_inter_iff, mem_prefixCyl, permReindex_apply,
        Function.comp_apply]
      rw [show shiftTail n (permReindex (α := α) π x) = shiftTail n x from
        funext fun m ↦ by simp [shiftTail_apply, hπ (n + m) (Nat.le_add_right n m)]]
      refine and_congr_left fun _ ↦ ?_
      have hπ_apply : ∀ j : Fin n, π j = (σ j : ℕ) := fun j ↦ by
        simpa [π] using Equiv.Perm.viaFintypeEmbedding_apply_image σ Fin.valEmbedding j
      refine ⟨fun h i ↦ ?_, fun h j ↦ hπ_apply j ▸ h (σ j)⟩
      have hi := h (σ.symm i)
      rwa [hπ_apply (σ.symm i), Equiv.apply_symm_apply] at hi
    have hmeas : MeasurableSet (prefixCyl (w₂ ∘ σ) ∩ (shiftTail n) ⁻¹' B) :=
      (measurableSet_prefixCyl _).inter ((measurable_shiftTail n) hB)
    rw [← (hμ.measurePreserving_permReindex π).measure_preimage hmeas.nullMeasurableSet, hpre]

end CentralMeasures

/-! ### 3. Tail ergodicity, classical de Finetti theorem, and frequencies -/

section TailErgodic

/-- The tail σ-algebra on `ℕ → α`, defined as the infimum of the σ-algebras generated by
`shiftTail n`. -/
@[implicit_reducible]
def tailSigma (α : Type*) [MeasurableSpace α] : MeasurableSpace (ℕ → α) :=
  ⨅ n : ℕ, MeasurableSpace.comap (shiftTail n) inferInstance

/-- Definitional unfolding of `tailSigma`. -/
theorem tailSigma_def (α : Type*) [MeasurableSpace α] :
    tailSigma α = ⨅ n : ℕ, MeasurableSpace.comap (shiftTail n) inferInstance := by rfl

/-- The tail σ-algebra `tailSigma α` coincides with `TauCeti.Probability.pathTail α`. -/
theorem tailSigma_eq_pathTail {α : Type*} [MeasurableSpace α] : tailSigma α = pathTail α := by
  rw [tailSigma_def, pathTail_eq_iInf_comap_shift_iterate]
  exact iInf_congr fun n ↦ by rw [shiftTail_eq_shift_iterate n]

/-- A measure `μ` on `ℕ → α` is tail ergodic if every `tailSigma α`-measurable event has
measure `0` or `1`. -/
def IsTailErgodic {α : Type*} [MeasurableSpace α] (μ : Measure (ℕ → α)) : Prop :=
  ∀ s, MeasurableSet[tailSigma α] s → μ s = 0 ∨ μ s = 1

/-- Unfolding characterization of `IsTailErgodic`. -/
@[simp, grind =]
theorem isTailErgodic_iff {α : Type*} [MeasurableSpace α] (μ : Measure (ℕ → α)) :
    IsTailErgodic μ ↔ ∀ s, MeasurableSet[tailSigma α] s → μ s = 0 ∨ μ s = 1 := Iff.rfl

/-- Conditioning on a measurable event of positive finite measure preserves tail ergodicity. -/
theorem isTailErgodic_cond {α : Type*} [MeasurableSpace α] {μ : Measure (ℕ → α)}
    (hμ : IsTailErgodic μ) {S : Set (ℕ → α)} (hS : MeasurableSet S)
    (hS₀ : 0 < μ S) (hS_top : μ S ≠ ⊤) :
    IsTailErgodic (μ[|S]) := by
  intro s hs
  have hs_meas : MeasurableSet s :=
    (iInf_le (fun n ↦ MeasurableSpace.comap (shiftTail n) inferInstance) 0).trans
      (measurable_shiftTail 0).comap_le s hs
  rcases hμ s hs with h0 | h1
  · left; rw [cond_apply hS, measure_mono_null Set.inter_subset_right h0, mul_zero]
  · right
    have huniv : μ Set.univ = 1 := by
      rcases hμ Set.univ MeasurableSet.univ with hu0 | hu1
      · exact absurd (hu0 ▸ measure_mono (Set.subset_univ S) : μ S ≤ 0) hS₀.not_ge
      · exact hu1
    have : IsProbabilityMeasure μ := ⟨huniv⟩
    have hcompl : μ sᶜ = 0 := by
      rw [measure_compl hs_meas (measure_ne_top μ s), huniv, h1, tsub_self]
    have hinter_eq : μ (S ∩ s) = μ S := by
      have hadd : μ (S ∩ s) + μ (S \ s) = μ S := measure_inter_add_sdiff S hs_meas
      rwa [measure_mono_null (fun _ (hx : _ ∈ S \ s) ↦ hx.2) hcompl, add_zero] at hadd
    rw [cond_apply hS, hinter_eq, ENNReal.inv_mul_cancel hS₀.ne' hS_top]

/-- Classical de Finetti theorem for central measures: a probability measure on `ℕ → α`
(with `α` countable and discrete) is central and tail ergodic iff it is an i.i.d. product
measure `P^{⊗ℕ}`. -/
theorem isSeqCentral_and_isTailErgodic_iff_infinitePi {α : Type*} [MeasurableSpace α]
    [Countable α] [DiscreteMeasurableSpace α] {μ : Measure (ℕ → α)}
    [IsProbabilityMeasure μ] :
    IsSeqCentral μ ∧ IsTailErgodic μ ↔
      ∃ P : ProbabilityMeasure α, μ = Measure.infinitePi fun _ ↦ (P : Measure α) := by
  constructor
  · rintro ⟨hcent, herg⟩
    have hexch : ExchangeableLaw μ := isSeqCentral_iff_exchangeableLaw.mp hcent
    refine infinitePi_of_exchangeableSigma_trivial hexch fun s hs ↦ ?_
    obtain ⟨t, ht, hst⟩ := hexch.contractableLaw.exists_measurableSet_pathTail_ae_eq hs
    rw [← tailSigma_eq_pathTail] at ht; rw [measure_congr hst]; exact herg t ht
  · rintro ⟨P, rfl⟩
    refine ⟨isSeqCentral_iff_exchangeableLaw.mpr (exchangeableLaw_infinitePi_const P),
      fun s hs ↦ ?_⟩
    rw [tailSigma_eq_pathTail] at hs
    exact exchangeableSigma_trivial_of_infinitePi P (pathTail_le_exchangeableSigma s hs)

/-- A measure `μ` on `ℕ → α` has empirical frequencies `Λ : α → ℝ` if for each `a : α`, the
relative prefix counts `(prefixCount x n a : ℝ) / n` converge `μ`-almost surely to `Λ a`. -/
def HasEmpiricalFreqs {α : Type*} [MeasurableSpace α] (μ : Measure (ℕ → α))
    (Λ : α → ℝ) : Prop :=
  ∀ a : α, ∀ᵐ x ∂μ,
    Tendsto (fun n : ℕ ↦ (prefixCount x n a : ℝ) / n) atTop (𝓝 (Λ a))

/-- Unfolding characterization of `HasEmpiricalFreqs`. -/
@[simp, grind =]
theorem hasEmpiricalFreqs_iff {α : Type*} [MeasurableSpace α] (μ : Measure (ℕ → α))
    (Λ : α → ℝ) :
    HasEmpiricalFreqs μ Λ ↔
      ∀ a : α, ∀ᵐ x ∂μ,
        Tendsto (fun n : ℕ ↦ (prefixCount x n a : ℝ) / n) atTop (𝓝 (Λ a)) := Iff.rfl

/-- Conditioning on a measurable event of positive finite measure preserves `HasEmpiricalFreqs`. -/
theorem hasEmpiricalFreqs_cond {α : Type*} [MeasurableSpace α] {μ : Measure (ℕ → α)}
    {Λ : α → ℝ} (hμ : HasEmpiricalFreqs μ Λ) {S : Set (ℕ → α)} (hS : MeasurableSet S)
    (_hS₀ : 0 < μ S) (_hS_top : μ S ≠ ⊤) :
    HasEmpiricalFreqs (μ[|S]) Λ := fun a ↦ by
  rw [ae_iff, cond_apply hS, measure_mono_null Set.inter_subset_right (ae_iff.mp (hμ a)), mul_zero]

/-- A frequency assignment `Λ : P → ℝ` on a poset `P` agrees with the order if `b < a` implies
`Λ b < Λ a`. -/
def AgreesWithOrder {P : Type*} [PartialOrder P] (Λ : P → ℝ) : Prop :=
  ∀ ⦃a b : P⦄, b < a → Λ b < Λ a

/-- Unfolding characterization of `AgreesWithOrder`. -/
@[simp, grind =]
theorem agreesWithOrder_iff {P : Type*} [PartialOrder P] (Λ : P → ℝ) :
    AgreesWithOrder Λ ↔ ∀ ⦃a b : P⦄, b < a → Λ b < Λ a := Iff.rfl

/-- An i.i.d. product measure `P^{⊗ℕ}` has empirical frequencies given by `a ↦ P.real {a}`. -/
theorem hasEmpiricalFreqs_infinitePi {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] (P : ProbabilityMeasure α) :
    HasEmpiricalFreqs (Measure.infinitePi fun _ : ℕ ↦ (P : Measure α))
      fun a ↦ (P : Measure α).real {a} := by
  intro a
  let f : α → ℝ := Set.indicator {a} fun _ ↦ 1
  have hf_int : Integrable f (P : Measure α) :=
    (integrable_const (1 : ℝ)).mono'
      (measurable_const.indicator (measurableSet_singleton a)).aestronglyMeasurable
      (ae_of_all _ fun y ↦ by by_cases hy : y = a <;> simp [f, hy])
  have hsl := strong_law_ae_infinitePi (P : Measure α) hf_int
  rw [show ∫ y, f y ∂(P : Measure α) = (P : Measure α).real {a} by simp [f]] at hsl
  filter_upwards [hsl] with x hx
  rwa [show (fun n : ℕ ↦ (prefixCount x n a : ℝ) / n) =
      fun n : ℕ ↦ (n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, f (x i) from funext fun n ↦ by
    classical
    simp only [smul_eq_mul, f, Set.indicator_apply, Set.mem_singleton_iff, prefixCount_def,
      Finset.card_filter, Nat.cast_sum]
    rw [mul_comm, div_eq_mul_inv]
    congr 1; exact Finset.sum_congr rfl fun i _ ↦ by by_cases hxi : x i = a <;> simp [hxi]]

end TailErgodic

/-! ### 4. Ideal-numbering centrality and chain spectrum -/

section IdealCentralAndSpectrum

/-- The set of `P`-valued sequences realized by numberings of a lower set `I`. -/
def IdealNumberingSeq {P : Type*} [PartialOrder P] (I : LowerSet P) : Set (ℕ → P) :=
  { x | ∃ ψ : IdealNumbering I, ψ.val = x }

/-- Definitional unfolding of `IdealNumberingSeq`. -/
theorem idealNumberingSeq_def {P : Type*} [PartialOrder P] (I : LowerSet P) :
    IdealNumberingSeq I = { x | ∃ ψ : IdealNumbering I, ψ.val = x } := by rfl

/-- Membership characterization of `IdealNumberingSeq`. -/
@[simp, grind =]
theorem mem_idealNumberingSeq {P : Type*} [PartialOrder P] {I : LowerSet P} {x : ℕ → P} :
    x ∈ IdealNumberingSeq I ↔ ∃ ψ : IdealNumbering I, ψ.val = x := Iff.rfl

/-- Characterization of sequences in `IdealNumberingSeq I` via ideal membership, surjectivity onto
`I`, injectivity, and order-compatibility of indices. -/
theorem mem_idealNumberingSeq_iff {P : Type*} [PartialOrder P] {I : LowerSet P} {x : ℕ → P} :
    x ∈ IdealNumberingSeq I ↔
      (∀ n : ℕ, x n ∈ I) ∧ (∀ a : I, ∃ n : ℕ, x n = a.1) ∧
        (∀ m n : ℕ, m ≠ n → x m ≠ x n) ∧ (∀ m n : ℕ, x m < x n → m < n) := by
  constructor
  · rintro ⟨ψ, rfl⟩
    refine ⟨ψ.val_mem, fun a ↦ ⟨ψ.toEquiv.symm a, by simp [IdealNumbering.val_def]⟩,
      fun m n hne ↦ ψ.val_injective.ne hne, fun m n hlt ↦ ?_⟩
    simpa using ψ.strictMono_symm (show ψ m < ψ n by simpa [IdealNumbering.val_def] using hlt)
  · rintro ⟨hmem, hsurj, hinj, hmono⟩
    let e : ℕ ≃ I := Equiv.ofBijective (fun n ↦ ⟨x n, hmem n⟩)
      ⟨fun m n heq ↦ by_contra fun hne ↦ hinj m n hne (congrArg Subtype.val heq),
        fun a ↦ let ⟨n, hn⟩ := hsurj a; ⟨n, Subtype.ext hn⟩⟩
    refine ⟨⟨e, fun a b hab ↦ ?_⟩, funext fun n ↦ by rw [IdealNumbering.val_def]; rfl⟩
    have ha : x (e.symm a) = a.1 := congrArg Subtype.val (e.apply_symm_apply a)
    have hb : x (e.symm b) = b.1 := congrArg Subtype.val (e.apply_symm_apply b)
    exact hmono (e.symm a) (e.symm b) (ha ▸ hb ▸ hab)

/-- On a countable poset with measurable singletons, `IdealNumberingSeq I` is measurable. -/
theorem measurableSet_idealNumberingSeq {P : Type*} [PartialOrder P] [MeasurableSpace P]
    [Countable P] [MeasurableSingletonClass P] (I : LowerSet P) :
    MeasurableSet (IdealNumberingSeq I) := by
  have heq_pair : ∀ m n : ℕ, MeasurableSet { x : ℕ → P | x m = x n } := fun m n ↦ by
    rw [show { x : ℕ → P | x m = x n } =
      ⋃ a : P, ((fun x : ℕ → P ↦ x m) ⁻¹' {a}) ∩ ((fun x : ℕ → P ↦ x n) ⁻¹' {a}) by
      ext x; simp [eq_comm]]
    exact MeasurableSet.iUnion fun a ↦ ((measurable_pi_apply m) (measurableSet_singleton a)).inter
      ((measurable_pi_apply n) (measurableSet_singleton a))
  have hlt_pair : ∀ m n : ℕ, MeasurableSet { x : ℕ → P | x m < x n } := fun m n ↦ by
    rw [show { x : ℕ → P | x m < x n } = ⋃ p : { p : P × P // p.1 < p.2 },
      ((fun x : ℕ → P ↦ x m) ⁻¹' {p.1.1}) ∩ ((fun x : ℕ → P ↦ x n) ⁻¹' {p.1.2}) by
      ext x; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_preimage,
        Set.mem_singleton_iff, Subtype.exists, Prod.exists]
      exact ⟨fun h ↦ ⟨x m, x n, h, rfl, rfl⟩, fun ⟨a, b, hab, ha, hb⟩ ↦ ha ▸ hb ▸ hab⟩]
    exact MeasurableSet.iUnion fun p ↦
      ((measurable_pi_apply m) (measurableSet_singleton p.1.1)).inter
        ((measurable_pi_apply n) (measurableSet_singleton p.1.2))
  have h1 : MeasurableSet (⋂ n : ℕ, (fun x : ℕ → P ↦ x n) ⁻¹' (I : Set P)) :=
    MeasurableSet.iInter fun n ↦
      (measurable_pi_apply n) (Set.to_countable (I : Set P)).measurableSet
  have h2 : MeasurableSet (⋂ a : I, ⋃ n : ℕ, (fun x : ℕ → P ↦ x n) ⁻¹' {a.1}) :=
    MeasurableSet.iInter fun a ↦ MeasurableSet.iUnion fun n ↦
      (measurable_pi_apply n) (measurableSet_singleton a.1)
  have h3 : MeasurableSet (⋂ m : ℕ, ⋂ n : ℕ, ⋂ (_ : m ≠ n), { x : ℕ → P | x m = x n }ᶜ) :=
    MeasurableSet.iInter fun m ↦ MeasurableSet.iInter fun n ↦
      MeasurableSet.iInter fun _ ↦ (heq_pair m n).compl
  have h4 : MeasurableSet (⋂ m : ℕ, ⋂ n : ℕ, ⋂ (_ : ¬ m < n), { x : ℕ → P | x m < x n }ᶜ) :=
    MeasurableSet.iInter fun m ↦ MeasurableSet.iInter fun n ↦
      MeasurableSet.iInter fun _ ↦ (hlt_pair m n).compl
  have hchar : IdealNumberingSeq I =
      (⋂ n : ℕ, (fun x : ℕ → P ↦ x n) ⁻¹' (I : Set P)) ∩
        (⋂ a : I, ⋃ n : ℕ, (fun x : ℕ → P ↦ x n) ⁻¹' {a.1}) ∩
          (⋂ m : ℕ, ⋂ n : ℕ, ⋂ (_ : m ≠ n), { x : ℕ → P | x m = x n }ᶜ) ∩
            (⋂ m : ℕ, ⋂ n : ℕ, ⋂ (_ : ¬ m < n), { x : ℕ → P | x m < x n }ᶜ) := by
    ext x
    simp only [mem_idealNumberingSeq_iff, Set.mem_inter_iff, Set.mem_iInter, Set.mem_iUnion,
      Set.mem_preimage, Set.mem_singleton_iff, Set.mem_compl_iff, Set.mem_ofPred_eq,
      SetLike.mem_coe]
    exact ⟨fun ⟨h1', h2', h3', h4'⟩ ↦ ⟨⟨⟨h1', h2'⟩, fun m n hne h ↦ h3' m n hne h⟩,
      fun m n hmn hlt ↦ hmn (h4' m n hlt)⟩, fun ⟨⟨⟨h1', h2'⟩, h3'⟩, h4'⟩ ↦
      ⟨h1', h2', fun m n hne h ↦ h3' m n hne h, fun m n hlt ↦ by_contra fun hmn ↦ h4' m n hmn hlt⟩⟩
  rw [hchar]; exact ((h1.inter h2).inter h3).inter h4

/-- A measure `μ` on `ℕ → P` is central on the numberings of a lower set `I`. -/
def IsIdealCentral {P : Type*} [PartialOrder P] [MeasurableSpace P] (I : LowerSet P)
    (μ : Measure (ℕ → P)) : Prop := IsSetCentral (IdealNumberingSeq I) μ

/-- Unfolding characterization of `IsIdealCentral`. -/
theorem isIdealCentral_iff {P : Type*} [PartialOrder P] [MeasurableSpace P] (I : LowerSet P)
    (μ : Measure (ℕ → P)) : IsIdealCentral I μ ↔ IsSetCentral (IdealNumberingSeq I) μ := Iff.rfl

/-- Number of indices `k < n` where the sequence `x` lands in `l : Set P`. -/
def chainPrefixCount {P : Type*} (x : ℕ → P) (n : ℕ) (l : Set P) : ℕ :=
  let _ := Classical.decPred (· ∈ l)
  ((Finset.range n).filter fun k ↦ x k ∈ l).card

/-- Definitional unfolding of `chainPrefixCount` with an explicit `DecidablePred` instance. -/
theorem chainPrefixCount_def {P : Type*} (x : ℕ → P) (n : ℕ) (l : Set P)
    [DecidablePred (· ∈ l)] :
    chainPrefixCount x n l = ((Finset.range n).filter fun k ↦ x k ∈ l).card := by
  simp only [chainPrefixCount]; congr!

/-- On a singleton `{a}`, `chainPrefixCount` reduces to `prefixCount`. -/
@[simp, grind =]
theorem chainPrefixCount_singleton {P : Type*} (x : ℕ → P) (n : ℕ) (a : P) :
    chainPrefixCount x n {a} = prefixCount x n a := by
  classical
  rw [chainPrefixCount_def, prefixCount_def]; congr 1

/-- The chain prefix count up to `n` is bounded above by `n`. -/
@[simp]
theorem chainPrefixCount_le {P : Type*} (x : ℕ → P) (n : ℕ) (l : Set P) :
    chainPrefixCount x n l ≤ n := by
  classical
  simpa [chainPrefixCount] using
    (Finset.card_filter_le (Finset.range n) fun k ↦ x k ∈ l).trans_eq (Finset.card_range n)

/-- A sequence `x : ℕ → P` has frequency `r : ℝ` along `l : Set P`. -/
def HasChainFreq {P : Type*} (x : ℕ → P) (l : Set P) (r : ℝ) : Prop :=
  Tendsto (fun n : ℕ ↦ (chainPrefixCount x n l : ℝ) / n) atTop (𝓝 r)

/-- Unfolding characterization of `HasChainFreq`. -/
@[simp, grind =]
theorem hasChainFreq_iff {P : Type*} (x : ℕ → P) (l : Set P) (r : ℝ) :
    HasChainFreq x l r ↔
      Tendsto (fun n : ℕ ↦ (chainPrefixCount x n l : ℝ) / n) atTop (𝓝 r) := Iff.rfl

/-- A measure `μ` on `ℕ → P` has chain spectrum `Λ : ι → ℝ` along `l : ι → Set P`. -/
def HasChainSpectrum {P ι : Type*} [MeasurableSpace P] (μ : Measure (ℕ → P))
    (l : ι → Set P) (Λ : ι → ℝ) : Prop :=
  ∀ i : ι, ∀ᵐ x ∂μ, HasChainFreq x (l i) (Λ i)

/-- Definitional characterization of `HasChainSpectrum` in terms of `HasChainFreq`. -/
theorem hasChainSpectrum_def {P ι : Type*} [MeasurableSpace P] (μ : Measure (ℕ → P))
    (l : ι → Set P) (Λ : ι → ℝ) :
    HasChainSpectrum μ l Λ ↔ ∀ i : ι, ∀ᵐ x ∂μ, HasChainFreq x (l i) (Λ i) := Iff.rfl

/-- Unfolding characterization of `HasChainSpectrum`. -/
@[simp, grind =]
theorem hasChainSpectrum_iff {P ι : Type*} [MeasurableSpace P] (μ : Measure (ℕ → P))
    (l : ι → Set P) (Λ : ι → ℝ) :
    HasChainSpectrum μ l Λ ↔
      ∀ i : ι, ∀ᵐ x ∂μ,
        Tendsto (fun n : ℕ ↦ (chainPrefixCount x n (l i) : ℝ) / n) atTop (𝓝 (Λ i)) := Iff.rfl

/-- Conditioning on a measurable event of positive finite measure preserves `HasChainSpectrum`. -/
theorem hasChainSpectrum_cond {P ι : Type*} [MeasurableSpace P] {μ : Measure (ℕ → P)}
    {l : ι → Set P} {Λ : ι → ℝ} (hμ : HasChainSpectrum μ l Λ) {S : Set (ℕ → P)}
    (hS : MeasurableSet S) (_hS₀ : 0 < μ S) (_hS_top : μ S ≠ ⊤) :
    HasChainSpectrum (μ[|S]) l Λ := fun i ↦ by
  rw [ae_iff, cond_apply hS, measure_mono_null Set.inter_subset_right (ae_iff.mp (hμ i)), mul_zero]

/-- A spectrum `Λ : ι → ℝ` is nondegenerate if all frequencies `Λ i` are pairwise distinct. -/
def IsNondegenerateSpectrum {ι : Type*} (Λ : ι → ℝ) : Prop := Function.Injective Λ

/-- Unfolding characterization of `IsNondegenerateSpectrum`. -/
@[simp, grind =]
theorem isNondegenerateSpectrum_iff {ι : Type*} (Λ : ι → ℝ) :
    IsNondegenerateSpectrum Λ ↔ Function.Injective Λ := Iff.rfl

end IdealCentralAndSpectrum

end Papers.arxiv_2210_08543
