module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Novi H. Bong, Joshua Carlson, Bryan Curtis,
Ruth Haas, and Leslie Hogben, "Isomorphisms and properties of TAR reconfiguration graphs for
zero forcing and other X-set parameters", arXiv:2205.09668 (v1),
https://arxiv.org/abs/2205.09668v1. Original paper copyright (c) 2022 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md.
-/

public import Papers.arxiv_2205_09668.Families
public import Papers.arxiv_2205_09668.UniversalTar

import Mathlib.Tactic.Ring
import TauCeti.Combinatorics.SimpleGraph.CycleGraph

/-!
# Concrete TAR Graph Classifications and Zero Forcing Polynomial Counterexample (`arXiv:2205.09668`)

This module formalizes the concrete TAR reconfiguration graph classifications, exact connectivity
threshold evaluations, and non-uniqueness / polynomial counterexamples established by Bong,
Carlson, Curtis, Haas, and Hogben in *Isomorphisms and properties of TAR reconfiguration graphs for
zero forcing and other $X$-set parameters* (`arXiv:2205.09668v1`):

1. **Complete graphs $K_n$ (Section 1.2, Proposition 1.4)**:
   - Zero forcing set characterization (`n - 1 ≤ S.ncard`), explicit isomorphism
     $\mathscr{Z}^{\mathrm{TAR}}(K_n) \cong K_{1,n}$ (`ztarCompleteGraphIso`), and
     $Z(K_n) = \overline{Z}(K_n) = n - 1$, $\underline{z_0}(K_n) = z_0(K_n) = n$ for $n \ge 2$.
2. **Star graphs $K_{1,r}$ (Section 1.2, Proposition 1.5)**:
   - Explicit isomorphism $\mathscr{Z}^{\mathrm{TAR}}(K_{1,r}) \cong K_{1,r} \mathbin{\square} K_2$
     (`ztarStarGraphIso`) via the $T_1 / T_2$ partition, minimal zero forcing set classification,
     and $Z(K_{1,r}) = \overline{Z}(K_{1,r}) = r - 1$,
     $\underline{z_0}(K_{1,r}) = z_0(K_{1,r}) = r$ for $r \ge 2$.
3. **Cycle graphs $C_n$ (Section 1.2, Remark 1.6)**:
   - Minimal zero forcing sets $\{i, i + 1\}$, $Z(C_n) = \overline{Z}(C_n) = 2$, connectedness of
     $\mathscr{Z}_3^{\mathrm{TAR}}(C_n)$, and $\underline{z_0}(C_n) = z_0(C_n) = 3$ for $n \ge 3$.
4. **Path graphs $P_n$ (Section 3, Example 3.3)**:
   - Minimal zero forcing set classification, isolated size-$2$ minimal zero forcing set $\{1, 2\}$,
     $Z(P_n) = 1$, $\overline{Z}(P_n) = 2$, disconnectedness of $\mathscr{Z}_2^{\mathrm{TAR}}(P_n)$,
     connectedness of $\mathscr{Z}_3^{\mathrm{TAR}}(P_n)$, and
     $\underline{z_0}(P_n) = z_0(P_n) = 3$ for $n \ge 4$.
5. **Zero forcing polynomial counterexample (Section 2.3, Example 2.28 & Figure 2.3)**:
   - Six-vertex connected isolate-free graphs `zfPolyCounterexampleG` and `zfPolyCounterexampleH`
     sharing $Z(G; x) = Z(H; x) = x^6 + 6 x^5 + 13 x^4 + 8 x^3$ while
     $\overline{Z}(G) = 3 \ne 4 = \overline{Z}(H)$ and
     $\mathscr{Z}^{\mathrm{TAR}}(G) \not\cong \mathscr{Z}^{\mathrm{TAR}}(H)$.
6. **Chorded cycles $C_n + uv$ (Section 2.4, Proposition 2.30)**:
   - Non-isomorphism $C_n \not\cong C_n + uv$ paired with the identity-carrier TAR isomorphism
     `ztarCycleGraphAddEdgeIso` ($\mathscr{Z}^{\mathrm{TAR}}(C_n) \cong
     \mathscr{Z}^{\mathrm{TAR}}(C_n + uv)$) for $n \ge 4$.

All proofs hold under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2205_09668

open SimpleGraph

/-! ### 1. Proposition 1.4: Complete Graphs $K_n$ -/

section CompleteGraph

private lemma nontrivial_fin_of_two_le {n : ℕ} (hn : 2 ≤ n) : Nontrivial (Fin n) :=
  ⟨⟨⟨0, by omega⟩, ⟨1, by omega⟩, fun h ↦ by have := congrArg Fin.val h; simp at this⟩⟩

/-- For `2 ≤ n`, no vertex of `completeGraph (Fin n)` is isolated. -/
theorem not_isIsolated_completeGraph {n : ℕ} (hn : 2 ≤ n) (v : Fin n) :
    ¬ (completeGraph (Fin n)).IsIsolated v := by
  have := nontrivial_fin_of_two_le hn
  obtain ⟨w, hw⟩ := exists_ne v
  exact fun h ↦ h w hw.symm

/-- On `completeGraph (Fin n)` (`2 ≤ n`), a subset `S` is a zero forcing set iff
`n - 1 ≤ S.ncard`. -/
theorem isZeroForcingSet_completeGraph_iff {n : ℕ} (hn : 2 ≤ n) {S : Set (Fin n)} :
    (completeGraph (Fin n)).IsZeroForcingSet S ↔ n - 1 ≤ S.ncard := by
  have := nontrivial_fin_of_two_le hn
  refine ⟨fun hS ↦ ?_, fun hle ↦ ?_⟩
  · have h := (completeGraph (Fin n)).zeroForcingNumber_le_of_isZeroForcingSet hS
    rwa [completeGraph_eq_top, zeroForcingNumber_top, Nat.card_fin] at h
  · have hsum : S.ncard + Sᶜ.ncard = n := by
      simpa [Nat.card_fin] using Set.ncard_add_ncard_compl S
    rcases (by omega : S.ncard = n - 1 ∨ S.ncard = n) with h1 | h2
    · exact zeroForcingParam.isXSet_of_ncard_eq_sub_one (not_isIsolated_completeGraph hn)
        (by simpa [Nat.card_fin] using h1)
    · have hcompl : Sᶜ = ∅ := (Set.ncard_eq_zero (Set.toFinite _)).mp (by omega)
      have huniv : S = Set.univ := compl_injective (hcompl.trans Set.compl_univ.symm)
      exact huniv ▸ (completeGraph (Fin n)).isZeroForcingSet_univ

private def completeTarFun {n : ℕ} (hn : 2 ≤ n) :
    Option (Fin n) → {S : Set (Fin n) // (completeGraph (Fin n)).IsZeroForcingSet S}
  | none => ⟨Set.univ, (completeGraph (Fin n)).isZeroForcingSet_univ⟩
  | some i => ⟨{i}ᶜ, isZeroForcingSet_compl_singleton_of_not_isIsolated
      (not_isIsolated_completeGraph hn i)⟩

private lemma bijective_completeTarFun {n : ℕ} (hn : 2 ≤ n) :
    Function.Bijective (completeTarFun hn) := by
  refine ⟨fun x y h ↦ ?_, fun S ↦ ?_⟩
  · cases x with
    | none =>
      cases y with
      | none => rfl
      | some j =>
        have hj : j ∈ (completeTarFun hn none).1 := Set.mem_univ j
        rw [h] at hj
        exact (hj rfl).elim
    | some i =>
      cases y with
      | none =>
        have hi : i ∈ (completeTarFun hn none).1 := Set.mem_univ i
        rw [← h] at hi
        exact (hi rfl).elim
      | some j =>
        have hc : ({i} : Set (Fin n)) = {j} := compl_injective (congrArg Subtype.val h)
        exact congrArg some (Set.singleton_eq_singleton_iff.mp hc)
  · have hle := (isZeroForcingSet_completeGraph_iff hn).mp S.2
    have hsum : S.1.ncard + S.1ᶜ.ncard = n := by
      simpa [Nat.card_fin] using Set.ncard_add_ncard_compl S.1
    rcases (by omega : S.1ᶜ.ncard = 0 ∨ S.1ᶜ.ncard = 1) with h0 | h1
    · have hc : S.1ᶜ = ∅ := (Set.ncard_eq_zero (Set.toFinite _)).mp h0
      exact ⟨none, Subtype.ext (compl_injective (hc.trans Set.compl_univ.symm)).symm⟩
    · obtain ⟨i, hi⟩ := Set.ncard_eq_one.mp h1
      refine ⟨some i, Subtype.ext ?_⟩
      rw [← compl_compl S.1, hi]
      rfl

private noncomputable def starCompleteTarIso {n : ℕ} (hn : 2 ≤ n) :
    starGraph (none : Option (Fin n)) ≃g ztar (completeGraph (Fin n)) where
  toEquiv := Equiv.ofBijective (completeTarFun hn) (bijective_completeTarFun hn)
  map_rel_iff' {x y} := by
    change (ztar (completeGraph (Fin n))).Adj (completeTarFun hn x) (completeTarFun hn y) ↔
      (starGraph none).Adj x y
    rw [ztar_adj]
    cases x with
    | none =>
      cases y with
      | none => simp [completeTarFun]
      | some j =>
        have hsd : symmDiff (Set.univ : Set (Fin n)) ({j}ᶜ : Set (Fin n)) = {j} := by
          ext z; by_cases hzj : z = j <;> simp [Set.mem_symmDiff, hzj]
        simp [completeTarFun, hsd, starGraph_adj]
    | some i =>
      cases y with
      | none =>
        have hsd : symmDiff ({i}ᶜ : Set (Fin n)) (Set.univ : Set (Fin n)) = {i} := by
          ext z; by_cases hzi : z = i <;> simp [Set.mem_symmDiff, hzi]
        simp [completeTarFun, hsd, starGraph_adj]
      | some j =>
        have hnot : ¬ (starGraph (none : Option (Fin n))).Adj (some i) (some j) := by
          simp [starGraph_adj]
        rw [iff_false_right hnot]
        rcases eq_or_ne i j with rfl | hij
        · simp [completeTarFun]
        · have hsd : symmDiff ({i}ᶜ : Set (Fin n)) ({j}ᶜ : Set (Fin n)) = {i, j} := by
            ext z
            by_cases hzi : z = i <;> by_cases hzj : z = j <;>
              simp [Set.mem_symmDiff, hzi, hzj, hij, hij.symm]
          simp [completeTarFun, hsd, Set.encard_pair hij]

/-- **Proposition 1.4** (`\label{Kn}`, `main.tex:235–236`):
for `2 ≤ n`, $\mathscr{Z}^{\mathrm{TAR}}(K_n) \cong K_{1,n}$, sending `Set.univ` to `none` and
each `{i}ᶜ` to `some i`. -/
noncomputable def ztarCompleteGraphIso {n : ℕ} (hn : 2 ≤ n) :
    ztar (completeGraph (Fin n)) ≃g starGraph (none : Option (Fin n)) :=
  (starCompleteTarIso hn).symm

@[simp]
lemma ztarCompleteGraphIso_univ {n : ℕ} (hn : 2 ≤ n) :
    ztarCompleteGraphIso hn ⟨Set.univ, (completeGraph (Fin n)).isZeroForcingSet_univ⟩ = none :=
  (starCompleteTarIso hn).symm_apply_apply none

@[simp]
lemma ztarCompleteGraphIso_compl_singleton {n : ℕ} (hn : 2 ≤ n) (i : Fin n) (hi) :
    ztarCompleteGraphIso hn ⟨{i}ᶜ, hi⟩ = some i :=
  (starCompleteTarIso hn).symm_apply_apply (some i)

/-- **Proposition 1.4** (`\label{Kn}`, `main.tex:236`): $Z(K_n) = n - 1$ for `2 ≤ n`. -/
theorem zeroForcingNumber_completeGraph_fin {n : ℕ} (hn : 2 ≤ n) :
    (completeGraph (Fin n)).zeroForcingNumber = n - 1 := by
  have := nontrivial_fin_of_two_le hn
  rw [completeGraph_eq_top, zeroForcingNumber_top, Nat.card_fin]

/-- **Proposition 1.4** (`\label{Kn}`, `main.tex:236`): $\overline{Z}(K_n) = n - 1$ for `2 ≤ n`. -/
theorem upperZeroForcingNumber_completeGraph_fin {n : ℕ} (hn : 2 ≤ n) :
    (completeGraph (Fin n)).upperZeroForcingNumber = n - 1 := by
  have := nontrivial_fin_of_two_le hn
  rw [completeGraph_eq_top, upperZeroForcingNumber_top, Nat.card_fin]

/-- **Proposition 1.4** (`\label{Kn}`, `main.tex:236`):
$\underline{z_0}(K_n) = n$ and $z_0(K_n) = n$ for `2 ≤ n`. -/
theorem zConnNumbers_completeGraph_fin {n : ℕ} (hn : 2 ≤ n) :
    lowerZConnNumber (completeGraph (Fin n)) = n ∧ zConnNumber (completeGraph (Fin n)) = n := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  set G := completeGraph (Fin n)
  have hlo : n - 1 ≤ lowerZConnNumber G := by
    have h := zeroForcingParam.xNumber_le_lowerXConnNumber G
    rwa [zeroForcingParam_xNumber, zeroForcingNumber_completeGraph_fin hn,
      ← lowerZConnNumber_def] at h
  have hne : lowerZConnNumber G ≠ n - 1 := by
    intro heq
    have hconn : (zeroForcingParam.xtarLe G (zeroForcingParam.upperXNumber G)).Connected := by
      rw [zeroForcingParam_upperXNumber, upperZeroForcingNumber_completeGraph_fin hn, ← heq,
        lowerZConnNumber_def]
      exact zeroForcingParam.connected_xtarLe_lowerXConnNumber G
    exact zeroForcingParam.not_connected_xtarLe_upperXNumber (not_isIsolated_completeGraph hn) hconn
  have hle₁ : lowerZConnNumber G ≤ zConnNumber G :=
    zeroForcingParam.lowerXConnNumber_le_xConnNumber G
  have hle₂ : zConnNumber G ≤ n := by
    have h := zeroForcingParam.xConnNumber_le_natCard G
    rwa [Nat.card_fin, ← zConnNumber_def] at h
  omega

theorem lowerZConnNumber_completeGraph_fin {n : ℕ} (hn : 2 ≤ n) :
    lowerZConnNumber (completeGraph (Fin n)) = n :=
  (zConnNumbers_completeGraph_fin hn).1

theorem zConnNumber_completeGraph_fin {n : ℕ} (hn : 2 ≤ n) :
    zConnNumber (completeGraph (Fin n)) = n :=
  (zConnNumbers_completeGraph_fin hn).2

end CompleteGraph

/-! ### 2. Proposition 1.5: Star Graphs $K_{1,r}$ -/

section StarGraph

private def starTarSet {r : ℕ} (x : Option (Fin r)) (b : Fin 2) : Set (Option (Fin r)) :=
  {z : Option (Fin r) | match z with
    | none => b = 0
    | some k => x ≠ some k}

private lemma isZeroForcingSet_starTarSet {r : ℕ} (hr : 2 ≤ r) (x : Option (Fin r)) (b : Fin 2) :
    (starGraph (none : Option (Fin r))).IsZeroForcingSet (starTarSet x b) := by
  rw [isZeroForcingSet_starGraph_none_iff hr]
  cases x with
  | none =>
    have hpre : Option.some ⁻¹' starTarSet (none : Option (Fin r)) b = Set.univ := by
      ext k; simp [starTarSet]
    rw [hpre, Set.ncard_univ, Nat.card_fin]
    omega
  | some i =>
    have hpre : Option.some ⁻¹' starTarSet (some i) b = ({i}ᶜ : Set (Fin r)) := by
      ext k; simp [starTarSet, eq_comm]
    have hsum : ({i} : Set (Fin r)).ncard + ({i}ᶜ : Set (Fin r)).ncard = r := by
      simpa [Nat.card_fin] using Set.ncard_add_ncard_compl ({i} : Set (Fin r))
    rw [Set.ncard_singleton] at hsum
    rw [hpre]
    omega

private lemma eq_of_forall_ne_some_iff {r : ℕ} {x₁ x₂ : Option (Fin r)}
    (h : ∀ k : Fin r, x₁ ≠ some k ↔ x₂ ≠ some k) : x₁ = x₂ := by
  cases x₁ with
  | none =>
    cases x₂ with
    | none => rfl
    | some j => exact ((h j).mp (Option.some_ne_none j).symm rfl).elim
  | some i =>
    cases x₂ with
    | none => exact ((h i).mpr (Option.some_ne_none i).symm rfl).elim
    | some j =>
      by_contra hij
      exact (h j).mp hij rfl

private def starBoxTarFun {r : ℕ} (hr : 2 ≤ r) :
    Option (Fin r) × Fin 2 →
      {S : Set (Option (Fin r)) // (starGraph (none : Option (Fin r))).IsZeroForcingSet S} :=
  fun p ↦ ⟨starTarSet p.1 p.2, isZeroForcingSet_starTarSet hr p.1 p.2⟩

private lemma bijective_starBoxTarFun {r : ℕ} (hr : 2 ≤ r) :
    Function.Bijective (starBoxTarFun hr) := by
  refine ⟨fun ⟨x₁, b₁⟩ ⟨x₂, b₂⟩ h ↦ ?_, fun S ↦ ?_⟩
  · have hval := Set.ext_iff.mp (congrArg Subtype.val h)
    have hb0 : (b₁ = 0) ↔ (b₂ = 0) := by simpa [starBoxTarFun, starTarSet] using hval none
    have hb : b₁ = b₂ := by fin_cases b₁ <;> fin_cases b₂ <;> simp_all
    have hx : x₁ = x₂ := eq_of_forall_ne_some_iff fun k ↦ by
      simpa [starBoxTarFun, starTarSet] using hval (some k)
    exact Prod.ext hx hb
  · classical
    let b : Fin 2 := if none ∈ S.1 then 0 else 1
    have hb_iff : (b = 0) ↔ none ∈ S.1 := by by_cases hn : none ∈ S.1 <;> simp [b, hn]
    set A : Set (Fin r) := Option.some ⁻¹' S.1
    have hle : r - 1 ≤ A.ncard := (isZeroForcingSet_starGraph_none_iff hr).mp S.2
    have hsum : A.ncard + Aᶜ.ncard = r := by
      simpa [Nat.card_fin] using Set.ncard_add_ncard_compl A
    rcases (by omega : Aᶜ.ncard = 0 ∨ Aᶜ.ncard = 1) with h0 | h1
    · have hc : Aᶜ = ∅ := (Set.ncard_eq_zero (Set.toFinite _)).mp h0
      have hA : A = Set.univ := compl_injective (hc.trans Set.compl_univ.symm)
      refine ⟨(none, b), Subtype.ext (Set.ext fun z ↦ ?_)⟩
      cases z with
      | none => exact hb_iff
      | some k =>
        have hk : k ∈ A := hA ▸ Set.mem_univ k
        have hkS : some k ∈ S.1 := hk
        simp [starBoxTarFun, starTarSet, hkS]
    · obtain ⟨i, hi⟩ := Set.ncard_eq_one.mp h1
      refine ⟨(some i, b), Subtype.ext (Set.ext fun z ↦ ?_)⟩
      cases z with
      | none => exact hb_iff
      | some k =>
        have hk : k ∉ A ↔ k = i := Set.ext_iff.mp hi k
        dsimp [starBoxTarFun, starTarSet, A] at hk ⊢
        by_cases hik : i = k <;> simp_all [eq_comm]

private noncomputable def starBoxTarIso {r : ℕ} (hr : 2 ≤ r) :
    starGraph (none : Option (Fin r)) □ completeGraph (Fin 2) ≃g
      ztar (starGraph (none : Option (Fin r))) where
  toEquiv := Equiv.ofBijective (starBoxTarFun hr) (bijective_starBoxTarFun hr)
  map_rel_iff' {p₁ p₂} := by
    rcases p₁ with ⟨x₁, b₁⟩
    rcases p₂ with ⟨x₂, b₂⟩
    change (ztar (starGraph none)).Adj (starBoxTarFun hr (x₁, b₁))
      (starBoxTarFun hr (x₂, b₂)) ↔
      (starGraph none □ completeGraph (Fin 2)).Adj (x₁, b₁) (x₂, b₂)
    rw [ztar_adj]
    change (symmDiff (starTarSet x₁ b₁) (starTarSet x₂ b₂)).encard = 1 ↔ _
    rw [Set.encard_eq_one, boxProd_adj]
    dsimp only
    refine ⟨fun ⟨z₀, hz₀⟩ ↦ ?_, ?_⟩
    · cases z₀ with
      | none =>
        have hmem : none ∈ symmDiff (starTarSet x₁ b₁) (starTarSet x₂ b₂) :=
          hz₀ ▸ Set.mem_singleton none
        have hb : b₁ ≠ b₂ := by
          rcases Set.mem_symmDiff.mp hmem with ⟨h1, h2⟩ | ⟨h2, h1⟩ <;>
            · simp only [starTarSet, Set.mem_ofPred_eq] at h1 h2; omega
        have hx : x₁ = x₂ := eq_of_forall_ne_some_iff fun k ↦ by
          have hk : some k ∉ symmDiff (starTarSet x₁ b₁) (starTarSet x₂ b₂) := by
            rw [hz₀]; simp
          simp only [Set.mem_symmDiff, starTarSet, Set.mem_ofPred_eq, not_or, not_and,
            Classical.not_not] at hk
          exact ⟨hk.1, hk.2⟩
        exact Or.inr ⟨hb, hx⟩
      | some k₀ =>
        have hnmem : none ∉ symmDiff (starTarSet x₁ b₁) (starTarSet x₂ b₂) := by
          rw [hz₀]; simp
        have hb0 : (b₁ = 0) ↔ (b₂ = 0) := by
          simp only [Set.mem_symmDiff, starTarSet, Set.mem_ofPred_eq, not_or, not_and,
            Classical.not_not] at hnmem
          exact ⟨hnmem.1, hnmem.2⟩
        have hb : b₁ = b₂ := by fin_cases b₁ <;> fin_cases b₂ <;> simp_all
        have hk₀ : some k₀ ∈ symmDiff (starTarSet x₁ b₁) (starTarSet x₂ b₂) :=
          hz₀ ▸ Set.mem_singleton (some k₀)
        have hother : ∀ k : Fin r, k ≠ k₀ → (x₁ = some k ↔ x₂ = some k) := fun k hne ↦ by
          have hk : some k ∉ symmDiff (starTarSet x₁ b₁) (starTarSet x₂ b₂) := by
            rw [hz₀]; simp [hne]
          simp only [Set.mem_symmDiff, starTarSet, Set.mem_ofPred_eq, not_or, not_and,
            Classical.not_not] at hk
          exact not_iff_not.mp ⟨hk.1, hk.2⟩
        refine Or.inl ⟨?_, hb⟩
        rcases Set.mem_symmDiff.mp hk₀ with ⟨h1, h2⟩ | ⟨h2, h1⟩
        · simp only [starTarSet, Set.mem_ofPred_eq, Classical.not_not] at h1 h2
          have hx₁ : x₁ = none := by
            cases x₁ with
            | none => rfl
            | some k =>
              have hne : k ≠ k₀ := fun heq ↦ h1 (congrArg some heq)
              exact (hne (Option.some_inj.mp (((hother k hne).mp rfl).symm.trans h2))).elim
          rw [hx₁, h2]
          exact starGraph_center_adj (Option.some_ne_none k₀).symm
        · simp only [starTarSet, Set.mem_ofPred_eq, Classical.not_not] at h1 h2
          have hx₂ : x₂ = none := by
            cases x₂ with
            | none => rfl
            | some k =>
              have hne : k ≠ k₀ := fun heq ↦ h2 (congrArg some heq)
              exact (hne (Option.some_inj.mp (((hother k hne).mpr rfl).symm.trans h1))).elim
          rw [h1, hx₂]
          exact starGraph_center_adj' (Option.some_ne_none k₀).symm
    · rintro (⟨hadj, rfl⟩ | ⟨hb, rfl⟩)
      · rcases (starGraph_adj.mp hadj).2 with h1 | h2
        · subst h1
          cases x₂ with
          | none => exact ((starGraph none).loopless.irrefl none hadj).elim
          | some j =>
            refine ⟨some j, Set.ext fun z ↦ ?_⟩
            cases z with
            | none => simp [Set.mem_symmDiff, starTarSet]
            | some k =>
              by_cases hkj : k = j <;> simp [Set.mem_symmDiff, starTarSet, hkj, eq_comm]
        · subst h2
          cases x₁ with
          | none => exact ((starGraph none).loopless.irrefl none hadj).elim
          | some i =>
            refine ⟨some i, Set.ext fun z ↦ ?_⟩
            cases z with
            | none => simp [Set.mem_symmDiff, starTarSet]
            | some k =>
              by_cases hki : k = i <;> simp [Set.mem_symmDiff, starTarSet, hki, eq_comm]
      · refine ⟨none, Set.ext fun z ↦ ?_⟩
        cases z with
        | none =>
          have hb' : b₁ ≠ b₂ := hb
          fin_cases b₁ <;> fin_cases b₂ <;> simp_all [Set.mem_symmDiff, starTarSet]
        | some k => simp [Set.mem_symmDiff, starTarSet]

/-- **Proposition 1.5** (`main.tex:276–289`):
for `2 ≤ r`, $\mathscr{Z}^{\mathrm{TAR}}(K_{1,r}) \cong K_{1,r} \mathbin{\square} K_2$. -/
noncomputable def ztarStarGraphIso {r : ℕ} (hr : 2 ≤ r) :
    ztar (starGraph (none : Option (Fin r))) ≃g
      starGraph (none : Option (Fin r)) □ completeGraph (Fin 2) :=
  (starBoxTarIso hr).symm

/-- Explicit underlying set of `(ztarStarGraphIso hr).symm (x, b)`. -/
theorem ztarStarGraphIso_symm_val {r : ℕ} (hr : 2 ≤ r) (x : Option (Fin r)) (b : Fin 2) :
    ((ztarStarGraphIso hr).symm (x, b)).1 =
      {z : Option (Fin r) | match z with | none => b = 0 | some k => x ≠ some k} := by
  change (Equiv.ofBijective (starBoxTarFun hr) (bijective_starBoxTarFun hr) (x, b)).1 = _
  rfl

/-- Toggling `{none}` via symmetric difference on `(ztarStarGraphIso hr).symm p` reverses the
second coordinate `Fin 2` in `K_{1,r} □ K_2` (`Example 2.7`). -/
theorem symmDiff_ztarStarGraphIso_symm_singleton_none {r : ℕ} (hr : 2 ≤ r)
    (p : Option (Fin r) × Fin 2) :
    symmDiff ((ztarStarGraphIso hr).symm p).1 {none} =
      ((ztarStarGraphIso hr).symm (p.1, Equiv.swap 0 1 p.2)).1 := by
  rcases p with ⟨x, b⟩
  rw [ztarStarGraphIso_symm_val, ztarStarGraphIso_symm_val]
  ext z
  cases z with
  | none =>
    fin_cases b <;> simp [Set.mem_symmDiff]
  | some k =>
    simp [Set.mem_symmDiff]

/-- **Proposition 1.5** (`main.tex:277`): $Z(K_{1,r}) = r - 1$ for `2 ≤ r`. -/
theorem zeroForcingNumber_starGraph_none {r : ℕ} (hr : 2 ≤ r) :
    (starGraph (none : Option (Fin r))).zeroForcingNumber = r - 1 := by
  have hcard : Nat.card (Option (Fin r)) = r + 1 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_option, Fintype.card_fin]
  rw [zeroForcingNumber_starGraph none (by omega), hcard]
  omega

/-- Minimal zero forcing sets of `starGraph (none : Option (Fin r))` (`2 ≤ r`) are precisely the
`(r - 1)`-leaf subsets `Option.some '' ({i}ᶜ)`. -/
theorem isMinimalZeroForcingSet_starGraph_none_iff {r : ℕ} (hr : 2 ≤ r)
    {S : Set (Option (Fin r))} :
    (starGraph (none : Option (Fin r))).IsMinimalZeroForcingSet S ↔
      ∃ i : Fin r, S = Option.some '' ({i}ᶜ : Set (Fin r)) := by
  have hleaf_min : ∀ i : Fin r,
      (starGraph (none : Option (Fin r))).IsMinimalZeroForcingSet
        (Option.some '' ({i}ᶜ : Set (Fin r))) := fun i ↦ by
    have hpre : Option.some ⁻¹' (Option.some '' ({i}ᶜ : Set (Fin r))) = ({i}ᶜ : Set (Fin r)) :=
      Set.preimage_image_eq _ (Option.some_injective _)
    have hsum : ({i} : Set (Fin r)).ncard + ({i}ᶜ : Set (Fin r)).ncard = r := by
      simpa [Nat.card_fin] using Set.ncard_add_ncard_compl ({i} : Set (Fin r))
    rw [Set.ncard_singleton] at hsum
    have hzf : (starGraph (none : Option (Fin r))).IsZeroForcingSet
        (Option.some '' ({i}ᶜ : Set (Fin r))) := by
      rw [isZeroForcingSet_starGraph_none_iff hr, hpre]; omega
    have hncard : (Option.some '' ({i}ᶜ : Set (Fin r))).ncard = r - 1 := by
      rw [Set.ncard_image_of_injective _ (Option.some_injective _)]; omega
    exact (isMinimumZeroForcingSet_iff_ncard_eq.mpr
      ⟨hzf, hncard.trans (zeroForcingNumber_starGraph_none hr).symm⟩).isMinimalZeroForcingSet
  refine ⟨fun hS ↦ ?_, fun ⟨i, hi⟩ ↦ hi ▸ hleaf_min i⟩
  have hle := (isZeroForcingSet_starGraph_none_iff hr).mp hS.1
  set A : Set (Fin r) := Option.some ⁻¹' S
  have hsum : A.ncard + Aᶜ.ncard = r := by
    simpa [Nat.card_fin] using Set.ncard_add_ncard_compl A
  obtain ⟨i, hi_sub⟩ : ∃ i : Fin r, ({i}ᶜ : Set (Fin r)) ⊆ A := by
    by_cases hne : Aᶜ.Nonempty
    · obtain ⟨i, hi⟩ := hne
      refine ⟨i, fun k hk ↦ by_contra fun hkA ↦ hk ?_⟩
      have hsub : ({i, k} : Set (Fin r)) ⊆ Aᶜ := Set.pair_subset hi hkA
      by_contra hik
      have h2 : 2 ≤ Aᶜ.ncard := by
        simpa [Set.ncard_pair (Ne.symm hik)] using Set.ncard_le_ncard hsub (Set.toFinite _)
      omega
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      have hA : A = Set.univ := compl_injective (hne.trans Set.compl_univ.symm)
      exact ⟨⟨0, by omega⟩, fun k _ ↦ hA ▸ Set.mem_univ k⟩
  have himg_sub : Option.some '' ({i}ᶜ : Set (Fin r)) ⊆ S := by
    rintro _ ⟨k, hk, rfl⟩
    exact hi_sub hk
  exact ⟨i, (himg_sub.eq_of_not_ssubset fun hss ↦ hS.2 _ hss (hleaf_min i).1).symm⟩

/-- **Proposition 1.5** (`main.tex:277`): $\overline{Z}(K_{1,r}) = r - 1$ for `2 ≤ r`. -/
theorem upperZeroForcingNumber_starGraph_none {r : ℕ} (hr : 2 ≤ r) :
    (starGraph (none : Option (Fin r))).upperZeroForcingNumber = r - 1 := by
  refine le_antisymm ((starGraph (none : Option (Fin r))).upperZeroForcingNumber_le_iff.mpr
    fun B hB ↦ ?_) ((zeroForcingNumber_starGraph_none hr).symm.trans_le
      (starGraph (none : Option (Fin r))).zeroForcingNumber_le_upperZeroForcingNumber)
  obtain ⟨i, rfl⟩ := (isMinimalZeroForcingSet_starGraph_none_iff hr).mp hB
  rw [Set.ncard_image_of_injective _ (Option.some_injective _)]
  have hsum : ({i} : Set (Fin r)).ncard + ({i}ᶜ : Set (Fin r)).ncard = r := by
    simpa [Nat.card_fin] using Set.ncard_add_ncard_compl ({i} : Set (Fin r))
  rw [Set.ncard_singleton] at hsum
  omega

/-- For `2 ≤ r`, `ztarLe (starGraph (none : Option (Fin r))) r` is connected. -/
theorem connected_ztarLe_starGraph_none {r : ℕ} (hr : 2 ≤ r) :
    (ztarLe (starGraph (none : Option (Fin r))) r).Connected := by
  set G := starGraph (none : Option (Fin r))
  let U₀ : {S : Set (Option (Fin r)) // G.IsZeroForcingSet S ∧ S.ncard ≤ r} :=
    ⟨Option.some '' Set.univ, by
      rw [isZeroForcingSet_starGraph_none_iff hr,
        Set.preimage_image_eq _ (Option.some_injective _), Set.ncard_univ, Nat.card_fin]
      omega, by
      rw [Set.ncard_image_of_injective _ (Option.some_injective _), Set.ncard_univ, Nat.card_fin]⟩
  have : Nonempty {S : Set (Option (Fin r)) // G.IsZeroForcingSet S ∧ S.ncard ≤ r} := ⟨U₀⟩
  have hreach : ∀ S : {A : Set (Option (Fin r)) // G.IsZeroForcingSet A ∧ A.ncard ≤ r},
      (ztarLe G r).Reachable S U₀ := fun S ↦ by
    obtain ⟨M, hMsub, hMmin⟩ := S.2.1.exists_subset_isMinimalZeroForcingSet
    obtain ⟨i, rfl⟩ := (isMinimalZeroForcingSet_starGraph_none_iff hr).mp hMmin
    let uM : {A : Set (Option (Fin r)) // G.IsZeroForcingSet A ∧ A.ncard ≤ r} :=
      ⟨Option.some '' ({i}ᶜ : Set (Fin r)), hMmin.1,
        (Set.ncard_le_ncard hMsub (Set.toFinite _)).trans S.2.2⟩
    have r₁ : (ztarLe G r).Reachable uM S := zeroForcingParam.reachable_xtarLe_of_subset hMsub
    have r₂ : (ztarLe G r).Reachable uM U₀ := zeroForcingParam.reachable_xtarLe_of_subset
      (Set.image_mono (Set.subset_univ _))
    exact r₁.symm.trans r₂
  exact ⟨fun S₁ S₂ ↦ (hreach S₁).trans (hreach S₂).symm⟩

/-- **Proposition 1.5** (`main.tex:277`):
$\underline{z_0}(K_{1,r}) = r$ and $z_0(K_{1,r}) = r$ for `2 ≤ r`. -/
theorem zConnNumbers_starGraph_none {r : ℕ} (hr : 2 ≤ r) :
    lowerZConnNumber (starGraph (none : Option (Fin r))) = r ∧
      zConnNumber (starGraph (none : Option (Fin r))) = r := by
  set G := starGraph (none : Option (Fin r))
  have hubar : G.upperZeroForcingNumber + 1 = r := by
    rw [upperZeroForcingNumber_starGraph_none hr]; omega
  have hconn_r : (ztarLe G (G.upperZeroForcingNumber + 1)).Connected := by
    rw [hubar]
    exact connected_ztarLe_starGraph_none hr
  have hz : zConnNumber G = r :=
    (zConnNumber_eq_upperZeroForcingNumber_add_one
      (not_isIsolated_starGraph_none (by omega)) hconn_r).trans hubar
  have hlo : r - 1 ≤ lowerZConnNumber G := by
    have h := zeroForcingParam.xNumber_le_lowerXConnNumber G
    rwa [zeroForcingParam_xNumber, zeroForcingNumber_starGraph_none hr,
      ← lowerZConnNumber_def] at h
  have hne : lowerZConnNumber G ≠ r - 1 := by
    intro heq
    have hconn : (zeroForcingParam.xtarLe G (zeroForcingParam.upperXNumber G)).Connected := by
      rw [zeroForcingParam_upperXNumber, upperZeroForcingNumber_starGraph_none hr, ← heq,
        lowerZConnNumber_def]
      exact zeroForcingParam.connected_xtarLe_lowerXConnNumber G
    exact zeroForcingParam.not_connected_xtarLe_upperXNumber
      (not_isIsolated_starGraph_none (by omega)) hconn
  have hle : lowerZConnNumber G ≤ zConnNumber G :=
    zeroForcingParam.lowerXConnNumber_le_xConnNumber G
  exact ⟨by omega, hz⟩

theorem lowerZConnNumber_starGraph_none {r : ℕ} (hr : 2 ≤ r) :
    lowerZConnNumber (starGraph (none : Option (Fin r))) = r :=
  (zConnNumbers_starGraph_none hr).1

theorem zConnNumber_starGraph_none {r : ℕ} (hr : 2 ≤ r) :
    zConnNumber (starGraph (none : Option (Fin r))) = r :=
  (zConnNumbers_starGraph_none hr).2

end StarGraph

/-! ### 3. Remark 1.6: Cycle Graphs $C_n$ -/

section CycleGraph

/-- **Remark 1.6** (`main.tex:295–296`): $Z(C_n) = 2$ for `3 ≤ n`. -/
theorem zeroForcingNumber_cycleGraph {n : ℕ} (hn : 3 ≤ n) :
    (cycleGraph n).zeroForcingNumber = 2 := by
  have : NeZero n := ⟨by omega⟩
  apply le_antisymm
  · have hadj : (cycleGraph n).Adj 0 (0 + 1) := TauCeti.cycleGraph_adj_add_one hn 0
    have hzf : (cycleGraph n).IsZeroForcingSet ({(0 : Fin n), 0 + 1} : Set (Fin n)) :=
      (isZeroForcingSet_cycleGraph_iff hn).mpr ⟨0, by simp, 0 + 1, by simp, hadj⟩
    have hne : (0 : Fin n) ≠ 0 + 1 := (cycleGraph n).ne_of_adj hadj
    exact ((cycleGraph n).zeroForcingNumber_le_of_isZeroForcingSet hzf).trans_eq
      (Set.ncard_pair hne)
  · rw [le_zeroForcingNumber_iff]
    intro B hB
    obtain ⟨u, hu, v, hv, hadj⟩ := (isZeroForcingSet_cycleGraph_iff hn).mp hB
    have hne : u ≠ v := (cycleGraph n).ne_of_adj hadj
    simpa [Set.ncard_pair hne] using Set.ncard_le_ncard (Set.pair_subset hu hv) (Set.toFinite B)

private lemma mk_one_eq_one_fin {n : ℕ} [NeZero n] (hn : 2 ≤ n) :
    (⟨1, by omega⟩ : Fin n) = 1 :=
  Fin.ext (Nat.mod_eq_of_lt (by omega)).symm

/-- Minimal zero forcing sets of `cycleGraph n` (`3 ≤ n`) are precisely the consecutive pairs
`{i, i + 1}`. -/
theorem isMinimalZeroForcingSet_cycleGraph_iff {n : ℕ} (hn : 3 ≤ n) {S : Set (Fin n)} :
    (cycleGraph n).IsMinimalZeroForcingSet S ↔
      ∃ i : Fin n, S = ({i, i + ⟨1, by omega⟩} : Set (Fin n)) := by
  have : NeZero n := ⟨by omega⟩
  simp only [mk_one_eq_one_fin (by omega : 2 ≤ n)]
  have hpair_min : ∀ i : Fin n,
      (cycleGraph n).IsMinimalZeroForcingSet ({i, i + 1} : Set (Fin n)) := fun i ↦ by
    have hadj : (cycleGraph n).Adj i (i + 1) := TauCeti.cycleGraph_adj_add_one hn i
    have hzf : (cycleGraph n).IsZeroForcingSet ({i, i + 1} : Set (Fin n)) :=
      (isZeroForcingSet_cycleGraph_iff hn).mpr ⟨i, by simp, i + 1, by simp, hadj⟩
    have hcard : ({i, i + 1} : Set (Fin n)).ncard = 2 :=
      Set.ncard_pair ((cycleGraph n).ne_of_adj hadj)
    exact (isMinimumZeroForcingSet_iff_ncard_eq.mpr
      ⟨hzf, hcard.trans (zeroForcingNumber_cycleGraph hn).symm⟩).isMinimalZeroForcingSet
  refine ⟨fun hS ↦ ?_, fun ⟨i, hi⟩ ↦ hi ▸ hpair_min i⟩
  obtain ⟨u, hu, v, hv, hadj⟩ := (isZeroForcingSet_cycleGraph_iff hn).mp hS.1
  rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj hadj with rfl | rfl
  · have hsub : ({u, u + 1} : Set (Fin n)) ⊆ S := Set.pair_subset hu hv
    exact ⟨u, (hsub.eq_of_not_ssubset fun hss ↦ hS.2 _ hss (hpair_min u).1).symm⟩
  · have hsub : ({v, v + 1} : Set (Fin n)) ⊆ S := Set.pair_subset hv hu
    exact ⟨v, (hsub.eq_of_not_ssubset fun hss ↦ hS.2 _ hss (hpair_min v).1).symm⟩

/-- **Remark 1.6** (`main.tex:295–296`): $\overline{Z}(C_n) = 2$ for `3 ≤ n`. -/
theorem upperZeroForcingNumber_cycleGraph {n : ℕ} (hn : 3 ≤ n) :
    (cycleGraph n).upperZeroForcingNumber = 2 := by
  have : NeZero n := ⟨by omega⟩
  refine le_antisymm ((cycleGraph n).upperZeroForcingNumber_le_iff.mpr fun B hB ↦ ?_)
    ((zeroForcingNumber_cycleGraph hn).symm.trans_le
      (cycleGraph n).zeroForcingNumber_le_upperZeroForcingNumber)
  obtain ⟨i, rfl⟩ := (isMinimalZeroForcingSet_cycleGraph_iff hn).mp hB
  rw [mk_one_eq_one_fin (by omega)]
  exact (Set.ncard_pair ((cycleGraph n).ne_of_adj (TauCeti.cycleGraph_adj_add_one hn i))).le

/-- For `3 ≤ n`, `ztarLe (cycleGraph n) 3` is connected: consecutive pairs `{i, i + 1}` step
through `{i, i + 1, i + 2}` to `{i + 1, i + 2}` around the cycle. -/
theorem connected_ztarLe_cycleGraph_three {n : ℕ} (hn : 3 ≤ n) :
    (ztarLe (cycleGraph n) 3).Connected := by
  have : NeZero n := ⟨by omega⟩
  let p : Fin n → {S : Set (Fin n) // (cycleGraph n).IsZeroForcingSet S ∧ S.ncard ≤ 3} :=
    fun i ↦ ⟨{i, i + 1},
      (isZeroForcingSet_cycleGraph_iff hn).mpr
        ⟨i, by simp, i + 1, by simp, TauCeti.cycleGraph_adj_add_one hn i⟩,
      (Set.ncard_pair ((cycleGraph n).ne_of_adj
        (TauCeti.cycleGraph_adj_add_one hn i))).le.trans (by omega)⟩
  have hstep : ∀ i : Fin n, (ztarLe (cycleGraph n) 3).Reachable (p i) (p (i + 1)) := fun i ↦ by
    have hsub₁ : ({i, i + 1} : Set (Fin n)) ⊆ {i, i + 1, (i + 1) + 1} := by
      rintro z (rfl | h); · simp
      · rw [Set.mem_singleton_iff.mp h]; simp
    have hsub₂ : ({i + 1, (i + 1) + 1} : Set (Fin n)) ⊆ {i, i + 1, (i + 1) + 1} := by
      rintro z (rfl | h); · simp
      · rw [Set.mem_singleton_iff.mp h]; simp
    let T : {S : Set (Fin n) // (cycleGraph n).IsZeroForcingSet S ∧ S.ncard ≤ 3} :=
      ⟨{i, i + 1, (i + 1) + 1}, (p i).2.1.mono hsub₁, by
        have h1 := Set.ncard_insert_le i ({i + 1, (i + 1) + 1} : Set (Fin n))
        have h2 := Set.ncard_insert_le (i + 1) ({(i + 1) + 1} : Set (Fin n))
        rw [Set.ncard_singleton] at h2
        omega⟩
    have r₁ : (ztarLe (cycleGraph n) 3).Reachable (p i) T :=
      zeroForcingParam.reachable_xtarLe_of_subset hsub₁
    have r₂ : (ztarLe (cycleGraph n) 3).Reachable (p (i + 1)) T :=
      zeroForcingParam.reachable_xtarLe_of_subset hsub₂
    exact r₁.trans r₂.symm
  have hreach_zero : ∀ m : ℕ, (ztarLe (cycleGraph n) 3).Reachable (p 0) (p (Fin.ofNat n m)) := by
    intro m
    induction m with
    | zero => exact .refl (p 0)
    | succ m ih =>
      have hsucc : Fin.ofNat n (m + 1) = Fin.ofNat n m + 1 := by
        apply Fin.ext; change (m + 1) % n = (m % n + 1 % n) % n; simp [Nat.add_mod]
      rw [hsucc]
      exact ih.trans (hstep (Fin.ofNat n m))
  have : Nonempty {S : Set (Fin n) // (cycleGraph n).IsZeroForcingSet S ∧ S.ncard ≤ 3} := ⟨p 0⟩
  have hall : ∀ S : {A : Set (Fin n) // (cycleGraph n).IsZeroForcingSet A ∧ A.ncard ≤ 3},
      (ztarLe (cycleGraph n) 3).Reachable (p 0) S := fun S ↦ by
    obtain ⟨M, hMsub, hMmin⟩ := S.2.1.exists_subset_isMinimalZeroForcingSet
    obtain ⟨i, rfl⟩ := (isMinimalZeroForcingSet_cycleGraph_iff hn).mp hMmin
    rw [mk_one_eq_one_fin (by omega)] at hMsub
    have hi_ofNat : Fin.ofNat n i.val = i := Fin.ext (Nat.mod_eq_of_lt i.isLt)
    exact (hi_ofNat ▸ hreach_zero i.val).trans
      (zeroForcingParam.reachable_xtarLe_of_subset hMsub)
  exact ⟨fun S₁ S₂ ↦ (hall S₁).symm.trans (hall S₂)⟩

/-- **Remark 1.6** (`main.tex:295–296`):
$\underline{z_0}(C_n) = 3$ and $z_0(C_n) = 3$ for `3 ≤ n`. -/
theorem zConnNumbers_cycleGraph {n : ℕ} (hn : 3 ≤ n) :
    lowerZConnNumber (cycleGraph n) = 3 ∧ zConnNumber (cycleGraph n) = 3 := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hz : zConnNumber (cycleGraph n) = 3 := by
    have h := zConnNumber_eq_upperZeroForcingNumber_add_one (not_isIsolated_cycleGraph hn)
      (by rw [upperZeroForcingNumber_cycleGraph hn]; exact connected_ztarLe_cycleGraph_three hn)
    rw [upperZeroForcingNumber_cycleGraph hn] at h
    exact h
  have hlo : 2 ≤ lowerZConnNumber (cycleGraph n) := by
    have h := zeroForcingParam.xNumber_le_lowerXConnNumber (cycleGraph n)
    rwa [zeroForcingParam_xNumber, zeroForcingNumber_cycleGraph hn, ← lowerZConnNumber_def] at h
  have hne : lowerZConnNumber (cycleGraph n) ≠ 2 := by
    intro heq
    have hconn : (zeroForcingParam.xtarLe (cycleGraph n)
        (zeroForcingParam.upperXNumber (cycleGraph n))).Connected := by
      rw [zeroForcingParam_upperXNumber, upperZeroForcingNumber_cycleGraph hn, ← heq,
        lowerZConnNumber_def]
      exact zeroForcingParam.connected_xtarLe_lowerXConnNumber (cycleGraph n)
    exact zeroForcingParam.not_connected_xtarLe_upperXNumber (not_isIsolated_cycleGraph hn) hconn
  have hle : lowerZConnNumber (cycleGraph n) ≤ zConnNumber (cycleGraph n) :=
    zeroForcingParam.lowerXConnNumber_le_xConnNumber (cycleGraph n)
  exact ⟨by omega, hz⟩

theorem lowerZConnNumber_cycleGraph {n : ℕ} (hn : 3 ≤ n) :
    lowerZConnNumber (cycleGraph n) = 3 :=
  (zConnNumbers_cycleGraph hn).1

theorem zConnNumber_cycleGraph {n : ℕ} (hn : 3 ≤ n) :
    zConnNumber (cycleGraph n) = 3 :=
  (zConnNumbers_cycleGraph hn).2

end CycleGraph

/-! ### 4. Example 3.3: Path Graphs $P_n$ ($n \ge 4$) -/

section PathGraph

private lemma not_isZeroForcingSet_pathGraph_singleton_interior {n : ℕ} (hn : 1 ≤ n)
    {x : Fin n} (hx0 : 1 ≤ x.val) (hxn : x.val < n - 1) :
    ¬ (pathGraph n).IsZeroForcingSet ({x} : Set (Fin n)) := by
  rw [isZeroForcingSet_pathGraph_iff hn]
  rintro (h0 | hlast | ⟨u, hu, v, hv, hadj⟩)
  · have := congrArg Fin.val (Set.mem_singleton_iff.mp h0); dsimp at this; omega
  · have := congrArg Fin.val (Set.mem_singleton_iff.mp hlast); dsimp at this; omega
  · rw [Set.mem_singleton_iff.mp hu, Set.mem_singleton_iff.mp hv] at hadj
    exact (pathGraph n).loopless.irrefl x hadj

/-- **Example 3.3** (`main.tex:868–869`): minimal zero forcing sets of `pathGraph n` (`4 ≤ n`)
are the two endpoint singletons `{0}`, `{n - 1}` together with interior consecutive pairs
`{i, i + 1}` (`1 ≤ i`, `i + 2 < n`). -/
theorem isMinimalZeroForcingSet_pathGraph_iff {n : ℕ} (hn : 4 ≤ n) {S : Set (Fin n)} :
    (pathGraph n).IsMinimalZeroForcingSet S ↔
      S = {⟨0, by omega⟩} ∨ S = {⟨n - 1, by omega⟩} ∨
        ∃ (i : ℕ) (hi : i + 2 < n), 1 ≤ i ∧ S = {⟨i, by omega⟩, ⟨i + 1, by omega⟩} := by
  have h0_min : (pathGraph n).IsMinimalZeroForcingSet ({⟨0, by omega⟩} : Set (Fin n)) :=
    (isMinimumZeroForcingSet_iff_ncard_eq.mpr
      ⟨(isZeroForcingSet_pathGraph_iff (by omega)).mpr (Or.inl rfl),
        (Set.ncard_singleton _).trans
          (zeroForcingNumber_pathGraph (by omega)).symm⟩).isMinimalZeroForcingSet
  have hlast_min : (pathGraph n).IsMinimalZeroForcingSet ({⟨n - 1, by omega⟩} : Set (Fin n)) :=
    (isMinimumZeroForcingSet_iff_ncard_eq.mpr
      ⟨(isZeroForcingSet_pathGraph_iff (by omega)).mpr (Or.inr (Or.inl rfl)),
        (Set.ncard_singleton _).trans
          (zeroForcingNumber_pathGraph (by omega)).symm⟩).isMinimalZeroForcingSet
  have hpair_min : ∀ (i : ℕ) (_ : i + 2 < n), 1 ≤ i →
      (pathGraph n).IsMinimalZeroForcingSet ({⟨i, by omega⟩, ⟨i + 1, by omega⟩} : Set (Fin n)) :=
    fun i hi h1i ↦ by
      let a : Fin n := ⟨i, by omega⟩
      let b : Fin n := ⟨i + 1, by omega⟩
      have hab_ne : a ≠ b := fun h ↦ by have := congrArg Fin.val h; dsimp [a, b] at this; omega
      have hab_adj : (pathGraph n).Adj a b := pathGraph_adj.mpr (Or.inl rfl)
      rw [isMinimalZeroForcingSet_iff_sdiff_singleton]
      refine ⟨(isZeroForcingSet_pathGraph_iff (by omega)).mpr
        (Or.inr (Or.inr ⟨a, by simp [a], b, by simp [b], hab_adj⟩)), fun v hv ↦ ?_⟩
      rcases hv with rfl | hv'
      · have hdiff : ({a, b} : Set (Fin n)) \ {a} = {b} := by
          ext z
          simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]
          exact ⟨fun ⟨h1, h2⟩ ↦ h1.resolve_left h2, by rintro rfl; exact ⟨Or.inr rfl, hab_ne.symm⟩⟩
        rw [hdiff]
        exact not_isZeroForcingSet_pathGraph_singleton_interior (by omega)
          (by dsimp [b]; omega) (by dsimp [b]; omega)
      · rw [Set.mem_singleton_iff] at hv'
        subst hv'
        have hdiff : ({a, b} : Set (Fin n)) \ {b} = {a} := by
          ext z
          simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]
          exact ⟨fun ⟨h1, h2⟩ ↦ h1.resolve_right h2, by rintro rfl; exact ⟨Or.inl rfl, hab_ne⟩⟩
        rw [hdiff]
        exact not_isZeroForcingSet_pathGraph_singleton_interior (by omega)
          (by dsimp [a]; omega) (by dsimp [a]; omega)
  refine ⟨fun hS ↦ ?_, ?_⟩
  · by_cases h0 : (⟨0, by omega⟩ : Fin n) ∈ S
    · exact Or.inl ((Set.singleton_subset_iff.mpr h0).eq_of_not_ssubset
        fun hss ↦ hS.2 _ hss h0_min.1).symm
    · by_cases hlast : (⟨n - 1, by omega⟩ : Fin n) ∈ S
      · exact Or.inr (Or.inl ((Set.singleton_subset_iff.mpr hlast).eq_of_not_ssubset
          fun hss ↦ hS.2 _ hss hlast_min.1).symm)
      · rcases (isZeroForcingSet_pathGraph_iff (by omega)).mp hS.1 with
          h0' | hlast' | ⟨u, hu, v, hv, hadj⟩
        · exact (h0 h0').elim
        · exact (hlast hlast').elim
        · have hex : ∃ a b : Fin n, a.val + 1 = b.val ∧ a ∈ S ∧ b ∈ S := by
            rcases pathGraph_adj.mp hadj with h1 | h2
            · exact ⟨u, v, h1, hu, hv⟩
            · exact ⟨v, u, h2, hv, hu⟩
          obtain ⟨a, b, hab_val, haS, hbS⟩ := hex
          have ha1 : 1 ≤ a.val := by
            by_contra hlt
            have ha0 : a = ⟨0, by omega⟩ := Fin.ext (by dsimp; omega)
            exact h0 (ha0 ▸ haS)
          have hb_lt : a.val + 2 < n := by
            by_contra hge
            have hbn : b = ⟨n - 1, by omega⟩ := Fin.ext (by have := b.isLt; dsimp; omega)
            exact hlast (hbn ▸ hbS)
          have ha_eq : a = ⟨a.val, a.isLt⟩ := rfl
          have hb_eq : b = ⟨a.val + 1, by omega⟩ := Fin.ext hab_val.symm
          have hsub : ({⟨a.val, a.isLt⟩, ⟨a.val + 1, by omega⟩} : Set (Fin n)) ⊆ S := by
            rw [← ha_eq, ← hb_eq]
            exact Set.pair_subset haS hbS
          exact Or.inr (Or.inr ⟨a.val, hb_lt, ha1,
            (hsub.eq_of_not_ssubset fun hss ↦ hS.2 _ hss (hpair_min a.val hb_lt ha1).1).symm⟩)
  · rintro (rfl | rfl | ⟨i, hi, h1i, rfl⟩)
    · exact h0_min
    · exact hlast_min
    · exact hpair_min i hi h1i

/-- **Example 3.3** (`main.tex:868–869`): on `pathGraph n` (`4 ≤ n`), `{1, 2}` is a minimal zero
forcing set of cardinality `2` and is not adjacent in `ztar (pathGraph n)` to any minimum zero
forcing set. -/
theorem isMinimalZeroForcingSet_pathGraph_one_two {n : ℕ} (hn : 4 ≤ n) :
    let P := ({⟨1, by omega⟩, ⟨2, by omega⟩} : Set (Fin n))
    (pathGraph n).IsMinimalZeroForcingSet P ∧ P.ncard = 2 ∧
      ∀ B : {S : Set (Fin n) // (pathGraph n).IsZeroForcingSet S},
        (pathGraph n).IsMinimumZeroForcingSet B.1 →
          ¬ (ztar (pathGraph n)).Adj ⟨P, ((isMinimalZeroForcingSet_pathGraph_iff hn).mpr
            (Or.inr (Or.inr ⟨1, by omega, le_rfl, rfl⟩))).1⟩ B := by
  intro P
  have hmin : (pathGraph n).IsMinimalZeroForcingSet P :=
    (isMinimalZeroForcingSet_pathGraph_iff hn).mpr (Or.inr (Or.inr ⟨1, by omega, le_rfl, rfl⟩))
  have hcard : P.ncard = 2 := Set.ncard_pair (by intro h; have := congrArg Fin.val h; simp at this)
  refine ⟨hmin, hcard, fun B hBmin hadj ↦ ?_⟩
  have hBcard : B.1.ncard = 1 :=
    (isMinimumZeroForcingSet_iff_ncard_eq.mp hBmin).2.trans
      (zeroForcingNumber_pathGraph (by omega))
  rcases zeroForcingParam.xtar_adj_iff_insert.mp hadj with ⟨x, hxP, hBP⟩ | ⟨x, hxB, hPB⟩
  · have : B.1.ncard = 3 := by
      change B.1 = insert x P at hBP
      rw [hBP, Set.ncard_insert_of_notMem hxP (Set.toFinite P), hcard]
    omega
  · change P = insert x B.1 at hPB
    have hss : B.1 ⊂ P := by
      rw [hPB]
      exact ⟨Set.subset_insert x B.1, fun h ↦ hxB (h (Set.mem_insert x B.1))⟩
    exact hmin.2 B.1 hss B.2

/-- **Example 3.3** (`main.tex:868–869`): $\overline{Z}(P_n) = 2$ for `4 ≤ n`. -/
theorem upperZeroForcingNumber_pathGraph {n : ℕ} (hn : 4 ≤ n) :
    (pathGraph n).upperZeroForcingNumber = 2 := by
  obtain ⟨hmin12, hcard12, _⟩ := isMinimalZeroForcingSet_pathGraph_one_two hn
  refine le_antisymm ((pathGraph n).upperZeroForcingNumber_le_iff.mpr fun B hB ↦ ?_)
    (hcard12 ▸ hmin12.ncard_le_upperZeroForcingNumber)
  rcases (isMinimalZeroForcingSet_pathGraph_iff hn).mp hB with rfl | rfl | ⟨i, hi, _, rfl⟩
  · rw [Set.ncard_singleton]; omega
  · rw [Set.ncard_singleton]; omega
  · exact (Set.ncard_insert_le _ _).trans (by rw [Set.ncard_singleton])

/-- **Example 3.3** (`main.tex:868–869`): for `4 ≤ n`, `ztarLe (pathGraph n) 2` is disconnected,
`ztarLe (pathGraph n) 3` is connected, and
$\underline{z_0}(P_n) = z_0(P_n) = 3$. -/
theorem zConnNumbers_pathGraph {n : ℕ} (hn : 4 ≤ n) :
    ¬ (ztarLe (pathGraph n) 2).Connected ∧
      (ztarLe (pathGraph n) 3).Connected ∧
      lowerZConnNumber (pathGraph n) = 3 ∧
      zConnNumber (pathGraph n) = 3 := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hnot2 : ¬ (ztarLe (pathGraph n) 2).Connected := by
    have h := zeroForcingParam.not_connected_xtarLe_upperXNumber
      (G := pathGraph n) (not_isIsolated_pathGraph (by omega))
    rwa [zeroForcingParam_upperXNumber, upperZeroForcingNumber_pathGraph hn] at h
  have hz : zConnNumber (pathGraph n) = 3 := by
    rw [zConnNumber_eq_of_zeroForcingNumber_eq_one (not_isIsolated_pathGraph (by omega))
      (zeroForcingNumber_pathGraph (by omega)), upperZeroForcingNumber_pathGraph hn]
  have hconn3 : (ztarLe (pathGraph n) 3).Connected :=
    zeroForcingParam.connected_xtarLe_of_xConnNumber_le (by rw [← zConnNumber_def, hz])
  have hnot1 : ¬ (ztarLe (pathGraph n) 1).Connected := by
    intro hconn1
    let u₀ : {S : Set (Fin n) // (pathGraph n).IsZeroForcingSet S ∧ S.ncard ≤ 1} :=
      ⟨{⟨0, by omega⟩}, (isZeroForcingSet_pathGraph_iff (by omega)).mpr (Or.inl rfl),
        by rw [Set.ncard_singleton]⟩
    let u₁ : {S : Set (Fin n) // (pathGraph n).IsZeroForcingSet S ∧ S.ncard ≤ 1} :=
      ⟨{⟨n - 1, by omega⟩},
        (isZeroForcingSet_pathGraph_iff (by omega)).mpr (Or.inr (Or.inl rfl)),
        by rw [Set.ncard_singleton]⟩
    have hne01 : (⟨0, by omega⟩ : Fin n) ≠ ⟨n - 1, by omega⟩ := fun h ↦ by
      have := congrArg Fin.val h; dsimp at this; omega
    have hu_ne : u₀ ≠ u₁ := fun h ↦ hne01 <|
      Set.singleton_eq_singleton_iff.mp (congrArg Subtype.val h)
    obtain ⟨p⟩ := hconn1 u₀ u₁
    generalize hv : u₁ = v at p
    cases p with
    | nil => exact hu_ne hv.symm
    | @cons _ w _ hadj _ =>
      have hw_zf : (pathGraph n).IsZeroForcingSet w.1 := w.2.1
      have hw_le : w.1.ncard ≤ 1 := w.2.2
      rcases zeroForcingParam.xtarLe_adj_iff_insert.mp hadj with ⟨x, hx0, hw⟩ | ⟨x, hxw, h0w⟩
      · change w.1 = insert x {⟨0, by omega⟩} at hw
        have hcard_w : w.1.ncard = 2 := by
          rw [hw, Set.ncard_insert_of_notMem hx0 (Set.toFinite _), Set.ncard_singleton]
        omega
      · change ({⟨0, by omega⟩} : Set (Fin n)) = insert x w.1 at h0w
        have hx_eq : x = ⟨0, by omega⟩ := by
          have hmem : x ∈ ({⟨0, by omega⟩} : Set (Fin n)) := h0w ▸ Set.mem_insert x w.1
          exact Set.mem_singleton_iff.mp hmem
        have hw_empty : w.1 = ∅ := by
          refine Set.eq_empty_iff_forall_notMem.mpr fun z hz ↦ hxw ?_
          have hmem : z ∈ ({⟨0, by omega⟩} : Set (Fin n)) := h0w ▸ Set.mem_insert_of_mem x hz
          have hzx : z = x := (Set.mem_singleton_iff.mp hmem).trans hx_eq.symm
          exact hzx ▸ hz
        exact zeroForcingParam.not_isXSet_empty (pathGraph n) (hw_empty ▸ hw_zf)
  have hlo1 : 1 ≤ lowerZConnNumber (pathGraph n) := by
    have h := zeroForcingParam.xNumber_le_lowerXConnNumber (pathGraph n)
    rwa [zeroForcingParam_xNumber, zeroForcingNumber_pathGraph (by omega : 1 ≤ n),
      ← lowerZConnNumber_def] at h
  have hne1 : lowerZConnNumber (pathGraph n) ≠ 1 := fun heq ↦
    hnot1 (heq ▸ zeroForcingParam.connected_xtarLe_lowerXConnNumber (pathGraph n))
  have hne2 : lowerZConnNumber (pathGraph n) ≠ 2 := fun heq ↦
    hnot2 (heq ▸ zeroForcingParam.connected_xtarLe_lowerXConnNumber (pathGraph n))
  have hle3 : lowerZConnNumber (pathGraph n) ≤ zConnNumber (pathGraph n) :=
    zeroForcingParam.lowerXConnNumber_le_xConnNumber (pathGraph n)
  exact ⟨hnot2, hconn3, by omega, hz⟩

theorem lowerZConnNumber_pathGraph {n : ℕ} (hn : 4 ≤ n) :
    lowerZConnNumber (pathGraph n) = 3 :=
  (zConnNumbers_pathGraph hn).2.2.1

theorem zConnNumber_pathGraph {n : ℕ} (hn : 4 ≤ n) :
    zConnNumber (pathGraph n) = 3 :=
  (zConnNumbers_pathGraph hn).2.2.2

end PathGraph

/-! ### 5. Example 2.28 & Figure 2.3: Zero Forcing Polynomial Counterexample -/

section PolynomialCounterexample

/-- Six-vertex connected graph `zfPolyCounterexampleG` on `Fin 6` (`Figure 2.3`, left, 0-indexed):
triangle `{0, 1, 4}` joined by edge `0`–`2` to support vertex `2` with pendant leaves `3` and
`5`. -/
def zfPolyCounterexampleG : SimpleGraph (Fin 6) where
  Adj u v :=
    (u = 0 ∧ (v = 1 ∨ v = 2 ∨ v = 4)) ∨
    (u = 1 ∧ (v = 0 ∨ v = 4)) ∨
    (u = 2 ∧ (v = 0 ∨ v = 3 ∨ v = 5)) ∨
    (u = 3 ∧ v = 2) ∨
    (u = 4 ∧ (v = 0 ∨ v = 1)) ∨
    (u = 5 ∧ v = 2)
  symm.symm := by decide
  loopless.irrefl := by decide

lemma zfPolyCounterexampleG_def (u v : Fin 6) :
    zfPolyCounterexampleG.Adj u v =
      ((u = 0 ∧ (v = 1 ∨ v = 2 ∨ v = 4)) ∨
       (u = 1 ∧ (v = 0 ∨ v = 4)) ∨
       (u = 2 ∧ (v = 0 ∨ v = 3 ∨ v = 5)) ∨
       (u = 3 ∧ v = 2) ∨
       (u = 4 ∧ (v = 0 ∨ v = 1)) ∨
       (u = 5 ∧ v = 2)) := by exact rfl

@[simp]
lemma zfPolyCounterexampleG_adj (u v : Fin 6) :
    zfPolyCounterexampleG.Adj u v ↔
      (u = 0 ∧ (v = 1 ∨ v = 2 ∨ v = 4)) ∨
      (u = 1 ∧ (v = 0 ∨ v = 4)) ∨
      (u = 2 ∧ (v = 0 ∨ v = 3 ∨ v = 5)) ∨
      (u = 3 ∧ v = 2) ∨
      (u = 4 ∧ (v = 0 ∨ v = 1)) ∨
      (u = 5 ∧ v = 2) := by exact Iff.rfl

/-- Decidable adjacency instance for `zfPolyCounterexampleG`. -/
instance instDecidableRelZfPolyCounterexampleGAdj : DecidableRel zfPolyCounterexampleG.Adj :=
  fun u v ↦ decidable_of_iff' _ (zfPolyCounterexampleG_adj u v)

/-- Six-vertex connected graph `zfPolyCounterexampleH` on `Fin 6` (`Figure 2.3`, right, 0-indexed):
`4`-clique `{1, 2, 3, 4}` together with vertex `0` adjacent to `{1, 2}` and vertex `5` adjacent to
`{3, 4}`. -/
def zfPolyCounterexampleH : SimpleGraph (Fin 6) where
  Adj u v :=
    (u = 0 ∧ (v = 1 ∨ v = 2)) ∨
    (u = 1 ∧ (v = 0 ∨ v = 2 ∨ v = 3 ∨ v = 4)) ∨
    (u = 2 ∧ (v = 0 ∨ v = 1 ∨ v = 3 ∨ v = 4)) ∨
    (u = 3 ∧ (v = 1 ∨ v = 2 ∨ v = 4 ∨ v = 5)) ∨
    (u = 4 ∧ (v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 5)) ∨
    (u = 5 ∧ (v = 3 ∨ v = 4))
  symm.symm u v := by fin_cases u <;> fin_cases v <;> decide
  loopless.irrefl u := by fin_cases u <;> decide

lemma zfPolyCounterexampleH_def (u v : Fin 6) :
    zfPolyCounterexampleH.Adj u v =
      ((u = 0 ∧ (v = 1 ∨ v = 2)) ∨
       (u = 1 ∧ (v = 0 ∨ v = 2 ∨ v = 3 ∨ v = 4)) ∨
       (u = 2 ∧ (v = 0 ∨ v = 1 ∨ v = 3 ∨ v = 4)) ∨
       (u = 3 ∧ (v = 1 ∨ v = 2 ∨ v = 4 ∨ v = 5)) ∨
       (u = 4 ∧ (v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 5)) ∨
       (u = 5 ∧ (v = 3 ∨ v = 4))) := by exact rfl

@[simp]
lemma zfPolyCounterexampleH_adj (u v : Fin 6) :
    zfPolyCounterexampleH.Adj u v ↔
      (u = 0 ∧ (v = 1 ∨ v = 2)) ∨
      (u = 1 ∧ (v = 0 ∨ v = 2 ∨ v = 3 ∨ v = 4)) ∨
      (u = 2 ∧ (v = 0 ∨ v = 1 ∨ v = 3 ∨ v = 4)) ∨
      (u = 3 ∧ (v = 1 ∨ v = 2 ∨ v = 4 ∨ v = 5)) ∨
      (u = 4 ∧ (v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 5)) ∨
      (u = 5 ∧ (v = 3 ∨ v = 4)) := by exact Iff.rfl

/-- Decidable adjacency instance for `zfPolyCounterexampleH`. -/
instance instDecidableRelZfPolyCounterexampleHAdj : DecidableRel zfPolyCounterexampleH.Adj :=
  fun u v ↦ decidable_of_iff' _ (zfPolyCounterexampleH_adj u v)

/-- No vertex of `zfPolyCounterexampleG` is isolated. -/
theorem not_isIsolated_zfPolyCounterexampleG (v : Fin 6) :
    ¬ zfPolyCounterexampleG.IsIsolated v := by
  fin_cases v
  · exact fun h ↦ h 1 (by decide)
  · exact fun h ↦ h 0 (by decide)
  · exact fun h ↦ h 0 (by decide)
  · exact fun h ↦ h 2 (by decide)
  · exact fun h ↦ h 0 (by decide)
  · exact fun h ↦ h 2 (by decide)

/-- The graph `zfPolyCounterexampleG` is connected. -/
theorem connected_zfPolyCounterexampleG : zfPolyCounterexampleG.Connected := by
  have hr : ∀ v : Fin 6, zfPolyCounterexampleG.Reachable v 0 := fun v ↦ by
    fin_cases v
    · exact .refl 0
    · exact Adj.reachable (by decide)
    · exact Adj.reachable (by decide)
    · exact (Adj.reachable (by decide : zfPolyCounterexampleG.Adj 3 2)).trans
        (Adj.reachable (by decide))
    · exact Adj.reachable (by decide)
    · exact (Adj.reachable (by decide : zfPolyCounterexampleG.Adj 5 2)).trans
        (Adj.reachable (by decide))
  exact ⟨fun u v ↦ (hr u).trans (hr v).symm⟩

/-- No vertex of `zfPolyCounterexampleH` is isolated. -/
theorem not_isIsolated_zfPolyCounterexampleH (v : Fin 6) :
    ¬ zfPolyCounterexampleH.IsIsolated v := by
  fin_cases v
  · exact fun h ↦ h 1 (by decide)
  · exact fun h ↦ h 0 (by decide)
  · exact fun h ↦ h 0 (by decide)
  · exact fun h ↦ h 1 (by decide)
  · exact fun h ↦ h 1 (by decide)
  · exact fun h ↦ h 3 (by decide)

/-- The graph `zfPolyCounterexampleH` is connected. -/
theorem connected_zfPolyCounterexampleH : zfPolyCounterexampleH.Connected := by
  have hr : ∀ v : Fin 6, zfPolyCounterexampleH.Reachable v 1 := fun v ↦ by
    fin_cases v
    · exact Adj.reachable (by decide)
    · exact .refl 1
    · exact Adj.reachable (by decide)
    · exact Adj.reachable (by decide)
    · exact Adj.reachable (by decide)
    · exact (Adj.reachable (by decide : zfPolyCounterexampleH.Adj 5 3)).trans
        (Adj.reachable (by decide))
  exact ⟨fun u v ↦ (hr u).trans (hr v).symm⟩

private def zfStepBool {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (b : Fin n → Bool) : Fin n → Bool :=
  fun v ↦ b v || (List.finRange n).any fun u ↦
    b u && !b v && decide (G.Adj u v) &&
      (List.finRange n).all fun w ↦ !decide (G.Adj u w) || b w || decide (w = v)

private lemma setOf_zfStepBool {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (b : Fin n → Bool) :
    {v : Fin n | zfStepBool G b v = true} = G.zeroForcingStep {v : Fin n | b v = true} := by
  ext v
  simp only [Set.mem_ofPred_eq, zfStepBool, Bool.or_eq_true, List.any_eq_true, List.mem_finRange,
    true_and, true_implies, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq,
    List.all_eq_true, mem_zeroForcingStep, zeroForces_iff]
  refine or_congr_right (exists_congr fun u ↦ ?_)
  rw [and_assoc, and_assoc]
  refine and_congr_right fun _ ↦ ⟨fun ⟨hnv, hadj, hall⟩ ↦ ⟨by simp [hnv], hadj, fun w haw hw ↦ ?_⟩,
    fun ⟨hnv, hadj, huniq⟩ ↦ ⟨Bool.eq_false_iff.mpr hnv, hadj, fun w ↦ ?_⟩⟩
  · rcases hall w with (h1 | h2) | h3
    · exact (of_decide_eq_false h1 haw).elim
    · exact (hw h2).elim
    · exact h3
  · by_cases haw : G.Adj u w
    · by_cases hbw : b w = true
      · exact Or.inl (Or.inr hbw)
      · exact Or.inr (huniq w haw hbw)
    · exact Or.inl (Or.inl (decide_eq_false haw))

private lemma setOf_iterate_zfStepBool {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (k : ℕ) (b : Fin n → Bool) :
    {v : Fin n | (zfStepBool G)^[k] b v = true} =
      (G.zeroForcingStep)^[k] {v : Fin n | b v = true} := by
  induction k generalizing b with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih, setOf_zfStepBool]

private def isZFFinsetBool {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (S : Finset (Fin n)) : Bool :=
  (List.finRange n).all fun v ↦ (zfStepBool G)^[n] (fun i ↦ decide (i ∈ S)) v

private lemma isZFFinsetBool_eq_true_iff {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (S : Finset (Fin n)) :
    isZFFinsetBool G S = true ↔ G.IsZeroForcingSet (S : Set (Fin n)) := by
  have hcoe : {v : Fin n | decide (v ∈ S) = true} = (S : Set (Fin n)) := by ext v; simp
  rw [isZeroForcingSet_iff, ← G.zeroForcingStep_iterate_natCard_eq_zeroForcingClosure,
    Nat.card_fin, ← hcoe, ← setOf_iterate_zfStepBool, Set.eq_univ_iff_forall]
  simp [isZFFinsetBool]

private lemma zeroForcingCount_eq_filter_card {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (k : ℕ) :
    G.zeroForcingCount k =
      ((Finset.univ : Finset (Finset (Fin n))).filter fun S ↦
        isZFFinsetBool G S && decide (S.card = k)).card := by
  rw [zeroForcingCount_def]
  congr 1
  ext S
  simp [mem_zeroForcingSetsOfCard, isZFFinsetBool_eq_true_iff]

private def isMinimalZFFinsetBool {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (S : Finset (Fin n)) : Bool :=
  isZFFinsetBool G S && (List.finRange n).all fun v ↦
    !decide (v ∈ S) || !isZFFinsetBool G (S.erase v)

private lemma isMinimalZFFinsetBool_eq_true_iff {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (S : Finset (Fin n)) :
    isMinimalZFFinsetBool G S = true ↔ G.IsMinimalZeroForcingSet (S : Set (Fin n)) := by
  rw [isMinimalZeroForcingSet_iff_sdiff_singleton, ← isZFFinsetBool_eq_true_iff]
  simp only [isMinimalZFFinsetBool, Bool.and_eq_true, List.all_eq_true, List.mem_finRange,
    true_implies, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, Finset.mem_coe]
  refine and_congr_right fun _ ↦ forall_congr' fun v ↦ ?_
  have herase : ((S.erase v : Finset (Fin n)) : Set (Fin n)) = (S : Set (Fin n)) \ {v} :=
    Finset.coe_erase v S
  rw [← herase, ← isZFFinsetBool_eq_true_iff, Bool.not_eq_true]
  by_cases hv : v ∈ S <;> simp [hv]

private lemma zeroForcingCounts_zfPolyCounterexampleG :
    zfPolyCounterexampleG.zeroForcingCount 0 = 0 ∧
    zfPolyCounterexampleG.zeroForcingCount 1 = 0 ∧
    zfPolyCounterexampleG.zeroForcingCount 2 = 0 ∧
    zfPolyCounterexampleG.zeroForcingCount 3 = 8 ∧
    zfPolyCounterexampleG.zeroForcingCount 4 = 13 ∧
    zfPolyCounterexampleG.zeroForcingCount 5 = 6 ∧
    zfPolyCounterexampleG.zeroForcingCount 6 = 1 := by
  simp only [zeroForcingCount_eq_filter_card]
  exact ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

private lemma zeroForcingCounts_zfPolyCounterexampleH :
    zfPolyCounterexampleH.zeroForcingCount 0 = 0 ∧
    zfPolyCounterexampleH.zeroForcingCount 1 = 0 ∧
    zfPolyCounterexampleH.zeroForcingCount 2 = 0 ∧
    zfPolyCounterexampleH.zeroForcingCount 3 = 8 ∧
    zfPolyCounterexampleH.zeroForcingCount 4 = 13 ∧
    zfPolyCounterexampleH.zeroForcingCount 5 = 6 ∧
    zfPolyCounterexampleH.zeroForcingCount 6 = 1 := by
  simp only [zeroForcingCount_eq_filter_card]
  exact ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

/-- **Example 2.28** (`main.tex:736–737`):
$Z(G; x) = x^6 + 6 x^5 + 13 x^4 + 8 x^3$ for `zfPolyCounterexampleG`. -/
theorem zeroForcingPolynomial_zfPolyCounterexampleG :
    zfPolyCounterexampleG.zeroForcingPolynomial =
      Polynomial.X ^ 6 + 6 * Polynomial.X ^ 5 + 13 * Polynomial.X ^ 4 + 8 * Polynomial.X ^ 3 := by
  obtain ⟨c0, c1, c2, c3, c4, c5, c6⟩ := zeroForcingCounts_zfPolyCounterexampleG
  rw [zeroForcingPolynomial_eq_sum_range, Fintype.card_fin]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
    c0, c1, c2, c3, c4, c5, c6, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat,
    map_zero, map_one, map_ofNat, zero_mul, one_mul, zero_add]
  ring

/-- **Example 2.28** (`main.tex:736–737`):
$Z(H; x) = x^6 + 6 x^5 + 13 x^4 + 8 x^3$ for `zfPolyCounterexampleH`. -/
theorem zeroForcingPolynomial_zfPolyCounterexampleH :
    zfPolyCounterexampleH.zeroForcingPolynomial =
      Polynomial.X ^ 6 + 6 * Polynomial.X ^ 5 + 13 * Polynomial.X ^ 4 + 8 * Polynomial.X ^ 3 := by
  obtain ⟨c0, c1, c2, c3, c4, c5, c6⟩ := zeroForcingCounts_zfPolyCounterexampleH
  rw [zeroForcingPolynomial_eq_sum_range, Fintype.card_fin]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
    c0, c1, c2, c3, c4, c5, c6, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat,
    map_zero, map_one, map_ofNat, zero_mul, one_mul, zero_add]
  ring

/-- **Example 2.28** (`main.tex:736–737`): `zfPolyCounterexampleG` and `zfPolyCounterexampleH`
have the exact same zero forcing polynomial. -/
theorem zeroForcingPolynomial_zfPolyCounterexampleG_eq_H :
    zfPolyCounterexampleG.zeroForcingPolynomial = zfPolyCounterexampleH.zeroForcingPolynomial := by
  rw [zeroForcingPolynomial_zfPolyCounterexampleG, zeroForcingPolynomial_zfPolyCounterexampleH]

/-- The central `4`-clique `{1, 2, 3, 4}` is a minimal zero forcing set of
`zfPolyCounterexampleH`. -/
theorem isMinimalZeroForcingSet_zfPolyCounterexampleH_clique :
    zfPolyCounterexampleH.IsMinimalZeroForcingSet ({1, 2, 3, 4} : Set (Fin 6)) := by
  have hcoe : (({1, 2, 3, 4} : Finset (Fin 6)) : Set (Fin 6)) = ({1, 2, 3, 4} : Set (Fin 6)) := by
    simp
  rw [← hcoe, ← isMinimalZFFinsetBool_eq_true_iff]
  decide

/-- **Example 2.28** (`main.tex:752`): $\overline{Z}(G) = 3$ for `zfPolyCounterexampleG`. -/
theorem upperZeroForcingNumber_zfPolyCounterexampleG :
    zfPolyCounterexampleG.upperZeroForcingNumber = 3 := by
  have hle : ∀ S : Finset (Fin 6), isMinimalZFFinsetBool zfPolyCounterexampleG S = true →
      S.card ≤ 3 := by decide
  have hex : isMinimalZFFinsetBool zfPolyCounterexampleG {0, 1, 3} = true := by decide
  refine le_antisymm (zfPolyCounterexampleG.upperZeroForcingNumber_le_iff.mpr fun B hB ↦ ?_) ?_
  · classical
    have hcoe : (B.toFinset : Set (Fin 6)) = B := Set.coe_toFinset B
    rw [← hcoe, Set.ncard_coe_finset]
    exact hle B.toFinset ((isMinimalZFFinsetBool_eq_true_iff _ _).mpr (hcoe.symm ▸ hB))
  · have hmin : zfPolyCounterexampleG.IsMinimalZeroForcingSet
        (({0, 1, 3} : Finset (Fin 6)) : Set (Fin 6)) :=
      (isMinimalZFFinsetBool_eq_true_iff _ _).mp hex
    have hcard : (({0, 1, 3} : Finset (Fin 6)) : Set (Fin 6)).ncard = 3 := by
      rw [Set.ncard_coe_finset]; decide
    exact hcard ▸ hmin.ncard_le_upperZeroForcingNumber

/-- **Example 2.28** (`main.tex:752`): $\overline{Z}(H) = 4$ for `zfPolyCounterexampleH`. -/
theorem upperZeroForcingNumber_zfPolyCounterexampleH :
    zfPolyCounterexampleH.upperZeroForcingNumber = 4 := by
  have hle : ∀ S : Finset (Fin 6), isMinimalZFFinsetBool zfPolyCounterexampleH S = true →
      S.card ≤ 4 := by decide
  refine le_antisymm (zfPolyCounterexampleH.upperZeroForcingNumber_le_iff.mpr fun B hB ↦ ?_) ?_
  · classical
    have hcoe : (B.toFinset : Set (Fin 6)) = B := Set.coe_toFinset B
    rw [← hcoe, Set.ncard_coe_finset]
    exact hle B.toFinset ((isMinimalZFFinsetBool_eq_true_iff _ _).mpr (hcoe.symm ▸ hB))
  · have hcard : ({1, 2, 3, 4} : Set (Fin 6)).ncard = 4 := by
      have hcoe : (({1, 2, 3, 4} : Finset (Fin 6)) : Set (Fin 6)) =
          ({1, 2, 3, 4} : Set (Fin 6)) := by simp
      rw [← hcoe, Set.ncard_coe_finset]; decide
    have hmin := isMinimalZeroForcingSet_zfPolyCounterexampleH_clique
    exact hcard ▸ hmin.ncard_le_upperZeroForcingNumber

/-- Despite having equal zero forcing polynomials, `zfPolyCounterexampleG` and
`zfPolyCounterexampleH` have distinct upper zero forcing numbers (`3 ≠ 4`). -/
theorem upperZeroForcingNumber_zfPolyCounterexampleG_ne_H :
    zfPolyCounterexampleG.upperZeroForcingNumber ≠
      zfPolyCounterexampleH.upperZeroForcingNumber := by
  rw [upperZeroForcingNumber_zfPolyCounterexampleG, upperZeroForcingNumber_zfPolyCounterexampleH]
  omega

/-- **Example 2.28** (`\label{fig:TAR-zfpoly}`, `main.tex:752`):
`zfPolyCounterexampleG` and `zfPolyCounterexampleH` have non-isomorphic zero forcing TAR
reconfiguration graphs ($\mathscr{Z}^{\mathrm{TAR}}(G) \not\cong \mathscr{Z}^{\mathrm{TAR}}(H)$),
establishing that the converse to Corollary 2.27 fails. -/
theorem isEmpty_ztar_zfPolyCounterexampleG_iso_H :
    IsEmpty (ztar zfPolyCounterexampleG ≃g ztar zfPolyCounterexampleH) := by
  refine ⟨fun e ↦ upperZeroForcingNumber_zfPolyCounterexampleG_ne_H ?_⟩
  have h := zeroForcingParam.natCard_and_upperXNumber_eq_of_xtar_iso
    not_isIsolated_zfPolyCounterexampleG not_isIsolated_zfPolyCounterexampleH e
  simpa using h.2

/-- The graphs `zfPolyCounterexampleG` and `zfPolyCounterexampleH` are non-isomorphic. -/
theorem isEmpty_zfPolyCounterexampleG_iso_H :
    IsEmpty (zfPolyCounterexampleG ≃g zfPolyCounterexampleH) :=
  ⟨fun e ↦ upperZeroForcingNumber_zfPolyCounterexampleG_ne_H e.upperZeroForcingNumber_eq⟩

end PolynomialCounterexample

/-! ### 6. Proposition 2.30: Non-Uniqueness on Chorded Cycles $C_n + uv$ -/

section ChordedCycleTar

/-- For any two distinct nonadjacent vertices `u, v` of `cycleGraph n`, `cycleGraph n` and
`addEdge (cycleGraph n) u v` are not isomorphic. -/
theorem isEmpty_cycleGraph_iso_addEdge {n : ℕ} {u v : Fin n} (huv : u ≠ v)
    (hnadj : ¬ (cycleGraph n).Adj u v) :
    IsEmpty (cycleGraph n ≃g addEdge (cycleGraph n) u v) :=
  ⟨fun e ↦ not_nonempty_iso_addEdge_of_not_adj huv hnadj ⟨e.symm⟩⟩

/-- **Proposition 2.30** (`\label{p:Cn+e}`, `main.tex:769–774`):
for `4 ≤ n` and any `u, v : Fin n`, the identity map on vertex subsets defines an isomorphism
$\mathscr{Z}^{\mathrm{TAR}}(C_n) \cong \mathscr{Z}^{\mathrm{TAR}}(C_n + uv)$. -/
def ztarCycleGraphAddEdgeIso {n : ℕ} (hn : 4 ≤ n) (u v : Fin n) :
    ztar (cycleGraph n) ≃g ztar (addEdge (cycleGraph n) u v) where
  toFun S := ⟨S.1, (isZeroForcingSet_addEdge_cycleGraph_iff (by omega)).mpr S.2⟩
  invFun S := ⟨S.1, (isZeroForcingSet_addEdge_cycleGraph_iff (by omega)).mp S.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := by simp [ztar_adj]

@[simp]
lemma ztarCycleGraphAddEdgeIso_val {n : ℕ} (hn : 4 ≤ n) (u v : Fin n)
    (S : {A : Set (Fin n) // (cycleGraph n).IsZeroForcingSet A}) :
    (ztarCycleGraphAddEdgeIso hn u v S).1 = S.1 := by exact rfl

/-- **Proposition 2.30** (`\label{p:Cn+e}`, `main.tex:769–774`):
for `4 ≤ n` and nonadjacent `u ≠ v`, `cycleGraph n` and `addEdge (cycleGraph n) u v` are
non-isomorphic isolate-free graphs with isomorphic zero forcing TAR graphs. -/
theorem cycleGraph_addEdge_nonunique_ztar {n : ℕ} (hn : 4 ≤ n) {u v : Fin n}
    (huv : u ≠ v) (hnadj : ¬ (cycleGraph n).Adj u v) :
    IsEmpty (cycleGraph n ≃g addEdge (cycleGraph n) u v) ∧
      Nonempty (ztar (cycleGraph n) ≃g ztar (addEdge (cycleGraph n) u v)) :=
  ⟨isEmpty_cycleGraph_iso_addEdge huv hnadj, ⟨ztarCycleGraphAddEdgeIso hn u v⟩⟩

end ChordedCycleTar

end Papers.arxiv_2205_09668
