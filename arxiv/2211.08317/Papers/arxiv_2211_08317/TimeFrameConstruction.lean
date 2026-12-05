module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan Chajda, Helmut Länger, "The logic of
   quantum mechanics incorporating time dimension", arXiv:2211.08317,
   https://arxiv.org/abs/2211.08317. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Logic.NonClassical.TenseDynamicAlgebra
public import Papers.arxiv_2211_08317.DynamicPairs
public import Papers.arxiv_2211_08317.ExampleLattice

/-!
# Construction of the Time Frame from Given Tense Operators

This module formalizes Section 5 (`A construction of the time frame`) of Ivan Chajda and Helmut
Länger, *"The logic of quantum mechanics incorporating time dimension"* (`arXiv:2211.08317`),
including all theorems, corollaries, remarks, and the final 15-element extended-frame example.

## Main declarations

- `Papers.«arxiv-2211.08317».induced_tensePF_le_thm8`,
  `Papers.«arxiv-2211.08317».le_induced_tenseHG_thm9`,
  `Papers.«arxiv-2211.08317».induced_tense_bounds_cor1`: Theorems `\ref{th8}`, `\ref{th9}`, and
  Corollary `\ref{cor1}` (`P* ≤ P`, `F* ≤ F`, `H ≤ H*`, `G ≤ G*`).
- `Papers.«arxiv-2211.08317».induced_tense_dynamic_and_sasaki_remark5_5`: Remark 5.5 verifying
  that `(L, P*, F*, H*, G*)` forms a dynamic algebra and satisfies Theorems `\ref{th6}` and
  `\ref{th7}` whenever `P*, F*, H*, G*` are induced by the bidirectionally serial (or reflexive)
  induced relation `R`.
- `Papers.«arxiv-2211.08317».inducedRel_of_tense_eq_thm4`,
  `Papers.«arxiv-2211.08317».tense_induced_iff_fixed_point_remark5_7`: Theorem `\ref{th4}`
  (`R = R*` on a nontrivial complete lattice `L`) and Remark 5.7 (characterizing operators
  induced by some time frame via `P* = P`, `F* = F`, `H* = H`, `G* = G`).
- `Papers.«arxiv-2211.08317».ExtendedTime`, `Papers.«arxiv-2211.08317».extendedRelPF`,
  `Papers.«arxiv-2211.08317».extendPropPF`, `Papers.«arxiv-2211.08317».extended_frame_PF_thm3`,
  `Papers.«arxiv-2211.08317».extendPropHG`, `Papers.«arxiv-2211.08317».extended_frame_HG_thm5_9`:
  extended time set `T̄ = (T × {1}) ⊔ T ⊔ (T × {2})`, extended relation `R̄`, Theorem `\ref{th3}`,
  and the unlabelled dual Theorem 5.9 recovering `P, F` and `H, G` as restrictions of `P̄, F̄`
  and `H̄, Ḡ` on `T`.
- `Papers.«arxiv-2211.08317».ex5_10_barR_restrict_eq`,
  `Papers.«arxiv-2211.08317».ex5_10_extend_ex1P_eq`,
  `Papers.«arxiv-2211.08317».ex5_10_barP_eq`,
  `Papers.«arxiv-2211.08317».ex5_10_barF_eq`: full 15-column explicit verification of the final
  example (Section 5, `main.tex:669-693`) for `L10` and `T = Fin 5`.

## Source correspondence

- `main.tex`: definitions `R₁, R₂, R₃` (`main.tex:489-495`),
  Theorem `\ref{th8}` (`main.tex:501-503`), Theorem `\ref{th9}` (`main.tex:515-517`), Corollary
  `\ref{cor1}` (`main.tex:521-523`), Remark 5.5 (`main.tex:577-579`, cf. `main.tex:497`),
  Theorem `\ref{th4}` (`main.tex:583-585`), Remark 5.7 (`main.tex:609-611`), equations
  `(\ref{equ2})`–`(\ref{equ3})` and Theorem `\ref{th3}` (`main.tex:614-638`), Theorem 5.9
  (`main.tex:651-667`), and Example 5.10 (`main.tex:669-693`).

## Formalization notes

- Remark 5.5 (`main.tex:577-579`, and the related remark at `main.tex:497`) asserts without
  seriality or reflexivity hypotheses on `P, F, H, G` that `(L, P*, F*, H*, G*)` induced by
  `R = inducedRel P F H G` forms a dynamic algebra and satisfies Theorems `\ref{th6}` and
  `\ref{th7}` whenever `L` is a complete orthomodular lattice. Both conclusions fail in general
  without extra hypotheses (disproved on `L10` in `remark5_5_unconditional_counterexample`);
  `induced_tense_dynamic_and_sasaki_remark5_5` formalizes the sharp repaired statement under
  `H q ≤ q ≤ P q` and `G q ≤ q ≤ F q` (equivalently reflexivity of `R`). See
  `README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2211_08317

open QuantumLogic

section InducedOperatorsBounds

variable {T L : Type*} [CompleteLattice L]

/-- Given operators `P, F : (T → L) → (T → L)` on a complete lattice `L`, let
`R = TenseAlgebra.inducedRelPF P F` and let `P* = R.tenseP`, `F* = R.tenseF`. Then `P* ≤ P` and
`F* ≤ F` pointwise on `T → L`. -/
theorem induced_tensePF_le_thm8 (P F : (T → L) → (T → L)) (q : T → L) :
    (TenseAlgebra.inducedRelPF P F).tenseP q ≤ P q ∧
      (TenseAlgebra.inducedRelPF P F).tenseF q ≤ F q := by
  refine ⟨fun s ↦ SetRel.tenseP_le_iff.mpr fun t hts ↦ ?_,
    fun s ↦ SetRel.tenseF_le_iff.mpr fun t hst ↦ ?_⟩
  · exact (hts q).1
  · exact (hst q).2

/-- Given operators `H, G : (T → L) → (T → L)` on a complete lattice `L`, let
`R = TenseAlgebra.inducedRelHG H G` and let `H* = R.tenseH`, `G* = R.tenseG`. Then `H ≤ H*` and
`G ≤ G*` pointwise on `T → L`. -/
theorem le_induced_tenseHG_thm9 (H G : (T → L) → (T → L)) (q : T → L) :
    H q ≤ (TenseAlgebra.inducedRelHG H G).tenseH q ∧
      G q ≤ (TenseAlgebra.inducedRelHG H G).tenseG q := by
  refine ⟨fun s ↦ SetRel.le_tenseH_iff.mpr fun t hts ↦ ?_,
    fun s ↦ SetRel.le_tenseG_iff.mpr fun t hst ↦ ?_⟩
  · exact (hts q).1
  · exact (hst q).2

/-- Given operators `P, F, H, G : (T → L) → (T → L)` on a complete lattice `L`, let
`R = TenseAlgebra.inducedRel P F H G` and let `P*, F*, H*, G*` be the tense operators induced by
`(T, R)`. Then `P* ≤ P`, `F* ≤ F`, `H ≤ H*`, and `G ≤ G*`. -/
theorem induced_tense_bounds_cor1 (P F H G : (T → L) → (T → L)) (q : T → L) :
    let R := TenseAlgebra.inducedRel P F H G
    R.tenseP q ≤ P q ∧ R.tenseF q ≤ F q ∧ H q ≤ R.tenseH q ∧ G q ≤ R.tenseG q := by
  refine ⟨fun s ↦ SetRel.tenseP_le_iff.mpr fun t hts ↦ ?_,
    fun s ↦ SetRel.tenseF_le_iff.mpr fun t hst ↦ ?_,
    fun s ↦ SetRel.le_tenseH_iff.mpr fun t hts ↦ ?_,
    fun s ↦ SetRel.le_tenseG_iff.mpr fun t hst ↦ ?_⟩
  · exact (TenseAlgebra.mem_inducedRel_iff.mp hts q).1
  · exact (TenseAlgebra.mem_inducedRel_iff.mp hst q).2.1
  · exact (TenseAlgebra.mem_inducedRel_iff.mp hts q).2.2.1
  · exact (TenseAlgebra.mem_inducedRel_iff.mp hst q).2.2.2

/-- For operators `P, F, H, G` on a complete orthomodular lattice `L` satisfying `H q ≤ q ≤ P q`
and `G q ≤ q ≤ F q` (so `R = TenseAlgebra.inducedRel P F H G` is reflexive and bidirectionally
serial), `(L, P*, F*, H*, G*)` forms a dynamic algebra and `P*, F*, H*, G*` satisfy the Sasaki
conjunction/implication equivalence and all eight mixed Sasaki-tense inequalities. -/
theorem induced_tense_dynamic_and_sasaki_remark5_5 {L : Type*} [CompleteOrthomodularLattice L]
    (P F H G : (T → L) → (T → L))
    (hsand : ∀ q : T → L, H q ≤ q ∧ q ≤ P q ∧ G q ≤ q ∧ q ≤ F q) :
    let R := TenseAlgebra.inducedRel P F H G
    R.IsRefl ∧
      TenseAlgebra.IsDynamicAlgebra (L := L) R.tenseP R.tenseF R.tenseH R.tenseG ∧
      (∀ A : (T → L) → (T → L),
        A = R.tenseP ∨ A = R.tenseF ∨ A = R.tenseH ∨ A = R.tenseG →
          ((∀ x y : T → L,
              Ortholattice.sasakiProj (A y) (A x) ≤ A (Ortholattice.sasakiProj y x)) ↔
            (∀ x y : T → L,
              A (Ortholattice.sasakiHook x y) ≤ Ortholattice.sasakiHook (A x) (A y)))) ∧
      (∀ (A A₁ A₂ B B₁ B₂ : (T → L) → (T → L)),
        (A = R.tenseP ∨ A = R.tenseF) →
        (A₁ = R.tenseP ∨ A₁ = R.tenseF) →
        (A₂ = R.tenseP ∨ A₂ = R.tenseF) →
        (B = R.tenseH ∨ B = R.tenseG) →
        (B₁ = R.tenseH ∨ B₁ = R.tenseG) →
        (B₂ = R.tenseH ∨ B₂ = R.tenseG) →
        ∀ p q : T → L,
          (p ≤ Ortholattice.sasakiHook q (A₁ (Ortholattice.sasakiProj q (A₂ p)))) ∧
            (B (Ortholattice.sasakiProj q p) ≤ Ortholattice.sasakiProj q (A p)) ∧
            (B p ≤ Ortholattice.sasakiHook q (A (Ortholattice.sasakiProj q p))) ∧
            (B₁ (Ortholattice.sasakiProj q (B₂ p)) ≤ Ortholattice.sasakiProj q p) ∧
            (Ortholattice.sasakiHook p q ≤ A₁ (Ortholattice.sasakiHook p (A₂ q))) ∧
            (Ortholattice.sasakiProj p (B (Ortholattice.sasakiHook p q)) ≤ A q) ∧
            (Ortholattice.sasakiHook p (B q) ≤ A (Ortholattice.sasakiHook p q)) ∧
            (Ortholattice.sasakiProj p (B₁ (Ortholattice.sasakiHook p (B₂ q))) ≤ q)) := by
  intro R
  have hrefl : R.IsRefl :=
    ⟨fun s ↦ TenseAlgebra.mem_inducedRel_iff.mpr fun q ↦
      ⟨(hsand q).2.1 s, (hsand q).2.2.2 s, (hsand q).1 s, (hsand q).2.2.1 s⟩⟩
  have hser : R.IsBidirectionalSerial :=
    @SetRel.isBidirectionalSerial_of_isRefl T R hrefl
  exact ⟨hrefl, SetRel.tense_isDynamicAlgebra (L := L) hser,
    fun A hA ↦ tense_sasaki_equiv_thm6 (T := T) (L := L) (R := R) A hA,
    fun A A₁ A₂ B B₁ B₂ hA hA₁ hA₂ hB hB₁ hB₂ p q ↦
      @tense_sasaki_mixed_thm7 T L _ R hrefl A A₁ A₂ B B₁ B₂ hA hA₁ hA₂ hB hB₁ hB₂ p q⟩

/-- If `P, F, H, G` are induced by a time frame `(T, R)` over a nontrivial complete lattice `L`,
and `R*` is the relation induced by `(P, F, H, G)`, then `R = R*`, and hence the tense operators
induced by `(T, R*)` coincide with `P, F, H, G`. -/
theorem inducedRel_of_tense_eq_thm4 [Nontrivial L] (R : SetRel T T) :
    let Rstar := TenseAlgebra.inducedRel
      (R.tenseP : (T → L) → (T → L)) R.tenseF R.tenseH R.tenseG
    R = Rstar ∧
      Rstar.tenseP = (R.tenseP : (T → L) → (T → L)) ∧
      Rstar.tenseF = (R.tenseF : (T → L) → (T → L)) ∧
      Rstar.tenseH = (R.tenseH : (T → L) → (T → L)) ∧
      Rstar.tenseG = (R.tenseG : (T → L) → (T → L)) := by
  intro Rstar
  have hEq : R = Rstar := by
    classical
    ext ⟨s, t⟩
    rw [TenseAlgebra.mem_inducedRel_iff]
    constructor
    · intro hst q
      exact ⟨R.le_tenseP hst, R.le_tenseF hst, R.tenseH_le hst, R.tenseG_le hst⟩
    · intro h
      by_contra hnot
      let qs : T → L := fun u ↦ if u = s then ⊤ else ⊥
      have h1 : (⊤ : L) ≤ R.tenseP qs t := by
        simpa [qs] using (h qs).1
      have h2 : R.tenseP qs t ≤ (⊥ : L) := by
        refine SetRel.tenseP_le_iff.mpr fun u hut ↦ ?_
        have hne : u ≠ s := fun hus ↦ hnot (hus ▸ hut)
        simp [qs, hne]
      exact (bot_lt_top : (⊥ : L) < ⊤).not_ge (h1.trans h2)
  refine ⟨hEq, ?_, ?_, ?_, ?_⟩ <;> [rw [← hEq]; rw [← hEq]; rw [← hEq]; rw [← hEq]]

/-- Counterexample showing that without seriality and reflexivity assumptions, operators `P*, F*,
H*, G*` induced by `R = TenseAlgebra.inducedRel P F H G` on the complete orthomodular lattice
`L10` need neither form a dynamic algebra (witnessed by `R₀ = {(0, 1)}` on `Fin 2`) nor satisfy
the mixed reflexive Sasaki-tense inequalities (witnessed even by a bidirectionally serial
dynamic-algebra frame `R₀ = {(0, 1), (1, 2), (2, 0)}` on `Fin 3`). -/
theorem remark5_5_unconditional_counterexample :
    (∃ (R₀ : SetRel (Fin 2) (Fin 2)), R₀.Nonempty ∧
      let P := (R₀.tenseP : (Fin 2 → L10) → Fin 2 → L10)
      let F := (R₀.tenseF : (Fin 2 → L10) → Fin 2 → L10)
      let H := (R₀.tenseH : (Fin 2 → L10) → Fin 2 → L10)
      let G := (R₀.tenseG : (Fin 2 → L10) → Fin 2 → L10)
      let R := TenseAlgebra.inducedRel P F H G
      ¬ TenseAlgebra.IsDynamicAlgebra (L := L10) R.tenseP R.tenseF R.tenseH R.tenseG) ∧
    (∃ (R₀ : SetRel (Fin 3) (Fin 3)), R₀.Nonempty ∧
      let P := (R₀.tenseP : (Fin 3 → L10) → Fin 3 → L10)
      let F := (R₀.tenseF : (Fin 3 → L10) → Fin 3 → L10)
      let H := (R₀.tenseH : (Fin 3 → L10) → Fin 3 → L10)
      let G := (R₀.tenseG : (Fin 3 → L10) → Fin 3 → L10)
      let R := TenseAlgebra.inducedRel P F H G
      TenseAlgebra.IsDynamicAlgebra (L := L10) R.tenseP R.tenseF R.tenseH R.tenseG ∧
      ∃ p q : Fin 3 → L10,
        ¬ (p ≤ Ortholattice.sasakiHook q (R.tenseP (Ortholattice.sasakiProj q (R.tenseP p))))) := by
  constructor
  · let R₀ : SetRel (Fin 2) (Fin 2) := {(0, 1)}
    refine ⟨R₀, ⟨(0, 1), rfl⟩, ?_⟩
    dsimp only
    have hrec := inducedRel_of_tense_eq_thm4 (T := Fin 2) (L := L10) R₀
    rw [hrec.2.1]
    intro hdyn
    have htop : R₀.tenseP (⊤ : Fin 2 → L10) 0 = ⊤ := congrFun hdyn.2.1.1 0
    have hbot : R₀.tenseP (⊤ : Fin 2 → L10) 0 = ⊥ :=
      le_bot_iff.mp (SetRel.tenseP_le_iff.mpr fun t ht ↦ by simp [R₀] at ht)
    exact (bot_ne_top : (⊥ : L10) ≠ ⊤) (hbot.symm.trans htop)
  · let R₀ : SetRel (Fin 3) (Fin 3) := {(0, 1), (1, 2), (2, 0)}
    refine ⟨R₀, ⟨(0, 1), by simp [R₀]⟩, ?_⟩
    dsimp only
    have hrec := inducedRel_of_tense_eq_thm4 (T := Fin 3) (L := L10) R₀
    rw [hrec.2.1, hrec.2.2.1, hrec.2.2.2.1, hrec.2.2.2.2]
    have hser : R₀.IsBidirectionalSerial := by
      refine ⟨fun s ↦ ?_, fun s ↦ ?_⟩
      · fin_cases s
        · exact ⟨2, by simp [R₀]⟩
        · exact ⟨0, by simp [R₀]⟩
        · exact ⟨1, by simp [R₀]⟩
      · fin_cases s
        · exact ⟨1, by simp [R₀]⟩
        · exact ⟨2, by simp [R₀]⟩
        · exact ⟨0, by simp [R₀]⟩
    refine ⟨SetRel.tense_isDynamicAlgebra hser, ![⊤, ⊥, ⊥], ⊤, fun hle ↦ ?_⟩
    have h0 := hle 0
    have hPp0 : R₀.tenseP (![⊤, ⊥, ⊥] : Fin 3 → L10) 0 = ⊥ := by
      apply le_bot_iff.mp
      refine SetRel.tenseP_le_iff.mpr fun t ht ↦ ?_
      fin_cases t <;> simp [R₀] at ht ⊢
    have hPPp0 : R₀.tenseP (R₀.tenseP (![⊤, ⊥, ⊥] : Fin 3 → L10)) 0 = ⊥ := by
      apply le_bot_iff.mp
      refine SetRel.tenseP_le_iff.mpr fun t ht ↦ ?_
      fin_cases t <;> simp [R₀] at ht
      dsimp only
      refine SetRel.tenseP_le_iff.mpr fun u hu ↦ ?_
      fin_cases u <;> simp [R₀] at hu ⊢
    have hrhs : Ortholattice.sasakiHook (⊤ : Fin 3 → L10)
        (R₀.tenseP (Ortholattice.sasakiProj (⊤ : Fin 3 → L10)
          (R₀.tenseP (![⊤, ⊥, ⊥] : Fin 3 → L10)))) 0 = (⊥ : L10) := by
      rw [Ortholattice.sasakiHook_top_left, Ortholattice.sasakiProj_top_left, hPPp0]
    change (⊤ : L10) ≤ _ at h0
    rw [hrhs] at h0
    exact (bot_lt_top : (⊥ : L10) < ⊤).not_ge h0

/-- Given arbitrary tense operators `P, F, H, G : (T → L) → (T → L)` on a nontrivial complete
lattice `L`, let `R = TenseAlgebra.inducedRel P F H G` and `P*, F*, H*, G*` be the operators
induced by `(T, R)`. Then `P, F, H, G` are induced by *some* time frame `(T, R₀)` if and only if
`P* = P`, `F* = F`, `H* = H`, and `G* = G`. -/
theorem tense_induced_iff_fixed_point_remark5_7 [Nontrivial L]
    (P F H G : (T → L) → (T → L)) :
    let R := TenseAlgebra.inducedRel P F H G
    (∃ R₀ : SetRel T T,
        P = R₀.tenseP ∧ F = R₀.tenseF ∧ H = R₀.tenseH ∧ G = R₀.tenseG) ↔
      R.tenseP = P ∧ R.tenseF = F ∧ R.tenseH = H ∧ R.tenseG = G := by
  intro R
  constructor
  · rintro ⟨R₀, rfl, rfl, rfl, rfl⟩
    exact (inducedRel_of_tense_eq_thm4 (T := T) (L := L) R₀).2
  · rintro ⟨hP, hF, hH, hG⟩
    exact ⟨R, hP.symm, hF.symm, hH.symm, hG.symm⟩

end InducedOperatorsBounds

/-! ### Extended Time Frame Construction (`T̄ = T₁ ⊔ T ⊔ T₂`) -/

section ExtendedTimeFrame

/-- Extended time set `T̄ = (T × {1}) ∪ T ∪ (T × {2})`, represented disjointly via its three
components: `past t` representing `(t, 1) ∈ T₁`, `present t` representing `t ∈ T`, and
`future t` representing `(t, 2) ∈ T₂`. -/
inductive ExtendedTime (T : Type*) : Type _
  /-- Past parallel copy `(t, 1) ∈ T₁`. -/
  | past (t : T)
  /-- Original time point `t ∈ T`. -/
  | present (t : T)
  /-- Future parallel copy `(t, 2) ∈ T₂`. -/
  | future (t : T)
  deriving DecidableEq

/-- Extended time preference relation `R̄` on `ExtendedTime T`:
`{((s, 1), s) | s ∈ T} ∪ R ∪ {(s, (s, 2)) | s ∈ T}`. -/
def extendedRel {T : Type*} (R : SetRel T T) :
    SetRel (ExtendedTime T) (ExtendedTime T) :=
  {p : ExtendedTime T × ExtendedTime T |
    (∃ s : T, p.1 = ExtendedTime.past s ∧ p.2 = ExtendedTime.present s) ∨
      (∃ s t : T, (s, t) ∈ R ∧ p.1 = ExtendedTime.present s ∧ p.2 = ExtendedTime.present t) ∨
      (∃ s : T, p.1 = ExtendedTime.present s ∧ p.2 = ExtendedTime.future s)}

/-- Definitional unfolding of `extendedRel`. -/
lemma extendedRel_def {T : Type*} (R : SetRel T T) :
    extendedRel R =
      {p : ExtendedTime T × ExtendedTime T |
        (∃ s : T, p.1 = ExtendedTime.past s ∧ p.2 = ExtendedTime.present s) ∨
          (∃ s t : T, (s, t) ∈ R ∧ p.1 = ExtendedTime.present s ∧ p.2 = ExtendedTime.present t) ∨
          (∃ s : T, p.1 = ExtendedTime.present s ∧ p.2 = ExtendedTime.future s)} :=
  rfl

/-- Membership characterization for `extendedRel`. -/
@[simp, grind =]
theorem mem_extendedRel_iff {T : Type*} {R : SetRel T T} {u v : ExtendedTime T} :
    (u, v) ∈ extendedRel R ↔
      (∃ s : T, u = ExtendedTime.past s ∧ v = ExtendedTime.present s) ∨
        (∃ s t : T, (s, t) ∈ R ∧ u = ExtendedTime.present s ∧ v = ExtendedTime.present t) ∨
        (∃ s : T, u = ExtendedTime.present s ∧ v = ExtendedTime.future s) :=
  Iff.rfl

/-- Restriction of `extendedRel R` to `ExtendedTime.present` recovers `R` (`R̄|T = R`). -/
@[grind =]
theorem mem_extendedRel_present_iff {T : Type*} {R : SetRel T T} {s t : T} :
    (ExtendedTime.present s, ExtendedTime.present t) ∈ extendedRel R ↔ (s, t) ∈ R := by
  rw [mem_extendedRel_iff]
  constructor
  · rintro (⟨_, h, _⟩ | ⟨s', t', hst', hs', ht'⟩ | ⟨_, _, h⟩)
    · cases h
    · cases hs'; cases ht'; exact hst'
    · cases h
  · exact fun h ↦ Or.inr (Or.inl ⟨s, t, h, rfl, rfl⟩)

/-- Extended proposition `q̄ : ExtendedTime T → L` for `(P, F)`:
`q̄ (past s) = P q s`, `q̄ (present s) = q s`, `q̄ (future s) = F q s`. -/
def extendPropPF {T L : Type*} (P F : (T → L) → (T → L)) (q : T → L) :
    ExtendedTime T → L
  | ExtendedTime.past s => P q s
  | ExtendedTime.present s => q s
  | ExtendedTime.future s => F q s

/-- Evaluation simp lemmas for `extendPropPF`. -/
@[simp] lemma extendPropPF_past {T L : Type*} (P F : (T → L) → (T → L)) (q : T → L) (s : T) :
    extendPropPF P F q (ExtendedTime.past s) = P q s := rfl
@[simp] lemma extendPropPF_present {T L : Type*} (P F : (T → L) → (T → L)) (q : T → L) (s : T) :
    extendPropPF P F q (ExtendedTime.present s) = q s := rfl
@[simp] lemma extendPropPF_future {T L : Type*} (P F : (T → L) → (T → L)) (q : T → L) (s : T) :
    extendPropPF P F q (ExtendedTime.future s) = F q s := rfl

/-- Extended proposition `q̄ : ExtendedTime T → L` for `(H, G)`:
`q̄ (past s) = H q s`, `q̄ (present s) = q s`, `q̄ (future s) = G q s`. -/
def extendPropHG {T L : Type*} (H G : (T → L) → (T → L)) (q : T → L) :
    ExtendedTime T → L
  | ExtendedTime.past s => H q s
  | ExtendedTime.present s => q s
  | ExtendedTime.future s => G q s

/-- Evaluation simp lemmas for `extendPropHG`. -/
@[simp] lemma extendPropHG_past {T L : Type*} (H G : (T → L) → (T → L)) (q : T → L) (s : T) :
    extendPropHG H G q (ExtendedTime.past s) = H q s := rfl
@[simp] lemma extendPropHG_present {T L : Type*} (H G : (T → L) → (T → L)) (q : T → L) (s : T) :
    extendPropHG H G q (ExtendedTime.present s) = q s := rfl
@[simp] lemma extendPropHG_future {T L : Type*} (H G : (T → L) → (T → L)) (q : T → L) (s : T) :
    extendPropHG H G q (ExtendedTime.future s) = G q s := rfl

/-- For any operators `P, F : (T → L) → (T → L)` on a complete lattice `L`, letting
`R = TenseAlgebra.inducedRelPF P F`, `(T̄, R̄)` be the extended frame, `P̄ = R̄.tenseP`,
`F̄ = R̄.tenseF`, and `q̄ = extendPropPF P F q`, we have `R̄|T = R`, `P̄(q̄)|T = P(q)`, and
`F̄(q̄)|T = F(q)` for all `q : T → L`. -/
theorem extended_frame_PF_thm3 {T L : Type*} [CompleteLattice L]
    (P F : (T → L) → (T → L)) :
    let R := TenseAlgebra.inducedRelPF P F
    let Rbar := extendedRel R
    (∀ s t : T, (ExtendedTime.present s, ExtendedTime.present t) ∈ Rbar ↔ (s, t) ∈ R) ∧
      (∀ q : T → L, ∀ s : T,
        Rbar.tenseP (extendPropPF P F q) (ExtendedTime.present s) = P q s ∧
        Rbar.tenseF (extendPropPF P F q) (ExtendedTime.present s) = F q s) := by
  intro R Rbar
  refine ⟨fun s t ↦ mem_extendedRel_present_iff, fun q s ↦ ⟨?_, ?_⟩⟩
  · apply le_antisymm
    · refine SetRel.tenseP_le_iff.mpr fun u hus ↦ ?_
      rw [mem_extendedRel_iff] at hus
      rcases hus with ⟨s', rfl, hpres⟩ | ⟨t', s', ht's', rfl, hpres⟩ | ⟨_, _, hfut⟩
      · cases hpres
        simp only [extendPropPF_past, le_refl]
      · cases hpres
        simp only [extendPropPF_present]
        exact (ht's' q).1
      · cases hfut
    · have hpast : (ExtendedTime.past s, ExtendedTime.present s) ∈ Rbar :=
        mem_extendedRel_iff.mpr (Or.inl ⟨s, rfl, rfl⟩)
      simpa only [extendPropPF_past] using
        SetRel.le_tenseP (R := Rbar) (q := extendPropPF P F q) hpast
  · apply le_antisymm
    · refine SetRel.tenseF_le_iff.mpr fun u hsu ↦ ?_
      rw [mem_extendedRel_iff] at hsu
      rcases hsu with ⟨s', hpres, _⟩ | ⟨s', t', hs't', hpres, rfl⟩ | ⟨s', hpres, rfl⟩
      · cases hpres
      · cases hpres
        simp only [extendPropPF_present]
        exact (hs't' q).2
      · cases hpres
        simp only [extendPropPF_future, le_refl]
    · have hfut : (ExtendedTime.present s, ExtendedTime.future s) ∈ Rbar :=
        mem_extendedRel_iff.mpr (Or.inr (Or.inr ⟨s, rfl, rfl⟩))
      simpa only [extendPropPF_future] using
        SetRel.le_tenseF (R := Rbar) (q := extendPropPF P F q) hfut

/-- Dual extended-frame realization for `H` and `G`: for `R = TenseAlgebra.inducedRelHG H G`,
`R̄ = extendedRel R`, `H̄ = R̄.tenseH`, `Ḡ = R̄.tenseG`, and `q̄ = extendPropHG H G q`, we have
`R̄|T = R`, `H̄(q̄)|T = H(q)`, and `Ḡ(q̄)|T = G(q)`. -/
theorem extended_frame_HG_thm5_9 {T L : Type*} [CompleteLattice L]
    (H G : (T → L) → (T → L)) :
    let R := TenseAlgebra.inducedRelHG H G
    let Rbar := extendedRel R
    (∀ s t : T, (ExtendedTime.present s, ExtendedTime.present t) ∈ Rbar ↔ (s, t) ∈ R) ∧
      (∀ q : T → L, ∀ s : T,
        Rbar.tenseH (extendPropHG H G q) (ExtendedTime.present s) = H q s ∧
        Rbar.tenseG (extendPropHG H G q) (ExtendedTime.present s) = G q s) := by
  intro R Rbar
  refine ⟨fun s t ↦ mem_extendedRel_present_iff, fun q s ↦ ⟨?_, ?_⟩⟩
  · apply le_antisymm
    · have hpast : (ExtendedTime.past s, ExtendedTime.present s) ∈ Rbar :=
        mem_extendedRel_iff.mpr (Or.inl ⟨s, rfl, rfl⟩)
      simpa only [extendPropHG_past] using
        SetRel.tenseH_le (R := Rbar) (q := extendPropHG H G q) hpast
    · refine SetRel.le_tenseH_iff.mpr fun u hus ↦ ?_
      rw [mem_extendedRel_iff] at hus
      rcases hus with ⟨s', rfl, hpres⟩ | ⟨t', s', ht's', rfl, hpres⟩ | ⟨_, _, hfut⟩
      · cases hpres
        simp only [extendPropHG_past, le_refl]
      · cases hpres
        simp only [extendPropHG_present]
        exact (ht's' q).1
      · cases hfut
  · apply le_antisymm
    · have hfut : (ExtendedTime.present s, ExtendedTime.future s) ∈ Rbar :=
        mem_extendedRel_iff.mpr (Or.inr (Or.inr ⟨s, rfl, rfl⟩))
      simpa only [extendPropHG_future] using
        SetRel.tenseG_le (R := Rbar) (q := extendPropHG H G q) hfut
    · refine SetRel.le_tenseG_iff.mpr fun u hsu ↦ ?_
      rw [mem_extendedRel_iff] at hsu
      rcases hsu with ⟨s', hpres, _⟩ | ⟨s', t', hs't', hpres, rfl⟩ | ⟨s', hpres, rfl⟩
      · cases hpres
      · cases hpres
        simp only [extendPropHG_present]
        exact (hs't' q).2
      · cases hpres
        simp only [extendPropHG_future, le_refl]

end ExtendedTimeFrame

/-! ### Final Example (Section 5, `main.tex:669-693`) -/

section FinalExample

/-- Relation induced by `ex1TimeRel.tenseP` and `ex1TimeRel.tenseF` on `Fin 5 → L10` coincides
with `ex1TimeRel` (`{(s, t) | s ≤ t}`). -/
theorem ex5_10_inducedRelPF_eq :
    TenseAlgebra.inducedRelPF (ex1TimeRel.tenseP : (Fin 5 → L10) → Fin 5 → L10)
      ex1TimeRel.tenseF = ex1TimeRel := by
  ext ⟨s, t⟩
  rw [TenseAlgebra.mem_inducedRelPF_iff, mem_ex1TimeRel_iff]
  constructor
  · intro h
    by_contra hnot
    let qs : Fin 5 → L10 := fun u ↦ if u = s then L10.one else L10.zero
    have h1 : L10.one ≤ ex1TimeRel.tenseP qs t := by
      simpa [qs] using (h qs).1
    have h2 : ex1TimeRel.tenseP qs t ≤ L10.zero := by
      refine SetRel.tenseP_le_iff.mpr fun u hut ↦ ?_
      have hne : u ≠ s := fun hus ↦ hnot (hus ▸ hut)
      simp [qs, hne]
    exact absurd (h1.trans h2) (by decide)
  · intro hst q
    exact ⟨ex1TimeRel.le_tenseP hst, ex1TimeRel.le_tenseF hst⟩

/-- Extended relation `R̄` on `ExtendedTime (Fin 5)` agrees with `ex1TimeRel` on `present`. -/
theorem ex5_10_barR_restrict_eq (s t : Fin 5) :
    (ExtendedTime.present s, ExtendedTime.present t) ∈
      extendedRel (TenseAlgebra.inducedRelPF
        (ex1TimeRel.tenseP : (Fin 5 → L10) → Fin 5 → L10) ex1TimeRel.tenseF) ↔
      s ≤ t := by
  rw [mem_extendedRel_present_iff, ex5_10_inducedRelPF_eq, mem_ex1TimeRel_iff]

/-- Extended proposition `p̄ = extendPropPF ex1TimeRel.tenseP ex1TimeRel.tenseF ex1P`
matches all 15 coordinates across `past`, `present`, and `future`. -/
theorem ex5_10_extend_ex1P_eq :
    let pbar := extendPropPF ex1TimeRel.tenseP ex1TimeRel.tenseF ex1P
    (∀ t : Fin 5, pbar (ExtendedTime.past t) =
        ![L10.c', L10.one, L10.one, L10.one, L10.one] t) ∧
      (∀ t : Fin 5, pbar (ExtendedTime.present t) = ex1P t) ∧
      (∀ t : Fin 5, pbar (ExtendedTime.future t) =
        ![L10.one, L10.one, L10.one, L10.one, L10.b'] t) := by
  refine ⟨fun t ↦ ?_, fun _ ↦ rfl, fun t ↦ ?_⟩
  · simp [extendPropPF_past, ex1P_tenseP_eq]
  · simp [extendPropPF_future, ex1P_tenseF_eq]

/-- Complete 15-column evaluation of `P̄(p̄)` on `ExtendedTime (Fin 5)`:
`[0,0,0,0,0]` on `past`, `[c',1,1,1,1]` on `present`, `[c',b',c',a',b']` on `future`. -/
theorem ex5_10_barP_eq :
    let Rbar := extendedRel (TenseAlgebra.inducedRelPF
      (ex1TimeRel.tenseP : (Fin 5 → L10) → Fin 5 → L10) ex1TimeRel.tenseF)
    let pbar := extendPropPF ex1TimeRel.tenseP ex1TimeRel.tenseF ex1P
    (∀ t : Fin 5, Rbar.tenseP pbar (ExtendedTime.past t) = L10.zero) ∧
      (∀ t : Fin 5, Rbar.tenseP pbar (ExtendedTime.present t) =
        ![L10.c', L10.one, L10.one, L10.one, L10.one] t) ∧
      (∀ t : Fin 5, Rbar.tenseP pbar (ExtendedTime.future t) = ex1P t) := by
  intro Rbar pbar
  have h1 := (extended_frame_PF_thm3 (T := Fin 5) (L := L10)
    ex1TimeRel.tenseP ex1TimeRel.tenseF).2 ex1P
  refine ⟨fun t ↦ ?_, fun t ↦ (h1 t).1.trans (congrFun ex1P_tenseP_eq t), fun t ↦ ?_⟩
  · apply le_bot_iff.mp
    refine SetRel.tenseP_le_iff.mpr fun u hu ↦ ?_
    change (u, ExtendedTime.past t) ∈ Rbar at hu
    rw [mem_extendedRel_iff] at hu
    rcases hu with ⟨_, _, h⟩ | ⟨_, _, _, _, h⟩ | ⟨_, _, h⟩ <;> cases h
  · apply le_antisymm
    · refine SetRel.tenseP_le_iff.mpr fun u hu ↦ ?_
      change (u, ExtendedTime.future t) ∈ Rbar at hu
      rw [mem_extendedRel_iff] at hu
      rcases hu with ⟨_, _, h⟩ | ⟨_, _, _, _, h⟩ | ⟨s, rfl, h⟩
      · cases h
      · cases h
      · cases h; simp only [pbar, extendPropPF_present, le_refl]
    · have hfut : (ExtendedTime.present t, ExtendedTime.future t) ∈ Rbar := by
        change (ExtendedTime.present t, ExtendedTime.future t) ∈ extendedRel _
        exact mem_extendedRel_iff.mpr (Or.inr (Or.inr ⟨t, rfl, rfl⟩))
      simpa only [pbar, extendPropPF_present] using
        SetRel.le_tenseP (R := Rbar) (q := pbar) hfut

/-- Complete 15-column evaluation of `F̄(p̄)` on `ExtendedTime (Fin 5)`:
`[c',b',c',a',b']` on `past`, `[1,1,1,1,b']` on `present`, `[0,0,0,0,0]` on `future`. -/
theorem ex5_10_barF_eq :
    let Rbar := extendedRel (TenseAlgebra.inducedRelPF
      (ex1TimeRel.tenseP : (Fin 5 → L10) → Fin 5 → L10) ex1TimeRel.tenseF)
    let pbar := extendPropPF ex1TimeRel.tenseP ex1TimeRel.tenseF ex1P
    (∀ t : Fin 5, Rbar.tenseF pbar (ExtendedTime.past t) = ex1P t) ∧
      (∀ t : Fin 5, Rbar.tenseF pbar (ExtendedTime.present t) =
        ![L10.one, L10.one, L10.one, L10.one, L10.b'] t) ∧
      (∀ t : Fin 5, Rbar.tenseF pbar (ExtendedTime.future t) = L10.zero) := by
  intro Rbar pbar
  have h1 := (extended_frame_PF_thm3 (T := Fin 5) (L := L10)
    ex1TimeRel.tenseP ex1TimeRel.tenseF).2 ex1P
  refine ⟨fun t ↦ ?_, fun t ↦ (h1 t).2.trans (congrFun ex1P_tenseF_eq t), fun t ↦ ?_⟩
  · apply le_antisymm
    · refine SetRel.tenseF_le_iff.mpr fun u hu ↦ ?_
      change (ExtendedTime.past t, u) ∈ Rbar at hu
      rw [mem_extendedRel_iff] at hu
      rcases hu with ⟨s, h, rfl⟩ | ⟨_, _, _, h, _⟩ | ⟨_, h, _⟩
      · cases h; simp only [pbar, extendPropPF_present, le_refl]
      · cases h
      · cases h
    · have hpast : (ExtendedTime.past t, ExtendedTime.present t) ∈ Rbar := by
        change (ExtendedTime.past t, ExtendedTime.present t) ∈ extendedRel _
        exact mem_extendedRel_iff.mpr (Or.inl ⟨t, rfl, rfl⟩)
      simpa only [pbar, extendPropPF_present] using
        SetRel.le_tenseF (R := Rbar) (q := pbar) hpast
  · apply le_bot_iff.mp
    refine SetRel.tenseF_le_iff.mpr fun u hu ↦ ?_
    change (ExtendedTime.future t, u) ∈ Rbar at hu
    rw [mem_extendedRel_iff] at hu
    rcases hu with ⟨_, h, _⟩ | ⟨_, _, _, h, _⟩ | ⟨_, h, _⟩ <;> cases h

end FinalExample

end Papers.arxiv_2211_08317
