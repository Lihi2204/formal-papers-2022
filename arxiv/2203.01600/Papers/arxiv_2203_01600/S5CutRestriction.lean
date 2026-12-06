module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Agata Ciabattoni, Timo Lang, Revantha
   Ramanayake, "A theory of cut-restriction: first steps", arXiv:2203.01600,
   https://arxiv.org/abs/2203.01600. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_01600.S5Box

import Mathlib.Data.Finset.Basic
import Mathlib.Tactic.Ring

/-!
# Cut-Restriction and the Analytic Cut Property for `S5` (Section 4.1)

This module formalizes the cut-restriction proof of the analytic cut property for the
Ohnishi–Matsumoto sequent calculus `S5` from Section 4.1 (`sec-SF`, lines 1172–1283) of
Ciabattoni, Lang, and Ramanayake (`arXiv:2203.01600`), giving a self-contained cut-restriction
proof of Takano's analytic cut theorem for `S5`:

* `Papers.arxiv_2203_01600.S5.principalCutNeg`, `principalCutAnd`, `principalCutOr`,
  `principalCutImp`, `principalCutBox`: principal cut reductions for all connectives of `S5`.
* `Papers.arxiv_2203_01600.S5.single_nonanalytic_cut_elim` and
  `Papers.arxiv_2203_01600.S5.cut_restriction`: elimination of a single non-analytic cut at the
  root of an `S5` derivation.
* `Papers.arxiv_2203_01600.S5.analytic_cut_property` and
  `Papers.arxiv_2203_01600.S5.hasAnalyticCutProperty`: every provable `S5` sequent admits a
  locally analytic derivation.
* `Papers.arxiv_2203_01600.S5.subformula_property`: every provable `S5` sequent admits a
  derivation with the subformula property.
-/

public section

namespace Papers.arxiv_2203_01600

namespace S5

universe u

variable {α : Type u}

/-! ### Principal cut reductions for `S5` (Section 4.1, line 1197) -/

/-- Principal cut reduction for `¬` in `S5`. -/
def principalCutNeg {Γ Δ : Multiset (Formula α)} {A : Formula α}
    (d₁ : Proof (A ::ₘ Γ) Δ) (d₂ : Proof Γ (A ::ₘ Δ)) : Proof Γ Δ :=
  Proof.cut A d₂ d₁

/-- Principal cut reduction for `∧` in `S5`. -/
def principalCutAnd {Γ Δ : Multiset (Formula α)} {A B : Formula α}
    (d₁ : Proof Γ (A ::ₘ Δ)) (d₂ : Proof Γ (B ::ₘ Δ)) (d₃ : Proof (A ::ₘ B ::ₘ Γ) Δ) :
    Proof Γ Δ :=
  Proof.cut B d₂ (Proof.cut A (d₁.wConsLeft B) d₃)

/-- Principal cut reduction for `∨` in `S5`. -/
def principalCutOr {Γ Δ : Multiset (Formula α)} {A B : Formula α}
    (d₁ : Proof Γ (A ::ₘ B ::ₘ Δ)) (d₂ : Proof (A ::ₘ Γ) Δ) (d₃ : Proof (B ::ₘ Γ) Δ) :
    Proof Γ Δ :=
  Proof.cut B (Proof.cut A d₁ (d₂.wConsRight B)) d₃

/-- Principal cut reduction for classical `⊃` in `S5`. -/
def principalCutImp {Γ Δ : Multiset (Formula α)} {A B : Formula α}
    (d₁ : Proof (A ::ₘ Γ) (B ::ₘ Δ)) (d₂ : Proof Γ (A ::ₘ Δ)) (d₃ : Proof (B ::ₘ Γ) Δ) :
    Proof Γ Δ :=
  Proof.cut B (Proof.cut A ((d₂.wConsRight B).cast rfl (Multiset.cons_swap B A Δ)) d₁) d₃

/-- Principal cut reduction for `□` (`5` against `T`) in `S5`. -/
def principalCutBox {Γ Θ : Multiset (Formula α)} {A : Formula α}
    (d₁ : Proof (Γ.map Formula.box) (A ::ₘ Θ.map Formula.box))
    (d₂ : Proof (A ::ₘ Γ.map Formula.box) (Θ.map Formula.box)) :
    Proof (Γ.map Formula.box) (Θ.map Formula.box) :=
  Proof.cut A d₁ d₂

/-! ### Multiset repetition helper and cut-rank induction -/

private theorem elim_nonanalytic_lt {n : ℕ}
    (ih : ∀ m < n, ∀ {Γ Δ : Multiset (Formula α)} (C : Formula α), C.size = m →
      ∀ (d₁ : Proof Γ (C ::ₘ Δ)) (d₂ : Proof (C ::ₘ Γ) Δ),
        d₁.IsLocallyAnalytic → d₂.IsLocallyAnalytic →
        ∃ d : Proof Γ Δ, d.IsLocallyAnalytic)
    {Γ Δ : Multiset (Formula α)} (d : Proof Γ Δ) (hd : d.AllNonAnalyticLt n) :
    ∃ d' : Proof Γ Δ, d'.IsLocallyAnalytic := by
  induction d with
  | init p => exact ⟨.init p, Proof.isLocallyAnalytic_init p⟩
  | topR => exact ⟨.topR, Proof.isLocallyAnalytic_topR⟩
  | botL => exact ⟨.botL, Proof.isLocallyAnalytic_botL⟩
  | cut A _ _ ih₁ ih₂ =>
    rw [Proof.allNonAnalyticLt_cut_iff] at hd
    obtain ⟨q₁, hq₁⟩ := ih₁ hd.2.1
    obtain ⟨q₂, hq₂⟩ := ih₂ hd.2.2
    rcases hd.1 with hanal | hlt
    · exact ⟨.cut A q₁ q₂,
        (Proof.isLocallyAnalytic_cut_iff A q₁ q₂).mpr ⟨hanal, hq₁, hq₂⟩⟩
    · exact ih A.size hlt A rfl q₁ q₂ hq₁ hq₂
  | w Φ Ψ _ ih₀ =>
    rw [Proof.allNonAnalyticLt_w] at hd
    obtain ⟨q, hq⟩ := ih₀ hd
    exact ⟨.w Φ Ψ q, (Proof.isLocallyAnalytic_w Φ Ψ q).mpr hq⟩
  | contr _ ih₀ =>
    rw [Proof.allNonAnalyticLt_contr] at hd
    obtain ⟨q, hq⟩ := ih₀ hd
    exact ⟨.contr q, (Proof.isLocallyAnalytic_contr q).mpr hq⟩
  | negL _ ih₀ =>
    rw [Proof.allNonAnalyticLt_negL] at hd
    obtain ⟨q, hq⟩ := ih₀ hd
    exact ⟨.negL q, (Proof.isLocallyAnalytic_negL q).mpr hq⟩
  | negR _ ih₀ =>
    rw [Proof.allNonAnalyticLt_negR] at hd
    obtain ⟨q, hq⟩ := ih₀ hd
    exact ⟨.negR q, (Proof.isLocallyAnalytic_negR q).mpr hq⟩
  | andL _ ih₀ =>
    rw [Proof.allNonAnalyticLt_andL] at hd
    obtain ⟨q, hq⟩ := ih₀ hd
    exact ⟨.andL q, (Proof.isLocallyAnalytic_andL q).mpr hq⟩
  | andR _ _ ih₁ ih₂ =>
    rw [Proof.allNonAnalyticLt_andR] at hd
    obtain ⟨q₁, hq₁⟩ := ih₁ hd.1
    obtain ⟨q₂, hq₂⟩ := ih₂ hd.2
    exact ⟨.andR q₁ q₂, (Proof.isLocallyAnalytic_andR q₁ q₂).mpr ⟨hq₁, hq₂⟩⟩
  | orL _ _ ih₁ ih₂ =>
    rw [Proof.allNonAnalyticLt_orL] at hd
    obtain ⟨q₁, hq₁⟩ := ih₁ hd.1
    obtain ⟨q₂, hq₂⟩ := ih₂ hd.2
    exact ⟨.orL q₁ q₂, (Proof.isLocallyAnalytic_orL q₁ q₂).mpr ⟨hq₁, hq₂⟩⟩
  | orR _ ih₀ =>
    rw [Proof.allNonAnalyticLt_orR] at hd
    obtain ⟨q, hq⟩ := ih₀ hd
    exact ⟨.orR q, (Proof.isLocallyAnalytic_orR q).mpr hq⟩
  | impL _ _ ih₁ ih₂ =>
    rw [Proof.allNonAnalyticLt_impL] at hd
    obtain ⟨q₁, hq₁⟩ := ih₁ hd.1
    obtain ⟨q₂, hq₂⟩ := ih₂ hd.2
    exact ⟨.impL q₁ q₂, (Proof.isLocallyAnalytic_impL q₁ q₂).mpr ⟨hq₁, hq₂⟩⟩
  | impR _ ih₀ =>
    rw [Proof.allNonAnalyticLt_impR] at hd
    obtain ⟨q, hq⟩ := ih₀ hd
    exact ⟨.impR q, (Proof.isLocallyAnalytic_impR q).mpr hq⟩
  | boxL _ ih₀ =>
    rw [Proof.allNonAnalyticLt_boxL] at hd
    obtain ⟨q, hq⟩ := ih₀ hd
    exact ⟨.boxL q, (Proof.isLocallyAnalytic_boxL q).mpr hq⟩
  | boxR _ ih₀ =>
    rw [Proof.allNonAnalyticLt_boxR] at hd
    obtain ⟨q, hq⟩ := ih₀ hd
    exact ⟨.boxR q, (Proof.isLocallyAnalytic_boxR q).mpr hq⟩


private theorem exists_subformulaFinset (M : Multiset (Formula α)) :
    ∃ T : Finset (Formula α), ∀ F, F ∈ T ↔ ∃ B ∈ M, F.IsSubformula B := by
  classical
  induction M using Multiset.induction_on with
  | empty =>
    refine ⟨∅, fun F ↦ ?_⟩
    simp only [Finset.notMem_empty, Multiset.notMem_zero, false_and, exists_false]
  | cons B M ih =>
    obtain ⟨T, hT⟩ := ih
    refine ⟨B.subformulas ∪ T, fun F ↦ ?_⟩
    simp only [Finset.mem_union, Formula.mem_subformulas_iff, hT, Multiset.mem_cons]
    constructor
    · rintro (h | ⟨C, hC, hFC⟩)
      · exact ⟨B, Or.inl rfl, h⟩
      · exact ⟨C, Or.inr hC, hFC⟩
    · rintro ⟨C, rfl | hC, hFC⟩
      · exact Or.inl hFC
      · exact Or.inr ⟨C, hC, hFC⟩

private theorem cutFinset {A : Formula α}
    (ih : ∀ m < (Formula.box A).size, ∀ {Γ Δ : Multiset (Formula α)} (C : Formula α),
      C.size = m → ∀ (d₁ : Proof Γ (C ::ₘ Δ)) (d₂ : Proof (C ::ₘ Γ) Δ),
        d₁.IsLocallyAnalytic → d₂.IsLocallyAnalytic →
        ∃ d : Proof Γ Δ, d.IsLocallyAnalytic)
    {Γ Δ : Multiset (Formula α)} (T : Finset (Formula α))
    (hT : ∀ F ∈ T, F.IsBox ∧ F ≠ .box A ∧
      ((Sequent.mk Γ Δ).HasSubformula F ∨ F.IsSubformula (.box A)))
    (hbase : ∀ L R : Multiset (Formula α), Formula.AllBox L → Formula.AllBox R →
      (∀ F ∈ T, F ∈ L ∨ F ∈ R) →
      ∃ q : Proof (Γ + L) (Δ + R), q.IsLocallyAnalytic) :
    ∃ q : Proof Γ Δ, q.IsLocallyAnalytic := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    obtain ⟨q, hq⟩ := hbase 0 0
      (Formula.allBox_iff.mpr fun _ h ↦ (Multiset.notMem_zero _ h).elim)
      (Formula.allBox_iff.mpr fun _ h ↦ (Multiset.notMem_zero _ h).elim)
      (fun _ h ↦ (Finset.notMem_empty _ h).elim)
    refine ⟨q.cast (Multiset.add_zero Γ) (Multiset.add_zero Δ), ?_⟩
    rw [Proof.isLocallyAnalytic_cast]; exact hq
  | @insert F T' hFT' ihT =>
    apply ihT (fun G hG ↦ hT G (Finset.mem_insert_of_mem hG))
    intro L R hL hR hcov
    rcases hT F (Finset.mem_insert_self F T') with ⟨hFbox, hFne, hFsub⟩
    have hL' : Formula.AllBox (F ::ₘ L) := Formula.allBox_iff.mpr fun G hG ↦ by
      rcases Multiset.mem_cons.mp hG with rfl | hG'
      · exact hFbox
      · exact Formula.allBox_iff.mp hL G hG'
    have hR' : Formula.AllBox (F ::ₘ R) := Formula.allBox_iff.mpr fun G hG ↦ by
      rcases Multiset.mem_cons.mp hG with rfl | hG'
      · exact hFbox
      · exact Formula.allBox_iff.mp hR G hG'
    obtain ⟨q₁, hq₁⟩ := hbase L (F ::ₘ R) hL hR' (fun G hG ↦ by
      rcases Finset.mem_insert.mp hG with rfl | hG'
      · exact Or.inr (Multiset.mem_cons_self _ R)
      · rcases hcov G hG' with hGL | hGR
        · exact Or.inl hGL
        · exact Or.inr (Multiset.mem_cons_of_mem hGR))
    obtain ⟨q₂, hq₂⟩ := hbase (F ::ₘ L) R hL' hR (fun G hG ↦ by
      rcases Finset.mem_insert.mp hG with rfl | hG'
      · exact Or.inl (Multiset.mem_cons_self _ L)
      · rcases hcov G hG' with hGL | hGR
        · exact Or.inl (Multiset.mem_cons_of_mem hGL)
        · exact Or.inr hGR)
    let q₁' : Proof (Γ + L) (F ::ₘ (Δ + R)) := q₁.cast rfl (Multiset.add_cons F Δ R)
    let q₂' : Proof (F ::ₘ (Γ + L)) (Δ + R) := q₂.cast (Multiset.add_cons F Γ L) rfl
    have hq₁' : q₁'.IsLocallyAnalytic := by
      dsimp only [q₁']; rw [Proof.isLocallyAnalytic_cast]; exact hq₁
    have hq₂' : q₂'.IsLocallyAnalytic := by
      dsimp only [q₂']; rw [Proof.isLocallyAnalytic_cast]; exact hq₂
    rcases hFsub with hsF | hFA
    · refine ⟨Proof.cut F q₁' q₂', ?_⟩
      rw [Proof.isLocallyAnalytic_cut_iff]
      exact ⟨isAnalyticCut_iff.mpr (Sequent.HasSubformula.mono (Multiset.le_add_right Γ L)
        (Multiset.le_add_right Δ R) hsF), hq₁', hq₂'⟩
    · exact ih F.size (Formula.IsProperSubformula.size_lt
        (Formula.isProperSubformula_iff.mpr ⟨hFA, hFne⟩)) F rfl q₁' q₂' hq₁' hq₂'

private theorem cut_elim_box {A : Formula α}
    (ih : ∀ m < (Formula.box A).size, ∀ {Γ Δ : Multiset (Formula α)} (C : Formula α),
      C.size = m → ∀ (d₁ : Proof Γ (C ::ₘ Δ)) (d₂ : Proof (C ::ₘ Γ) Δ),
        d₁.IsLocallyAnalytic → d₂.IsLocallyAnalytic →
        ∃ d : Proof Γ Δ, d.IsLocallyAnalytic)
    {Γ Δ : Multiset (Formula α)}
    (d₁ : Proof Γ (Formula.box A ::ₘ Δ)) (d₂ : Proof (Formula.box A ::ₘ Γ) Δ)
    (hla₁ : d₁.IsLocallyAnalytic) (hla₂ : d₂.IsLocallyAnalytic)
    (hno : ¬ IsAnalyticCut (.box A) Γ Δ) :
    ∃ d : Proof Γ Δ, d.IsLocallyAnalytic := by
  classical
  obtain ⟨TΓ, hTΓ⟩ := exists_subformulaFinset Γ
  obtain ⟨TΔ, hTΔ⟩ := exists_subformulaFinset Δ
  let T : Finset (Formula α) :=
    (TΓ ∪ TΔ ∪ (Formula.box A).subformulas).filter (fun F ↦ F.IsBox ∧ F ≠ .box A)
  have hTmem : ∀ F, F ∈ T ↔ F.IsBox ∧ F ≠ .box A ∧
      ((Sequent.mk Γ Δ).HasSubformula F ∨ F.IsSubformula (.box A)) := by
    intro F
    simp only [T, Finset.mem_filter, Finset.mem_union, hTΓ, hTΔ, Formula.mem_subformulas_iff,
      Sequent.hasSubformula_iff]
    exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h2, h3, h1⟩, fun ⟨h2, h3, h1⟩ ↦ ⟨h1, h2, h3⟩⟩
  have hnoΓ : ∀ F ∈ Γ, ¬ (Formula.box A).IsSubformula F := fun F hF hsub ↦
    hno (isAnalyticCut_iff.mpr (Sequent.hasSubformula_iff.mpr (Or.inl ⟨F, hF, hsub⟩)))
  have hnoΔ : ∀ F ∈ Δ, ¬ (Formula.box A).IsSubformula F := fun F hF hsub ↦
    hno (isAnalyticCut_iff.mpr (Sequent.hasSubformula_iff.mpr (Or.inr ⟨F, hF, hsub⟩)))
  refine cutFinset ih T (fun F hF ↦ (hTmem F).mp hF) ?_
  intro L R hL hR hcov
  have hcov' : ∀ F : Formula α, F.IsBox → F ≠ .box A →
      ((Sequent.mk Γ Δ).HasSubformula F ∨ F.IsSubformula (.box A)) → F ∈ L ∨ F ∈ R :=
    fun F h1 h2 h3 ↦ hcov F ((hTmem F).mpr ⟨h1, h2, h3⟩)
  have hΩ₁ : Formula.box A ::ₘ Δ = Δ + Multiset.replicate 1 (.box A) := by
    rw [Multiset.replicate_one, Multiset.add_comm, Multiset.singleton_add]
  have hΛ₂ : Formula.box A ::ₘ Γ = Γ + Multiset.replicate 1 (.box A) := by
    rw [Multiset.replicate_one, Multiset.add_comm, Multiset.singleton_add]
  rcases transformLeftBox hL hR hcov' d₁ hla₁ hΩ₁
      (fun F hF ↦ Or.inl (Sequent.hasSubformula_of_mem_lhs hF))
      (fun F hF ↦ Or.inl (Sequent.hasSubformula_of_mem_rhs hF))
      (fun _ ↦ ⟨hnoΓ, hnoΔ⟩) with ⟨q, hq⟩ | ⟨pA, hpA⟩
  · exact elim_nonanalytic_lt ih q hq
  · obtain ⟨q, hq⟩ := transformRightBox hL hR pA hpA d₂ hla₂ hΛ₂ (fun _ ↦ ⟨hnoΓ, hnoΔ⟩)
    exact elim_nonanalytic_lt ih q hq

/-! ### Main cut-restriction and analytic cut theorems for `S5` -/

private theorem single_nonanalytic_cut_elim_aux :
    ∀ n : ℕ, ∀ {Γ Δ : Multiset (Formula α)} (C : Formula α), C.size = n →
      ∀ (d₁ : Proof Γ (C ::ₘ Δ)) (d₂ : Proof (C ::ₘ Γ) Δ),
        d₁.IsLocallyAnalytic → d₂.IsLocallyAnalytic →
        ∃ d : Proof Γ Δ, d.IsLocallyAnalytic := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro Γ Δ C hCsize d₁ d₂ hla₁ hla₂
    by_cases hanal : IsAnalyticCut C Γ Δ
    · exact ⟨Proof.cut C d₁ d₂,
        (Proof.isLocallyAnalytic_cut_iff C d₁ d₂).mpr ⟨hanal, hla₁, hla₂⟩⟩
    · have hnoΓ : ∀ F ∈ Γ, ¬ C.IsSubformula F := fun F hF hsub ↦
        hanal (isAnalyticCut_iff.mpr (Sequent.hasSubformula_iff.mpr (Or.inl ⟨F, hF, hsub⟩)))
      have hnoΔ : ∀ F ∈ Δ, ¬ C.IsSubformula F := fun F hF hsub ↦
        hanal (isAnalyticCut_iff.mpr (Sequent.hasSubformula_iff.mpr (Or.inr ⟨F, hF, hsub⟩)))
      subst hCsize
      cases C with
      | atom p =>
        classical
        have hne := nonempty_of_proof (Proof.cut (.atom p) d₁ d₂)
        have hx : ∃ x : Formula α, x ∈ Γ ∨ x ∈ Δ := by
          rcases hne with hΓne | hΔne
          · obtain ⟨x, hx⟩ := Multiset.exists_mem_of_ne_zero hΓne
            exact ⟨x, Or.inl hx⟩
          · obtain ⟨x, hx⟩ := Multiset.exists_mem_of_ne_zero hΔne
            exact ⟨x, Or.inr hx⟩
        rcases hx with ⟨x, hxmem⟩
        have hΓmap : Γ.map (fun F : Formula α ↦ F.substAtom p x) = Γ := by
          conv_rhs => rw [← Multiset.map_id Γ]
          exact Multiset.map_congr rfl (fun F hF ↦ Formula.substAtom_eq_self (hnoΓ F hF))
        have hΔmap : Δ.map (fun F : Formula α ↦ F.substAtom p x) = Δ := by
          conv_rhs => rw [← Multiset.map_id Δ]
          exact Multiset.map_congr rfl (fun F hF ↦ Formula.substAtom_eq_self (hnoΔ F hF))
        let d₁' : Proof Γ (x ::ₘ Δ) :=
          (d₁.substAtom p x).cast hΓmap
            (show (Formula.atom p ::ₘ Δ).map (fun F : Formula α ↦ F.substAtom p x) = x ::ₘ Δ by
              rw [Multiset.map_cons, Formula.substAtom_atom_self, hΔmap])
        let d₂' : Proof (x ::ₘ Γ) Δ :=
          (d₂.substAtom p x).cast
            (show (Formula.atom p ::ₘ Γ).map (fun F : Formula α ↦ F.substAtom p x) = x ::ₘ Γ by
              rw [Multiset.map_cons, Formula.substAtom_atom_self, hΓmap])
            hΔmap
        have hd₁' : d₁'.IsLocallyAnalytic := by
          dsimp only [d₁']
          rw [Proof.isLocallyAnalytic_cast]; exact Proof.isLocallyAnalytic_substAtom p x hla₁
        have hd₂' : d₂'.IsLocallyAnalytic := by
          dsimp only [d₂']
          rw [Proof.isLocallyAnalytic_cast]; exact Proof.isLocallyAnalytic_substAtom p x hla₂
        have hxanal : IsAnalyticCut x Γ Δ := by
          rw [isAnalyticCut_iff]
          rcases hxmem with hxΓ | hxΔ
          · exact Sequent.hasSubformula_of_mem_lhs hxΓ
          · exact Sequent.hasSubformula_of_mem_rhs hxΔ
        exact ⟨Proof.cut x d₁' d₂',
          (Proof.isLocallyAnalytic_cut_iff x d₁' d₂').mpr ⟨hxanal, hd₁', hd₂'⟩⟩
      | top =>
        have hΛ₂ : Formula.top ::ₘ Γ = Γ + Multiset.replicate 1 .top := by
          rw [Multiset.replicate_one, Multiset.add_comm, Multiset.singleton_add]
        obtain ⟨q, hq⟩ := substAntNonBox NonBoxAntMode.top d₂ hla₂ hΛ₂ (fun _ ↦ ⟨hnoΓ, hnoΔ⟩)
        let q' : Proof Γ Δ :=
          q.cast (by rw [repM_zero_right, Multiset.add_zero])
            (by rw [repM_zero_right, Multiset.add_zero])
        have hq' : q'.AllNonAnalyticLt (Formula.top (α := α)).size := by
          dsimp only [q']; rw [Proof.allNonAnalyticLt_cast]; exact hq
        exact elim_nonanalytic_lt ih q' hq'
      | bot =>
        have hΩ₁ : Formula.bot ::ₘ Δ = Δ + Multiset.replicate 1 .bot := by
          rw [Multiset.replicate_one, Multiset.add_comm, Multiset.singleton_add]
        obtain ⟨q, hq⟩ := substSucNonBox NonBoxSucMode.bot d₁ hla₁ hΩ₁ (fun _ ↦ ⟨hnoΓ, hnoΔ⟩)
        let q' : Proof Γ Δ :=
          q.cast (by rw [repM_zero_right, Multiset.add_zero])
            (by rw [repM_zero_right, Multiset.add_zero])
        have hq' : q'.AllNonAnalyticLt (Formula.bot (α := α)).size := by
          dsimp only [q']; rw [Proof.allNonAnalyticLt_cast]; exact hq
        exact elim_nonanalytic_lt ih q' hq'
      | neg A =>
        have hΩ₁ : Formula.neg A ::ₘ Δ = Δ + Multiset.replicate 1 (.neg A) := by
          rw [Multiset.replicate_one, Multiset.add_comm, Multiset.singleton_add]
        have hΛ₂ : Formula.neg A ::ₘ Γ = Γ + Multiset.replicate 1 (.neg A) := by
          rw [Multiset.replicate_one, Multiset.add_comm, Multiset.singleton_add]
        obtain ⟨q₁, hq₁⟩ := substSucNonBox (NonBoxSucMode.neg A) d₁ hla₁ hΩ₁ (fun _ ↦ ⟨hnoΓ, hnoΔ⟩)
        obtain ⟨q₂, hq₂⟩ := substAntNonBox (NonBoxAntMode.neg A) d₂ hla₂ hΛ₂ (fun _ ↦ ⟨hnoΓ, hnoΔ⟩)
        let p₁ : Proof (A ::ₘ Γ) Δ :=
          q₁.cast (by rw [repM_succ, repM_zero, Multiset.zero_add, Multiset.add_comm,
              Multiset.singleton_add])
            (by rw [repM_zero_right, Multiset.add_zero])
        let p₂ : Proof Γ (A ::ₘ Δ) :=
          q₂.cast (by rw [repM_zero_right, Multiset.add_zero])
            (by rw [repM_succ, repM_zero, Multiset.zero_add, Multiset.add_comm,
              Multiset.singleton_add])
        have hp₁ : p₁.AllNonAnalyticLt (Formula.neg A).size := by
          dsimp only [p₁]; rw [Proof.allNonAnalyticLt_cast]; exact hq₁
        have hp₂ : p₂.AllNonAnalyticLt (Formula.neg A).size := by
          dsimp only [p₂]; rw [Proof.allNonAnalyticLt_cast]; exact hq₂
        exact elim_nonanalytic_lt ih (Proof.cut A p₂ p₁)
          ((Proof.allNonAnalyticLt_cut_iff A p₂ p₁).mpr
            ⟨Or.inr (by simp only [Formula.size_neg]; omega), hp₂, hp₁⟩)
      | and A B =>
        have hΩ₁ : Formula.and A B ::ₘ Δ = Δ + Multiset.replicate 1 (.and A B) := by
          rw [Multiset.replicate_one, Multiset.add_comm, Multiset.singleton_add]
        have hΛ₂ : Formula.and A B ::ₘ Γ = Γ + Multiset.replicate 1 (.and A B) := by
          rw [Multiset.replicate_one, Multiset.add_comm, Multiset.singleton_add]
        obtain ⟨qA, hqA⟩ :=
          substSucNonBox (NonBoxSucMode.andLeft A B) d₁ hla₁ hΩ₁ (fun _ ↦ ⟨hnoΓ, hnoΔ⟩)
        obtain ⟨qB, hqB⟩ :=
          substSucNonBox (NonBoxSucMode.andRight A B) d₁ hla₁ hΩ₁ (fun _ ↦ ⟨hnoΓ, hnoΔ⟩)
        obtain ⟨qAB, hqAB⟩ :=
          substAntNonBox (NonBoxAntMode.and A B) d₂ hla₂ hΛ₂ (fun _ ↦ ⟨hnoΓ, hnoΔ⟩)
        let pA : Proof Γ (A ::ₘ Δ) :=
          qA.cast (by rw [repM_zero_right, Multiset.add_zero])
            (by rw [repM_succ, repM_zero, Multiset.zero_add, Multiset.add_comm,
              Multiset.singleton_add])
        let pB : Proof Γ (B ::ₘ Δ) :=
          qB.cast (by rw [repM_zero_right, Multiset.add_zero])
            (by rw [repM_succ, repM_zero, Multiset.zero_add, Multiset.add_comm,
              Multiset.singleton_add])
        let pAB : Proof (A ::ₘ B ::ₘ Γ) Δ :=
          qAB.cast (by rw [repM_succ, repM_zero, Multiset.zero_add, Multiset.add_comm,
              Multiset.cons_add, Multiset.singleton_add])
            (by rw [repM_zero_right, Multiset.add_zero])
        have hpA : pA.AllNonAnalyticLt (Formula.and A B).size := by
          dsimp only [pA]; rw [Proof.allNonAnalyticLt_cast]; exact hqA
        have hpB : pB.AllNonAnalyticLt (Formula.and A B).size := by
          dsimp only [pB]; rw [Proof.allNonAnalyticLt_cast]; exact hqB
        have hpAB : pAB.AllNonAnalyticLt (Formula.and A B).size := by
          dsimp only [pAB]; rw [Proof.allNonAnalyticLt_cast]; exact hqAB
        have hpAw : (pA.wConsLeft B).AllNonAnalyticLt (Formula.and A B).size :=
          Proof.allNonAnalyticLt_wConsLeft B hpA
        let comb : Proof Γ Δ := principalCutAnd pA pB pAB
        have hcomb : comb.AllNonAnalyticLt (Formula.and A B).size := by
          dsimp only [comb, principalCutAnd]
          rw [Proof.allNonAnalyticLt_cut_iff, Proof.allNonAnalyticLt_cut_iff]
          exact ⟨Or.inr (by simp only [Formula.size_and]; omega), hpB,
            Or.inr (by simp only [Formula.size_and]; omega), hpAw, hpAB⟩
        exact elim_nonanalytic_lt ih comb hcomb
      | or A B =>
        have hΩ₁ : Formula.or A B ::ₘ Δ = Δ + Multiset.replicate 1 (.or A B) := by
          rw [Multiset.replicate_one, Multiset.add_comm, Multiset.singleton_add]
        have hΛ₂ : Formula.or A B ::ₘ Γ = Γ + Multiset.replicate 1 (.or A B) := by
          rw [Multiset.replicate_one, Multiset.add_comm, Multiset.singleton_add]
        obtain ⟨qAB, hqAB⟩ :=
          substSucNonBox (NonBoxSucMode.or A B) d₁ hla₁ hΩ₁ (fun _ ↦ ⟨hnoΓ, hnoΔ⟩)
        obtain ⟨qA, hqA⟩ :=
          substAntNonBox (NonBoxAntMode.orLeft A B) d₂ hla₂ hΛ₂ (fun _ ↦ ⟨hnoΓ, hnoΔ⟩)
        obtain ⟨qB, hqB⟩ :=
          substAntNonBox (NonBoxAntMode.orRight A B) d₂ hla₂ hΛ₂ (fun _ ↦ ⟨hnoΓ, hnoΔ⟩)
        let pAB : Proof Γ (A ::ₘ B ::ₘ Δ) :=
          qAB.cast (by rw [repM_zero_right, Multiset.add_zero])
            (by rw [repM_succ, repM_zero, Multiset.zero_add, Multiset.add_comm,
              Multiset.cons_add, Multiset.singleton_add])
        let pA : Proof (A ::ₘ Γ) Δ :=
          qA.cast (by rw [repM_succ, repM_zero, Multiset.zero_add, Multiset.add_comm,
              Multiset.singleton_add])
            (by rw [repM_zero_right, Multiset.add_zero])
        let pB : Proof (B ::ₘ Γ) Δ :=
          qB.cast (by rw [repM_succ, repM_zero, Multiset.zero_add, Multiset.add_comm,
              Multiset.singleton_add])
            (by rw [repM_zero_right, Multiset.add_zero])
        have hpAB : pAB.AllNonAnalyticLt (Formula.or A B).size := by
          dsimp only [pAB]; rw [Proof.allNonAnalyticLt_cast]; exact hqAB
        have hpA : pA.AllNonAnalyticLt (Formula.or A B).size := by
          dsimp only [pA]; rw [Proof.allNonAnalyticLt_cast]; exact hqA
        have hpB : pB.AllNonAnalyticLt (Formula.or A B).size := by
          dsimp only [pB]; rw [Proof.allNonAnalyticLt_cast]; exact hqB
        have hpAw : (pA.wConsRight B).AllNonAnalyticLt (Formula.or A B).size :=
          Proof.allNonAnalyticLt_wConsRight B hpA
        let comb : Proof Γ Δ := principalCutOr pAB pA pB
        have hcomb : comb.AllNonAnalyticLt (Formula.or A B).size := by
          dsimp only [comb, principalCutOr]
          rw [Proof.allNonAnalyticLt_cut_iff, Proof.allNonAnalyticLt_cut_iff]
          exact ⟨Or.inr (by simp only [Formula.size_or]; omega),
            ⟨Or.inr (by simp only [Formula.size_or]; omega), hpAB, hpAw⟩, hpB⟩
        exact elim_nonanalytic_lt ih comb hcomb
      | imp A B =>
        have hΩ₁ : Formula.imp A B ::ₘ Δ = Δ + Multiset.replicate 1 (.imp A B) := by
          rw [Multiset.replicate_one, Multiset.add_comm, Multiset.singleton_add]
        have hΛ₂ : Formula.imp A B ::ₘ Γ = Γ + Multiset.replicate 1 (.imp A B) := by
          rw [Multiset.replicate_one, Multiset.add_comm, Multiset.singleton_add]
        obtain ⟨qAB, hqAB⟩ :=
          substSucNonBox (NonBoxSucMode.imp A B) d₁ hla₁ hΩ₁ (fun _ ↦ ⟨hnoΓ, hnoΔ⟩)
        obtain ⟨qA, hqA⟩ :=
          substAntNonBox (NonBoxAntMode.impLeft A B) d₂ hla₂ hΛ₂ (fun _ ↦ ⟨hnoΓ, hnoΔ⟩)
        obtain ⟨qB, hqB⟩ :=
          substAntNonBox (NonBoxAntMode.impRight A B) d₂ hla₂ hΛ₂ (fun _ ↦ ⟨hnoΓ, hnoΔ⟩)
        let pAB : Proof (A ::ₘ Γ) (B ::ₘ Δ) :=
          qAB.cast (by rw [repM_succ, repM_zero, Multiset.zero_add, Multiset.add_comm,
              Multiset.singleton_add])
            (by rw [repM_succ, repM_zero, Multiset.zero_add, Multiset.add_comm,
              Multiset.singleton_add])
        let pA : Proof Γ (A ::ₘ Δ) :=
          qA.cast (by rw [repM_zero_right, Multiset.add_zero])
            (by rw [repM_succ, repM_zero, Multiset.zero_add, Multiset.add_comm,
              Multiset.singleton_add])
        let pB : Proof (B ::ₘ Γ) Δ :=
          qB.cast (by rw [repM_succ, repM_zero, Multiset.zero_add, Multiset.add_comm,
              Multiset.singleton_add])
            (by rw [repM_zero_right, Multiset.add_zero])
        have hpAB : pAB.AllNonAnalyticLt (Formula.imp A B).size := by
          dsimp only [pAB]; rw [Proof.allNonAnalyticLt_cast]; exact hqAB
        have hpA : pA.AllNonAnalyticLt (Formula.imp A B).size := by
          dsimp only [pA]; rw [Proof.allNonAnalyticLt_cast]; exact hqA
        have hpB : pB.AllNonAnalyticLt (Formula.imp A B).size := by
          dsimp only [pB]; rw [Proof.allNonAnalyticLt_cast]; exact hqB
        have hpAw : (pA.wConsRight B).AllNonAnalyticLt (Formula.imp A B).size :=
          Proof.allNonAnalyticLt_wConsRight B hpA
        let comb : Proof Γ Δ := principalCutImp pAB pA pB
        have hcomb : comb.AllNonAnalyticLt (Formula.imp A B).size := by
          dsimp only [comb, principalCutImp]
          rw [Proof.allNonAnalyticLt_cut_iff, Proof.allNonAnalyticLt_cut_iff,
            Proof.allNonAnalyticLt_cast]
          exact ⟨Or.inr (by simp only [Formula.size_imp]; omega),
            ⟨Or.inr (by simp only [Formula.size_imp]; omega), hpAw, hpAB⟩, hpB⟩
        exact elim_nonanalytic_lt ih comb hcomb
      | box A =>
        exact cut_elim_box ih d₁ d₂ hla₁ hla₂ hanal

namespace Proof

/-- Predicate asserting that an `S5` proof `d` ends in a single non-analytic cut whose two
immediate subderivations are both locally analytic. -/
def IsSingleNonAnalyticCut {Γ Δ : Multiset (Formula α)} : Proof Γ Δ → Prop
  | .cut (Γ := Γ) (Δ := Δ) A d₁ d₂ =>
      ¬ IsAnalyticCut A Γ Δ ∧ d₁.IsLocallyAnalytic ∧ d₂.IsLocallyAnalytic
  | _ => False

/-- Characterization of `S5.Proof.IsSingleNonAnalyticCut` on a `cut` proof. -/
theorem isSingleNonAnalyticCut_cut_iff {Γ Δ : Multiset (Formula α)} (A : Formula α)
    (d₁ : Proof Γ (A ::ₘ Δ)) (d₂ : Proof (A ::ₘ Γ) Δ) :
    (Proof.cut A d₁ d₂).IsSingleNonAnalyticCut ↔
      ¬ IsAnalyticCut A Γ Δ ∧ d₁.IsLocallyAnalytic ∧ d₂.IsLocallyAnalytic :=
  Iff.rfl

end Proof

/-- **Cut-restriction for `S5` (Section 4.1, lines 1186–1206)**:
given two locally analytic `S5`-proofs of `Γ ⇒ C, Δ` and `Γ, C ⇒ Δ`, there exists a locally
analytic `S5`-proof of `Γ ⇒ Δ`. -/
theorem single_nonanalytic_cut_elim {Γ Δ : Multiset (Formula α)} {C : Formula α}
    (d₁ : Proof Γ (C ::ₘ Δ)) (d₂ : Proof (C ::ₘ Γ) Δ)
    (hla₁ : d₁.IsLocallyAnalytic) (hla₂ : d₂.IsLocallyAnalytic) :
    ∃ d : Proof Γ Δ, d.IsLocallyAnalytic :=
  single_nonanalytic_cut_elim_aux C.size C rfl d₁ d₂ hla₁ hla₂

/-- **Literal single-cut form of cut-restriction for `S5`**:
if an `S5`-proof `d` ends in a single non-analytic cut whose immediate subderivations are locally
analytic, then its endsequent admits a locally analytic `S5`-proof. -/
theorem cut_restriction {Γ Δ : Multiset (Formula α)} (d : Proof Γ Δ)
    (h : d.IsSingleNonAnalyticCut) :
    ∃ d' : Proof Γ Δ, d'.IsLocallyAnalytic := by
  cases d with
  | cut C d₁ d₂ => exact single_nonanalytic_cut_elim d₁ d₂ h.2.1 h.2.2
  | _ => exact h.elim

/-- **Analytic Cut Property for `S5` (Section 4.1, lines 1186–1206; Takano 1992)**:
every `S5`-proof of `Γ ⇒ Δ` can be transformed into a locally analytic `S5`-proof of `Γ ⇒ Δ`. -/
theorem analytic_cut_property {Γ Δ : Multiset (Formula α)} (d : Proof Γ Δ) :
    ∃ d' : Proof Γ Δ, d'.IsLocallyAnalytic := by
  induction d with
  | init p => exact ⟨.init p, Proof.isLocallyAnalytic_init p⟩
  | topR => exact ⟨.topR, Proof.isLocallyAnalytic_topR⟩
  | botL => exact ⟨.botL, Proof.isLocallyAnalytic_botL⟩
  | cut A _ _ ih₁ ih₂ =>
    obtain ⟨q₁, hq₁⟩ := ih₁
    obtain ⟨q₂, hq₂⟩ := ih₂
    exact single_nonanalytic_cut_elim q₁ q₂ hq₁ hq₂
  | w Φ Ψ _ ih =>
    obtain ⟨q, hq⟩ := ih
    exact ⟨.w Φ Ψ q, (Proof.isLocallyAnalytic_w Φ Ψ q).mpr hq⟩
  | contr _ ih =>
    obtain ⟨q, hq⟩ := ih
    exact ⟨.contr q, (Proof.isLocallyAnalytic_contr q).mpr hq⟩
  | negL _ ih =>
    obtain ⟨q, hq⟩ := ih
    exact ⟨.negL q, (Proof.isLocallyAnalytic_negL q).mpr hq⟩
  | negR _ ih =>
    obtain ⟨q, hq⟩ := ih
    exact ⟨.negR q, (Proof.isLocallyAnalytic_negR q).mpr hq⟩
  | andL _ ih =>
    obtain ⟨q, hq⟩ := ih
    exact ⟨.andL q, (Proof.isLocallyAnalytic_andL q).mpr hq⟩
  | andR _ _ ih₁ ih₂ =>
    obtain ⟨q₁, hq₁⟩ := ih₁
    obtain ⟨q₂, hq₂⟩ := ih₂
    exact ⟨.andR q₁ q₂, (Proof.isLocallyAnalytic_andR q₁ q₂).mpr ⟨hq₁, hq₂⟩⟩
  | orL _ _ ih₁ ih₂ =>
    obtain ⟨q₁, hq₁⟩ := ih₁
    obtain ⟨q₂, hq₂⟩ := ih₂
    exact ⟨.orL q₁ q₂, (Proof.isLocallyAnalytic_orL q₁ q₂).mpr ⟨hq₁, hq₂⟩⟩
  | orR _ ih =>
    obtain ⟨q, hq⟩ := ih
    exact ⟨.orR q, (Proof.isLocallyAnalytic_orR q).mpr hq⟩
  | impL _ _ ih₁ ih₂ =>
    obtain ⟨q₁, hq₁⟩ := ih₁
    obtain ⟨q₂, hq₂⟩ := ih₂
    exact ⟨.impL q₁ q₂, (Proof.isLocallyAnalytic_impL q₁ q₂).mpr ⟨hq₁, hq₂⟩⟩
  | impR _ ih =>
    obtain ⟨q, hq⟩ := ih
    exact ⟨.impR q, (Proof.isLocallyAnalytic_impR q).mpr hq⟩
  | boxL _ ih =>
    obtain ⟨q, hq⟩ := ih
    exact ⟨.boxL q, (Proof.isLocallyAnalytic_boxL q).mpr hq⟩
  | boxR _ ih =>
    obtain ⟨q, hq⟩ := ih
    exact ⟨.boxR q, (Proof.isLocallyAnalytic_boxR q).mpr hq⟩

/-- **Section 4.1 Theorem**: `S5` has the analytic cut property. -/
theorem hasAnalyticCutProperty : HasAnalyticCutProperty α := by
  rw [hasAnalyticCutProperty_iff]
  rintro ⟨Γ, Δ⟩ hprov
  rw [provable_iff] at hprov
  rcases hprov with ⟨d⟩
  exact analytic_cut_property d

/-- **Subformula Property for `S5`**: every provable `S5`-sequent has a derivation with the
subformula property. -/
theorem subformula_property {Γ Δ : Multiset (Formula α)} (d : Proof Γ Δ) :
    ∃ d' : Proof Γ Δ, d'.HasSubformulaProperty := by
  obtain ⟨d', hd'⟩ := analytic_cut_property d
  exact ⟨d', d'.hasSubformulaProperty_of_isLocallyAnalytic hd'⟩

/-! ### Invertibility of `∧` and `∨` rules in `S5` (Section 4, item 2 & Section 4.1, line 1197) -/

private def Bound (keepLA : Bool) (n : ℕ) {Γ Δ : Multiset (Formula α)}
    (d : Proof Γ Δ) : Prop :=
  if keepLA then d.IsLocallyAnalytic else d.AllNonAnalyticLt n

private theorem bound_cast {b : Bool} {n : ℕ} {Γ₁ Γ₂ Δ₁ Δ₂ : Multiset (Formula α)}
    (hΓ : Γ₁ = Γ₂) (hΔ : Δ₁ = Δ₂) (d : Proof Γ₁ Δ₁) :
    Bound b n (d.cast hΓ hΔ) ↔ Bound b n d := by
  cases b <;> simp only [Bound, Proof.isLocallyAnalytic_cast, Proof.allNonAnalyticLt_cast]

private theorem bound_of_isLocallyAnalytic {b : Bool} {n : ℕ} {Γ Δ : Multiset (Formula α)}
    {d : Proof Γ Δ} (h : d.IsLocallyAnalytic) : Bound b n d := by
  cases b
  · exact h.allNonAnalyticLt
  · exact h

private theorem bound_w {b : Bool} {n : ℕ} {Γ Δ : Multiset (Formula α)} (Φ Ψ)
    {d : Proof Γ Δ} (h : Bound b n d) : Bound b n (Proof.w Φ Ψ d) := by
  cases b <;>
    simp only [Bound, Proof.isLocallyAnalytic_w, Proof.allNonAnalyticLt_w] at h ⊢ <;> exact h

private theorem bound_contr {b : Bool} {n : ℕ} {Γ Φ Δ Ψ : Multiset (Formula α)}
    {d : Proof (Γ + Φ + Φ) (Δ + Δ + Ψ)} (h : Bound b n d) : Bound b n (Proof.contr d) := by
  cases b <;>
    simp only [Bound, Proof.isLocallyAnalytic_contr, Proof.allNonAnalyticLt_contr] at h ⊢ <;>
    exact h

private theorem bound_negL {b : Bool} {n : ℕ} {Γ Δ : Multiset (Formula α)} {A : Formula α}
    {d : Proof Γ (A ::ₘ Δ)} (h : Bound b n d) : Bound b n (Proof.negL d) := by
  cases b <;>
    simp only [Bound, Proof.isLocallyAnalytic_negL, Proof.allNonAnalyticLt_negL] at h ⊢ <;> exact h

private theorem bound_negR {b : Bool} {n : ℕ} {Γ Δ : Multiset (Formula α)} {A : Formula α}
    {d : Proof (A ::ₘ Γ) Δ} (h : Bound b n d) : Bound b n (Proof.negR d) := by
  cases b <;>
    simp only [Bound, Proof.isLocallyAnalytic_negR, Proof.allNonAnalyticLt_negR] at h ⊢ <;> exact h

private theorem bound_andL {b : Bool} {n : ℕ} {Γ Δ : Multiset (Formula α)} {A B : Formula α}
    {d : Proof (A ::ₘ B ::ₘ Γ) Δ} (h : Bound b n d) : Bound b n (Proof.andL d) := by
  cases b <;>
    simp only [Bound, Proof.isLocallyAnalytic_andL, Proof.allNonAnalyticLt_andL] at h ⊢ <;> exact h

private theorem bound_andR {b : Bool} {n : ℕ} {Γ Δ : Multiset (Formula α)} {A B : Formula α}
    {d₁ : Proof Γ (A ::ₘ Δ)} {d₂ : Proof Γ (B ::ₘ Δ)} (h₁ : Bound b n d₁) (h₂ : Bound b n d₂) :
    Bound b n (Proof.andR d₁ d₂) := by
  cases b <;>
    simp only [Bound, Proof.isLocallyAnalytic_andR, Proof.allNonAnalyticLt_andR] at h₁ h₂ ⊢ <;>
    exact ⟨h₁, h₂⟩

private theorem bound_orL {b : Bool} {n : ℕ} {Γ Δ : Multiset (Formula α)} {A B : Formula α}
    {d₁ : Proof (A ::ₘ Γ) Δ} {d₂ : Proof (B ::ₘ Γ) Δ} (h₁ : Bound b n d₁) (h₂ : Bound b n d₂) :
    Bound b n (Proof.orL d₁ d₂) := by
  cases b <;>
    simp only [Bound, Proof.isLocallyAnalytic_orL, Proof.allNonAnalyticLt_orL] at h₁ h₂ ⊢ <;>
    exact ⟨h₁, h₂⟩

private theorem bound_orR {b : Bool} {n : ℕ} {Γ Δ : Multiset (Formula α)} {A B : Formula α}
    {d : Proof Γ (A ::ₘ B ::ₘ Δ)} (h : Bound b n d) : Bound b n (Proof.orR d) := by
  cases b <;>
    simp only [Bound, Proof.isLocallyAnalytic_orR, Proof.allNonAnalyticLt_orR] at h ⊢ <;> exact h

private theorem bound_impL {b : Bool} {n : ℕ} {Γ Δ : Multiset (Formula α)} {A B : Formula α}
    {d₁ : Proof Γ (A ::ₘ Δ)} {d₂ : Proof (B ::ₘ Γ) Δ} (h₁ : Bound b n d₁) (h₂ : Bound b n d₂) :
    Bound b n (Proof.impL d₁ d₂) := by
  cases b <;>
    simp only [Bound, Proof.isLocallyAnalytic_impL, Proof.allNonAnalyticLt_impL] at h₁ h₂ ⊢ <;>
    exact ⟨h₁, h₂⟩

private theorem bound_impR {b : Bool} {n : ℕ} {Γ Δ : Multiset (Formula α)} {A B : Formula α}
    {d : Proof (A ::ₘ Γ) (B ::ₘ Δ)} (h : Bound b n d) : Bound b n (Proof.impR d) := by
  cases b <;>
    simp only [Bound, Proof.isLocallyAnalytic_impR, Proof.allNonAnalyticLt_impR] at h ⊢ <;> exact h

private theorem bound_boxL {b : Bool} {n : ℕ} {Γ Δ : Multiset (Formula α)} {A : Formula α}
    {d : Proof (A ::ₘ Γ) Δ} (h : Bound b n d) : Bound b n (Proof.boxL d) := by
  cases b <;>
    simp only [Bound, Proof.isLocallyAnalytic_boxL, Proof.allNonAnalyticLt_boxL] at h ⊢ <;> exact h

private theorem redAntLt {C E : Formula α} {U Δ Ψ : Multiset (Formula α)} {k : ℕ}
    (hne : E ≠ C) (hanal : IsAnalyticCut E (U + Multiset.replicate k C) Δ) :
    IsAnalyticCut E (U + repM k Ψ) Δ ∨ E.size < C.size := by
  rw [isAnalyticCut_iff, Sequent.hasSubformula_iff] at hanal
  rcases hanal with ⟨F, hF, hEF⟩ | ⟨F, hF, hEF⟩
  · rcases Multiset.mem_add.mp hF with hFU | hFrep
    · exact Or.inl (isAnalyticCut_iff.mpr (Sequent.hasSubformula_iff.mpr
        (Or.inl ⟨F, Multiset.mem_add.mpr (Or.inl hFU), hEF⟩)))
    · rw [(Multiset.mem_replicate.mp hFrep).2] at hEF
      exact Or.inr (Formula.IsProperSubformula.size_lt
        (Formula.isProperSubformula_iff.mpr ⟨hEF, hne⟩))
  · exact Or.inl (isAnalyticCut_iff.mpr (Sequent.hasSubformula_iff.mpr (Or.inr ⟨F, hF, hEF⟩)))

private theorem redSucLt {C E : Formula α} {Γ U Ψ : Multiset (Formula α)} {k : ℕ}
    (hne : E ≠ C) (hanal : IsAnalyticCut E Γ (U + Multiset.replicate k C)) :
    IsAnalyticCut E Γ (U + repM k Ψ) ∨ E.size < C.size := by
  rw [isAnalyticCut_iff, Sequent.hasSubformula_iff] at hanal
  rcases hanal with ⟨F, hF, hEF⟩ | ⟨F, hF, hEF⟩
  · exact Or.inl (isAnalyticCut_iff.mpr (Sequent.hasSubformula_iff.mpr (Or.inl ⟨F, hF, hEF⟩)))
  · rcases Multiset.mem_add.mp hF with hFU | hFrep
    · exact Or.inl (isAnalyticCut_iff.mpr (Sequent.hasSubformula_iff.mpr
        (Or.inr ⟨F, Multiset.mem_add.mpr (Or.inl hFU), hEF⟩)))
    · rw [(Multiset.mem_replicate.mp hFrep).2] at hEF
      exact Or.inr (Formula.IsProperSubformula.size_lt
        (Formula.isProperSubformula_iff.mpr ⟨hEF, hne⟩))

private theorem invertAntS5 {C : Formula α} {Ψ : Multiset (Formula α)} (keepLA : Bool)
    (hC_atom : ∀ p, C ≠ .atom p) (hC_bot : C ≠ .bot)
    (hC_neg : ∀ A, C ≠ .neg A) (hC_imp : ∀ A B, C ≠ .imp A B) (hC_box : ∀ A, C ≠ .box A)
    (hAndL : ∀ {A B : Formula α} {U Δ : Multiset (Formula α)} {k : ℕ}
      (p : Proof (A ::ₘ B ::ₘ U + repM k Ψ) Δ),
      C = .and A B →
      ∃ q : Proof (U + repM (k + 1) Ψ) Δ,
        q.cutFormulas ≤ p.cutFormulas ∧ (Bound keepLA C.size p → Bound keepLA C.size q))
    (hOrL : ∀ {A B : Formula α} {U Δ : Multiset (Formula α)} {k : ℕ}
      (p₁ : Proof (A ::ₘ U + repM k Ψ) Δ) (p₂ : Proof (B ::ₘ U + repM k Ψ) Δ),
      C = .or A B →
      ∃ q : Proof (U + repM (k + 1) Ψ) Δ,
        q.cutFormulas ≤ p₁.cutFormulas + p₂.cutFormulas ∧
        (Bound keepLA C.size p₁ ∧ Bound keepLA C.size p₂ → Bound keepLA C.size q))
    (hRed : ∀ {E : Formula α} {U Δ : Multiset (Formula α)} {k : ℕ},
      E ≠ C → 0 < k → IsAnalyticCut E (U + Multiset.replicate k C) Δ →
      if keepLA then IsAnalyticCut E (U + repM k Ψ) Δ
      else IsAnalyticCut E (U + repM k Ψ) Δ ∨ E.size < C.size)
    {Λ Δ : Multiset (Formula α)} (d : Proof Λ Δ)
    {U : Multiset (Formula α)} {k : ℕ} (hΛ : Λ = U + Multiset.replicate k C) :
    ∃ q : Proof (U + repM k Ψ) Δ,
      q.cutFormulas ≤ d.cutFormulas ∧ (d.IsLocallyAnalytic → Bound keepLA C.size q) := by
  classical
  induction d generalizing U k with
  | init p =>
    cases k with
    | zero =>
      simp only [Multiset.replicate_zero, Multiset.add_zero] at hΛ
      subst hΛ
      refine ⟨(Proof.init p).cast (by rw [repM_zero, Multiset.add_zero]) rfl, ?_, ?_⟩
      · rw [Proof.cutFormulas_cast]
      · intro _; rw [bound_cast]; exact bound_of_isLocallyAnalytic (Proof.isLocallyAnalytic_init p)
    | succ k' =>
      have ⟨heq, _, _⟩ := multiset_singleton_eq_add_replicate_of_pos (Nat.succ_pos k') hΛ
      exact (hC_atom p heq.symm).elim
  | topR =>
    cases k with
    | zero =>
      simp only [Multiset.replicate_zero, Multiset.add_zero] at hΛ
      have hU : U = 0 := hΛ.symm
      subst hU
      refine ⟨Proof.topR.cast (by rw [repM_zero, Multiset.add_zero]) rfl, ?_, ?_⟩
      · rw [Proof.cutFormulas_cast]
      · intro _; rw [bound_cast]; exact bound_of_isLocallyAnalytic Proof.isLocallyAnalytic_topR
    | succ k' =>
      have hmem : C ∈ (0 : Multiset (Formula α)) := by
        rw [hΛ]; exact Multiset.mem_add.mpr (Or.inr (Multiset.mem_replicate.mpr ⟨by omega, rfl⟩))
      exact (Multiset.notMem_zero C hmem).elim
  | botL =>
    cases k with
    | zero =>
      simp only [Multiset.replicate_zero, Multiset.add_zero] at hΛ
      subst hΛ
      refine ⟨Proof.botL.cast (by rw [repM_zero, Multiset.add_zero]) rfl, ?_, ?_⟩
      · rw [Proof.cutFormulas_cast]
      · intro _; rw [bound_cast]; exact bound_of_isLocallyAnalytic Proof.isLocallyAnalytic_botL
    | succ k' =>
      have ⟨heq, _, _⟩ := multiset_singleton_eq_add_replicate_of_pos (Nat.succ_pos k') hΛ
      exact (hC_bot heq.symm).elim
  | @cut Γ' Δ' E d₁ d₂ ih₁ ih₂ =>
    cases k with
    | zero =>
      simp only [Multiset.replicate_zero, Multiset.add_zero] at hΛ
      subst hΛ
      refine ⟨(Proof.cut E d₁ d₂).cast (by rw [repM_zero, Multiset.add_zero]) rfl, ?_, ?_⟩
      · rw [Proof.cutFormulas_cast]
      · intro hla; rw [bound_cast]; exact bound_of_isLocallyAnalytic hla
    | succ k' =>
      by_cases hEC : E = C
      · subst E
        have hprem : C ::ₘ Γ' = U + Multiset.replicate (k' + 2) C := by
          rw [hΛ, ← Multiset.add_cons, ← Multiset.replicate_succ]
        obtain ⟨q, hq_le, hq_b⟩ := ih₂ hprem
        have hL₁ : U + repM (k' + 1 + 1) Ψ = (U + repM k' Ψ) + Ψ + Ψ := by
          rw [repM_succ, repM_succ, ← Multiset.add_assoc, ← Multiset.add_assoc]
        have hL₂ : (U + repM k' Ψ) + Ψ = U + repM (k' + 1) Ψ := by
          rw [repM_succ, ← Multiset.add_assoc]
        refine ⟨(Proof.contr (Γ := U + repM k' Ψ) (Φ := Ψ) (Δ := 0) (Ψ := Δ')
          (q.cast hL₁ (show Δ' = 0 + 0 + Δ' by simp only [Multiset.zero_add]))).cast
          hL₂ (Multiset.zero_add _), ?_, ?_⟩
        · rw [Proof.cutFormulas_cast, Proof.cutFormulas_contr, Proof.cutFormulas_cast,
            Proof.cutFormulas_cut]
          exact le_trans hq_le (le_trans (Multiset.le_add_left _ _) (Multiset.le_cons_self _ _))
        · intro hla
          rw [Proof.isLocallyAnalytic_cut_iff] at hla
          rw [bound_cast]
          exact bound_contr ((bound_cast hL₁ _ q).mpr (hq_b hla.2.2))
      · obtain ⟨q₁, hq₁_le, hq₁_b⟩ := ih₁ hΛ
        have hprem₂ : E ::ₘ Γ' = (E ::ₘ U) + Multiset.replicate (k' + 1) C := by
          rw [hΛ, Multiset.cons_add]
        obtain ⟨q₂, hq₂_le, hq₂_b⟩ := ih₂ hprem₂
        refine ⟨Proof.cut E q₁ (q₂.cast (Multiset.cons_add E U _) rfl), ?_, ?_⟩
        · rw [Proof.cutFormulas_cut, Proof.cutFormulas_cast, Proof.cutFormulas_cut]
          exact Multiset.cons_le_cons E (multiset_add_le_add hq₁_le hq₂_le)
        · intro hla
          rw [Proof.isLocallyAnalytic_cut_iff] at hla
          have hr := hRed hEC (Nat.succ_pos k') (hΛ ▸ hla.1)
          have hb₁ := hq₁_b hla.2.1
          have hb₂ := hq₂_b hla.2.2
          cases keepLA
          · simp only [Bound, Proof.allNonAnalyticLt_cut_iff, Proof.allNonAnalyticLt_cast] at *
            exact ⟨hr, hb₁, hb₂⟩
          · simp only [Bound, Proof.isLocallyAnalytic_cut_iff, Proof.isLocallyAnalytic_cast] at *
            exact ⟨hr, hb₁, hb₂⟩
  | @w Γ' Δ' Φ₁ Ψ₁ d' ih =>
    obtain ⟨U₁, U₂, k₁, k₂, hΓ', hΦ₁, hU, hk⟩ := multiset_riesz_replicate hΛ
    obtain ⟨q, hq_le, hq_b⟩ := ih hΓ'
    have hcast : (U₁ + repM k₁ Ψ) + (U₂ + repM k₂ Ψ) = U + repM k Ψ := by
      rw [hU, hk, repM_add]
      ext x; simp only [Multiset.count_add]; ring
    refine ⟨(Proof.w (U₂ + repM k₂ Ψ) Ψ₁ q).cast hcast rfl, ?_, ?_⟩
    · rw [Proof.cutFormulas_cast, Proof.cutFormulas_w, Proof.cutFormulas_w]; exact hq_le
    · intro hla
      rw [Proof.isLocallyAnalytic_w] at hla
      exact (bound_cast hcast rfl _).mpr (bound_w _ _ (hq_b hla))
  | @contr Γ₁ Φ₁ Δ₁ Ψ₁ d' ih =>
    obtain ⟨U₁, U₂, k₁, k₂, hΓ₁, hΦ₁, hU, hk⟩ := multiset_riesz_replicate hΛ
    have hprem : Γ₁ + Φ₁ + Φ₁ = (U₁ + U₂ + U₂) + Multiset.replicate (k₁ + k₂ + k₂) C := by
      rw [hΓ₁, hΦ₁]
      ext x; simp only [Multiset.count_add, Multiset.count_replicate]; split_ifs <;> ring
    obtain ⟨q, hq_le, hq_b⟩ := ih hprem
    have hcast₁ : (U₁ + U₂ + U₂) + repM (k₁ + k₂ + k₂) Ψ =
        (U₁ + repM k₁ Ψ) + (U₂ + repM k₂ Ψ) + (U₂ + repM k₂ Ψ) := by
      ext x; simp only [Multiset.count_add, count_repM]; ring
    have hcast₂ : (U₁ + repM k₁ Ψ) + (U₂ + repM k₂ Ψ) = U + repM k Ψ := by
      rw [hU, hk, repM_add]
      ext x; simp only [Multiset.count_add]; ring
    refine ⟨(Proof.contr (q.cast hcast₁ rfl)).cast hcast₂ rfl, ?_, ?_⟩
    · rw [Proof.cutFormulas_cast, Proof.cutFormulas_contr, Proof.cutFormulas_cast,
        Proof.cutFormulas_contr]
      exact hq_le
    · intro hla
      rw [Proof.isLocallyAnalytic_contr] at hla
      exact (bound_cast hcast₂ rfl _).mpr (bound_contr ((bound_cast hcast₁ rfl q).mpr (hq_b hla)))
  | @negL Γ' Δ' A d' ih =>
    have hne : Formula.neg A ≠ C := fun h ↦ hC_neg A h.symm
    obtain ⟨U', hU, hΓ'⟩ := multiset_cons_eq_add_replicate_of_ne hne hΛ
    obtain ⟨q, hq_le, hq_b⟩ := ih hΓ'
    have hcast : Formula.neg A ::ₘ (U' + repM k Ψ) = U + repM k Ψ := by
      rw [hU, Multiset.cons_add]
    refine ⟨(Proof.negL q).cast hcast rfl, ?_, ?_⟩
    · rw [Proof.cutFormulas_cast, Proof.cutFormulas_negL, Proof.cutFormulas_negL]; exact hq_le
    · intro hla
      rw [Proof.isLocallyAnalytic_negL] at hla
      exact (bound_cast hcast rfl _).mpr (bound_negL (hq_b hla))
  | @negR Γ' Δ' A d' ih =>
    obtain ⟨q, hq_le, hq_b⟩ := ih (by rw [hΛ, Multiset.cons_add])
    refine ⟨Proof.negR (q.cast (Multiset.cons_add A U _) rfl), ?_, ?_⟩
    · rw [Proof.cutFormulas_negR, Proof.cutFormulas_cast, Proof.cutFormulas_negR]; exact hq_le
    · intro hla
      rw [Proof.isLocallyAnalytic_negR] at hla
      exact bound_negR ((bound_cast (Multiset.cons_add A U _) rfl q).mpr (hq_b hla))
  | @andL Γ' Δ' A B d' ih =>
    by_cases hAB : Formula.and A B = C
    · cases k with
      | zero =>
        simp only [Multiset.replicate_zero, Multiset.add_zero] at hΛ
        subst hΛ
        refine ⟨(Proof.andL d').cast (by rw [repM_zero, Multiset.add_zero]) rfl, ?_, ?_⟩
        · rw [Proof.cutFormulas_cast]
        · intro hla; rw [bound_cast]; exact bound_of_isLocallyAnalytic hla
      | succ k' =>
        have hΓ' := multiset_cons_eq_add_replicate_of_pos (Nat.succ_pos k') (hAB ▸ hΛ)
        simp only [Nat.succ_sub_one] at hΓ'
        obtain ⟨p, hp_le, hp_b⟩ := ih (by rw [hΓ', Multiset.cons_add, Multiset.cons_add])
        obtain ⟨q, hq_le, hq_b⟩ := hAndL p hAB.symm
        refine ⟨q, ?_, ?_⟩
        · rw [Proof.cutFormulas_andL]; exact le_trans hq_le hp_le
        · intro hla; rw [Proof.isLocallyAnalytic_andL] at hla; exact hq_b (hp_b hla)
    · obtain ⟨U', hU, hΓ'⟩ := multiset_cons_eq_add_replicate_of_ne hAB hΛ
      obtain ⟨q, hq_le, hq_b⟩ := ih (by rw [hΓ', Multiset.cons_add, Multiset.cons_add])
      have hcast : Formula.and A B ::ₘ (U' + repM k Ψ) = U + repM k Ψ := by
        rw [hU, Multiset.cons_add]
      refine ⟨(Proof.andL (q.cast (by rw [Multiset.cons_add, Multiset.cons_add]) rfl)).cast
        hcast rfl, ?_, ?_⟩
      · rw [Proof.cutFormulas_cast, Proof.cutFormulas_andL, Proof.cutFormulas_cast,
          Proof.cutFormulas_andL]
        exact hq_le
      · intro hla
        rw [Proof.isLocallyAnalytic_andL] at hla
        exact (bound_cast hcast rfl _).mpr (bound_andL ((bound_cast _ rfl q).mpr (hq_b hla)))
  | @andR Γ' Δ' A B d₁ d₂ ih₁ ih₂ =>
    obtain ⟨q₁, hq₁_le, hq₁_b⟩ := ih₁ hΛ
    obtain ⟨q₂, hq₂_le, hq₂_b⟩ := ih₂ hΛ
    refine ⟨Proof.andR q₁ q₂, ?_, ?_⟩
    · rw [Proof.cutFormulas_andR, Proof.cutFormulas_andR]; exact multiset_add_le_add hq₁_le hq₂_le
    · intro hla
      rw [Proof.isLocallyAnalytic_andR] at hla
      exact bound_andR (hq₁_b hla.1) (hq₂_b hla.2)
  | @orL Γ' Δ' A B d₁ d₂ ih₁ ih₂ =>
    by_cases hAB : Formula.or A B = C
    · cases k with
      | zero =>
        simp only [Multiset.replicate_zero, Multiset.add_zero] at hΛ
        subst hΛ
        refine ⟨(Proof.orL d₁ d₂).cast (by rw [repM_zero, Multiset.add_zero]) rfl, ?_, ?_⟩
        · rw [Proof.cutFormulas_cast]
        · intro hla; rw [bound_cast]; exact bound_of_isLocallyAnalytic hla
      | succ k' =>
        have hΓ' := multiset_cons_eq_add_replicate_of_pos (Nat.succ_pos k') (hAB ▸ hΛ)
        simp only [Nat.succ_sub_one] at hΓ'
        obtain ⟨p₁, hp₁_le, hp₁_b⟩ := ih₁ (by rw [hΓ', Multiset.cons_add])
        obtain ⟨p₂, hp₂_le, hp₂_b⟩ := ih₂ (by rw [hΓ', Multiset.cons_add])
        obtain ⟨q, hq_le, hq_b⟩ := hOrL p₁ p₂ hAB.symm
        refine ⟨q, ?_, ?_⟩
        · rw [Proof.cutFormulas_orL]; exact le_trans hq_le (multiset_add_le_add hp₁_le hp₂_le)
        · intro hla
          rw [Proof.isLocallyAnalytic_orL] at hla
          exact hq_b ⟨hp₁_b hla.1, hp₂_b hla.2⟩
    · obtain ⟨U', hU, hΓ'⟩ := multiset_cons_eq_add_replicate_of_ne hAB hΛ
      obtain ⟨q₁, hq₁_le, hq₁_b⟩ := ih₁ (by rw [hΓ', Multiset.cons_add])
      obtain ⟨q₂, hq₂_le, hq₂_b⟩ := ih₂ (by rw [hΓ', Multiset.cons_add])
      have hcast : Formula.or A B ::ₘ (U' + repM k Ψ) = U + repM k Ψ := by
        rw [hU, Multiset.cons_add]
      refine ⟨(Proof.orL (q₁.cast (Multiset.cons_add A U' _) rfl)
        (q₂.cast (Multiset.cons_add B U' _) rfl)).cast hcast rfl, ?_, ?_⟩
      · rw [Proof.cutFormulas_cast, Proof.cutFormulas_orL, Proof.cutFormulas_cast,
          Proof.cutFormulas_cast, Proof.cutFormulas_orL]
        exact multiset_add_le_add hq₁_le hq₂_le
      · intro hla
        rw [Proof.isLocallyAnalytic_orL] at hla
        exact (bound_cast hcast rfl _).mpr
          (bound_orL ((bound_cast _ rfl q₁).mpr (hq₁_b hla.1))
            ((bound_cast _ rfl q₂).mpr (hq₂_b hla.2)))
  | @orR Γ' Δ' A B d' ih =>
    obtain ⟨q, hq_le, hq_b⟩ := ih hΛ
    refine ⟨Proof.orR q, ?_, ?_⟩
    · rw [Proof.cutFormulas_orR, Proof.cutFormulas_orR]; exact hq_le
    · intro hla
      rw [Proof.isLocallyAnalytic_orR] at hla
      exact bound_orR (hq_b hla)
  | @impL Γ' Δ' A B d₁ d₂ ih₁ ih₂ =>
    have hne : Formula.imp A B ≠ C := fun h ↦ hC_imp A B h.symm
    obtain ⟨U', hU, hΓ'⟩ := multiset_cons_eq_add_replicate_of_ne hne hΛ
    obtain ⟨q₁, hq₁_le, hq₁_b⟩ := ih₁ hΓ'
    obtain ⟨q₂, hq₂_le, hq₂_b⟩ := ih₂ (by rw [hΓ', Multiset.cons_add])
    have hcast : Formula.imp A B ::ₘ (U' + repM k Ψ) = U + repM k Ψ := by
      rw [hU, Multiset.cons_add]
    refine ⟨(Proof.impL q₁ (q₂.cast (Multiset.cons_add B U' _) rfl)).cast hcast rfl, ?_, ?_⟩
    · rw [Proof.cutFormulas_cast, Proof.cutFormulas_impL, Proof.cutFormulas_cast,
        Proof.cutFormulas_impL]
      exact multiset_add_le_add hq₁_le hq₂_le
    · intro hla
      rw [Proof.isLocallyAnalytic_impL] at hla
      exact (bound_cast hcast rfl _).mpr
        (bound_impL (hq₁_b hla.1) ((bound_cast _ rfl q₂).mpr (hq₂_b hla.2)))
  | @impR Γ' Δ' A B d' ih =>
    obtain ⟨q, hq_le, hq_b⟩ := ih (by rw [hΛ, Multiset.cons_add])
    refine ⟨Proof.impR (q.cast (Multiset.cons_add A U _) rfl), ?_, ?_⟩
    · rw [Proof.cutFormulas_impR, Proof.cutFormulas_cast, Proof.cutFormulas_impR]; exact hq_le
    · intro hla
      rw [Proof.isLocallyAnalytic_impR] at hla
      exact bound_impR ((bound_cast _ rfl q).mpr (hq_b hla))
  | @boxL Γ' Δ' A d' ih =>
    have hne : Formula.box A ≠ C := fun h ↦ hC_box A h.symm
    obtain ⟨U', hU, hΓ'⟩ := multiset_cons_eq_add_replicate_of_ne hne hΛ
    obtain ⟨q, hq_le, hq_b⟩ := ih (by rw [hΓ', Multiset.cons_add])
    have hcast : Formula.box A ::ₘ (U' + repM k Ψ) = U + repM k Ψ := by
      rw [hU, Multiset.cons_add]
    refine ⟨(Proof.boxL (q.cast (Multiset.cons_add A U' _) rfl)).cast hcast rfl, ?_, ?_⟩
    · rw [Proof.cutFormulas_cast, Proof.cutFormulas_boxL, Proof.cutFormulas_cast,
        Proof.cutFormulas_boxL]
      exact hq_le
    · intro hla
      rw [Proof.isLocallyAnalytic_boxL] at hla
      exact (bound_cast hcast rfl _).mpr (bound_boxL ((bound_cast _ rfl q).mpr (hq_b hla)))
  | @boxR Γ₀ Θ₀ A d₀ _ =>
    cases k with
    | zero =>
      simp only [Multiset.replicate_zero, Multiset.add_zero] at hΛ
      subst hΛ
      refine ⟨(Proof.boxR d₀).cast (by rw [repM_zero, Multiset.add_zero]) rfl, ?_, ?_⟩
      · rw [Proof.cutFormulas_cast]
      · intro hla; rw [bound_cast]; exact bound_of_isLocallyAnalytic hla
    | succ k' =>
      have hmem : C ∈ Γ₀.map Formula.box := by
        rw [hΛ]
        exact Multiset.mem_add.mpr (Or.inr (Multiset.mem_replicate.mpr ⟨Nat.succ_ne_zero k', rfl⟩))
      obtain ⟨B, _, rfl⟩ := Multiset.mem_map.mp hmem
      exact (hC_box B rfl).elim

private theorem invertSucS5 {C : Formula α} {Ψ : Multiset (Formula α)} (keepLA : Bool)
    (hC_atom : ∀ p, C ≠ .atom p) (hC_top : C ≠ .top)
    (hC_neg : ∀ A, C ≠ .neg A) (hC_imp : ∀ A B, C ≠ .imp A B) (hC_box : ∀ A, C ≠ .box A)
    (hAndR : ∀ {A B : Formula α} {Γ U : Multiset (Formula α)} {k : ℕ}
      (p₁ : Proof Γ (A ::ₘ U + repM k Ψ)) (p₂ : Proof Γ (B ::ₘ U + repM k Ψ)),
      C = .and A B →
      ∃ q : Proof Γ (U + repM (k + 1) Ψ),
        q.cutFormulas ≤ p₁.cutFormulas + p₂.cutFormulas ∧
        (Bound keepLA C.size p₁ ∧ Bound keepLA C.size p₂ → Bound keepLA C.size q))
    (hOrR : ∀ {A B : Formula α} {Γ U : Multiset (Formula α)} {k : ℕ}
      (p : Proof Γ (A ::ₘ B ::ₘ U + repM k Ψ)),
      C = .or A B →
      ∃ q : Proof Γ (U + repM (k + 1) Ψ),
        q.cutFormulas ≤ p.cutFormulas ∧ (Bound keepLA C.size p → Bound keepLA C.size q))
    (hRed : ∀ {E : Formula α} {Γ U : Multiset (Formula α)} {k : ℕ},
      E ≠ C → 0 < k → IsAnalyticCut E Γ (U + Multiset.replicate k C) →
      if keepLA then IsAnalyticCut E Γ (U + repM k Ψ)
      else IsAnalyticCut E Γ (U + repM k Ψ) ∨ E.size < C.size)
    {Γ Ω : Multiset (Formula α)} (d : Proof Γ Ω)
    {U : Multiset (Formula α)} {k : ℕ} (hΩ : Ω = U + Multiset.replicate k C) :
    ∃ q : Proof Γ (U + repM k Ψ),
      q.cutFormulas ≤ d.cutFormulas ∧ (d.IsLocallyAnalytic → Bound keepLA C.size q) := by
  classical
  induction d generalizing U k with
  | init p =>
    cases k with
    | zero =>
      simp only [Multiset.replicate_zero, Multiset.add_zero] at hΩ
      subst hΩ
      refine ⟨(Proof.init p).cast rfl (by rw [repM_zero, Multiset.add_zero]), ?_, ?_⟩
      · rw [Proof.cutFormulas_cast]
      · intro _; rw [bound_cast]; exact bound_of_isLocallyAnalytic (Proof.isLocallyAnalytic_init p)
    | succ k' =>
      have ⟨heq, _, _⟩ := multiset_singleton_eq_add_replicate_of_pos (Nat.succ_pos k') hΩ
      exact (hC_atom p heq.symm).elim
  | topR =>
    cases k with
    | zero =>
      simp only [Multiset.replicate_zero, Multiset.add_zero] at hΩ
      subst hΩ
      refine ⟨Proof.topR.cast rfl (by rw [repM_zero, Multiset.add_zero]), ?_, ?_⟩
      · rw [Proof.cutFormulas_cast]
      · intro _; rw [bound_cast]; exact bound_of_isLocallyAnalytic Proof.isLocallyAnalytic_topR
    | succ k' =>
      have ⟨heq, _, _⟩ := multiset_singleton_eq_add_replicate_of_pos (Nat.succ_pos k') hΩ
      exact (hC_top heq.symm).elim
  | botL =>
    cases k with
    | zero =>
      simp only [Multiset.replicate_zero, Multiset.add_zero] at hΩ
      have hU : U = 0 := hΩ.symm
      subst hU
      refine ⟨Proof.botL.cast rfl (by rw [repM_zero, Multiset.add_zero]), ?_, ?_⟩
      · rw [Proof.cutFormulas_cast]
      · intro _; rw [bound_cast]; exact bound_of_isLocallyAnalytic Proof.isLocallyAnalytic_botL
    | succ k' =>
      have hmem : C ∈ (0 : Multiset (Formula α)) := by
        rw [hΩ]; exact Multiset.mem_add.mpr (Or.inr (Multiset.mem_replicate.mpr ⟨by omega, rfl⟩))
      exact (Multiset.notMem_zero C hmem).elim
  | @cut Γ' Δ' E d₁ d₂ ih₁ ih₂ =>
    cases k with
    | zero =>
      simp only [Multiset.replicate_zero, Multiset.add_zero] at hΩ
      subst hΩ
      refine ⟨(Proof.cut E d₁ d₂).cast rfl (by rw [repM_zero, Multiset.add_zero]), ?_, ?_⟩
      · rw [Proof.cutFormulas_cast]
      · intro hla; rw [bound_cast]; exact bound_of_isLocallyAnalytic hla
    | succ k' =>
      by_cases hEC : E = C
      · subst E
        have hprem : C ::ₘ Δ' = U + Multiset.replicate (k' + 2) C := by
          rw [hΩ, ← Multiset.add_cons, ← Multiset.replicate_succ]
        obtain ⟨q, hq_le, hq_b⟩ := ih₁ hprem
        have hR₁ : U + repM (k' + 1 + 1) Ψ = Ψ + Ψ + (U + repM k' Ψ) := by
          ext x; simp only [Multiset.count_add, count_repM]; ring
        have hR₂ : Ψ + (U + repM k' Ψ) = U + repM (k' + 1) Ψ := by
          ext x; simp only [Multiset.count_add, count_repM]; ring
        refine ⟨(Proof.contr (Γ := Γ') (Φ := 0) (Δ := Ψ) (Ψ := U + repM k' Ψ)
          (q.cast (show Γ' = Γ' + 0 + 0 by simp only [Multiset.add_zero]) hR₁)).cast
          (show Γ' + 0 = Γ' by simp only [Multiset.add_zero]) hR₂, ?_, ?_⟩
        · rw [Proof.cutFormulas_cast, Proof.cutFormulas_contr, Proof.cutFormulas_cast,
            Proof.cutFormulas_cut]
          exact le_trans hq_le (le_trans (Multiset.le_add_right _ _) (Multiset.le_cons_self _ _))
        · intro hla
          rw [Proof.isLocallyAnalytic_cut_iff] at hla
          rw [bound_cast]
          exact bound_contr ((bound_cast _ hR₁ q).mpr (hq_b hla.2.1))
      · obtain ⟨q₁, hq₁_le, hq₁_b⟩ := ih₁ (by rw [hΩ, Multiset.cons_add])
        obtain ⟨q₂, hq₂_le, hq₂_b⟩ := ih₂ hΩ
        refine ⟨Proof.cut E (q₁.cast rfl (Multiset.cons_add E U _)) q₂, ?_, ?_⟩
        · rw [Proof.cutFormulas_cut, Proof.cutFormulas_cast, Proof.cutFormulas_cut]
          exact Multiset.cons_le_cons E (multiset_add_le_add hq₁_le hq₂_le)
        · intro hla
          rw [Proof.isLocallyAnalytic_cut_iff] at hla
          have hr := hRed hEC (Nat.succ_pos k') (hΩ ▸ hla.1)
          have hb₁ := hq₁_b hla.2.1
          have hb₂ := hq₂_b hla.2.2
          cases keepLA
          · simp only [Bound, Proof.allNonAnalyticLt_cut_iff, Proof.allNonAnalyticLt_cast] at *
            exact ⟨hr, hb₁, hb₂⟩
          · simp only [Bound, Proof.isLocallyAnalytic_cut_iff, Proof.isLocallyAnalytic_cast] at *
            exact ⟨hr, hb₁, hb₂⟩
  | @w Γ' Δ' Φ₁ Ψ₁ d' ih =>
    obtain ⟨U₁, U₂, k₁, k₂, hΔ', hΨ₁, hU, hk⟩ := multiset_riesz_replicate hΩ
    obtain ⟨q, hq_le, hq_b⟩ := ih hΔ'
    have hcast : (U₁ + repM k₁ Ψ) + (U₂ + repM k₂ Ψ) = U + repM k Ψ := by
      rw [hU, hk, repM_add]
      ext x; simp only [Multiset.count_add]; ring
    refine ⟨(Proof.w Φ₁ (U₂ + repM k₂ Ψ) q).cast rfl hcast, ?_, ?_⟩
    · rw [Proof.cutFormulas_cast, Proof.cutFormulas_w, Proof.cutFormulas_w]; exact hq_le
    · intro hla
      rw [Proof.isLocallyAnalytic_w] at hla
      exact (bound_cast rfl hcast _).mpr (bound_w _ _ (hq_b hla))
  | @contr Γ₁ Φ₁ Δ₁ Ψ₁ d' ih =>
    obtain ⟨U₁, U₂, k₁, k₂, hΔ₁, hΨ₁, hU, hk⟩ := multiset_riesz_replicate hΩ
    have hprem : Δ₁ + Δ₁ + Ψ₁ = (U₁ + U₁ + U₂) + Multiset.replicate (k₁ + k₁ + k₂) C := by
      rw [hΔ₁, hΨ₁]
      ext x; simp only [Multiset.count_add, Multiset.count_replicate]; split_ifs <;> ring
    obtain ⟨q, hq_le, hq_b⟩ := ih hprem
    have hcast₁ : (U₁ + U₁ + U₂) + repM (k₁ + k₁ + k₂) Ψ =
        (U₁ + repM k₁ Ψ) + (U₁ + repM k₁ Ψ) + (U₂ + repM k₂ Ψ) := by
      ext x; simp only [Multiset.count_add, count_repM]; ring
    have hcast₂ : (U₁ + repM k₁ Ψ) + (U₂ + repM k₂ Ψ) = U + repM k Ψ := by
      rw [hU, hk, repM_add]
      ext x; simp only [Multiset.count_add]; ring
    refine ⟨(Proof.contr (q.cast rfl hcast₁)).cast rfl hcast₂, ?_, ?_⟩
    · rw [Proof.cutFormulas_cast, Proof.cutFormulas_contr, Proof.cutFormulas_cast,
        Proof.cutFormulas_contr]
      exact hq_le
    · intro hla
      rw [Proof.isLocallyAnalytic_contr] at hla
      exact (bound_cast rfl hcast₂ _).mpr (bound_contr ((bound_cast rfl hcast₁ q).mpr (hq_b hla)))
  | @negL Γ' Δ' A d' ih =>
    obtain ⟨q, hq_le, hq_b⟩ := ih (by rw [hΩ, Multiset.cons_add])
    refine ⟨Proof.negL (q.cast rfl (Multiset.cons_add A U _)), ?_, ?_⟩
    · rw [Proof.cutFormulas_negL, Proof.cutFormulas_cast, Proof.cutFormulas_negL]; exact hq_le
    · intro hla
      rw [Proof.isLocallyAnalytic_negL] at hla
      exact bound_negL ((bound_cast rfl _ q).mpr (hq_b hla))
  | @negR Γ' Δ' A d' ih =>
    have hne : Formula.neg A ≠ C := fun h ↦ hC_neg A h.symm
    obtain ⟨U', hU, hΔ'⟩ := multiset_cons_eq_add_replicate_of_ne hne hΩ
    obtain ⟨q, hq_le, hq_b⟩ := ih hΔ'
    have hcast : Formula.neg A ::ₘ (U' + repM k Ψ) = U + repM k Ψ := by
      rw [hU, Multiset.cons_add]
    refine ⟨(Proof.negR q).cast rfl hcast, ?_, ?_⟩
    · rw [Proof.cutFormulas_cast, Proof.cutFormulas_negR, Proof.cutFormulas_negR]; exact hq_le
    · intro hla
      rw [Proof.isLocallyAnalytic_negR] at hla
      exact (bound_cast rfl hcast _).mpr (bound_negR (hq_b hla))
  | @andL Γ' Δ' A B d' ih =>
    obtain ⟨q, hq_le, hq_b⟩ := ih hΩ
    refine ⟨Proof.andL q, ?_, ?_⟩
    · rw [Proof.cutFormulas_andL, Proof.cutFormulas_andL]; exact hq_le
    · intro hla
      rw [Proof.isLocallyAnalytic_andL] at hla
      exact bound_andL (hq_b hla)
  | @andR Γ' Δ' A B d₁ d₂ ih₁ ih₂ =>
    by_cases hAB : Formula.and A B = C
    · cases k with
      | zero =>
        simp only [Multiset.replicate_zero, Multiset.add_zero] at hΩ
        subst hΩ
        refine ⟨(Proof.andR d₁ d₂).cast rfl (by rw [repM_zero, Multiset.add_zero]), ?_, ?_⟩
        · rw [Proof.cutFormulas_cast]
        · intro hla; rw [bound_cast]; exact bound_of_isLocallyAnalytic hla
      | succ k' =>
        have hΔ' := multiset_cons_eq_add_replicate_of_pos (Nat.succ_pos k') (hAB ▸ hΩ)
        simp only [Nat.succ_sub_one] at hΔ'
        obtain ⟨p₁, hp₁_le, hp₁_b⟩ := ih₁ (by rw [hΔ', Multiset.cons_add])
        obtain ⟨p₂, hp₂_le, hp₂_b⟩ := ih₂ (by rw [hΔ', Multiset.cons_add])
        obtain ⟨q, hq_le, hq_b⟩ := hAndR p₁ p₂ hAB.symm
        refine ⟨q, ?_, ?_⟩
        · rw [Proof.cutFormulas_andR]; exact le_trans hq_le (multiset_add_le_add hp₁_le hp₂_le)
        · intro hla
          rw [Proof.isLocallyAnalytic_andR] at hla
          exact hq_b ⟨hp₁_b hla.1, hp₂_b hla.2⟩
    · obtain ⟨U', hU, hΔ'⟩ := multiset_cons_eq_add_replicate_of_ne hAB hΩ
      obtain ⟨q₁, hq₁_le, hq₁_b⟩ := ih₁ (by rw [hΔ', Multiset.cons_add])
      obtain ⟨q₂, hq₂_le, hq₂_b⟩ := ih₂ (by rw [hΔ', Multiset.cons_add])
      have hcast : Formula.and A B ::ₘ (U' + repM k Ψ) = U + repM k Ψ := by
        rw [hU, Multiset.cons_add]
      refine ⟨(Proof.andR (q₁.cast rfl (Multiset.cons_add A U' _))
        (q₂.cast rfl (Multiset.cons_add B U' _))).cast rfl hcast, ?_, ?_⟩
      · rw [Proof.cutFormulas_cast, Proof.cutFormulas_andR, Proof.cutFormulas_cast,
          Proof.cutFormulas_cast, Proof.cutFormulas_andR]
        exact multiset_add_le_add hq₁_le hq₂_le
      · intro hla
        rw [Proof.isLocallyAnalytic_andR] at hla
        exact (bound_cast rfl hcast _).mpr
          (bound_andR ((bound_cast rfl _ q₁).mpr (hq₁_b hla.1))
            ((bound_cast rfl _ q₂).mpr (hq₂_b hla.2)))
  | @orL Γ' Δ' A B d₁ d₂ ih₁ ih₂ =>
    obtain ⟨q₁, hq₁_le, hq₁_b⟩ := ih₁ hΩ
    obtain ⟨q₂, hq₂_le, hq₂_b⟩ := ih₂ hΩ
    refine ⟨Proof.orL q₁ q₂, ?_, ?_⟩
    · rw [Proof.cutFormulas_orL, Proof.cutFormulas_orL]; exact multiset_add_le_add hq₁_le hq₂_le
    · intro hla
      rw [Proof.isLocallyAnalytic_orL] at hla
      exact bound_orL (hq₁_b hla.1) (hq₂_b hla.2)
  | @orR Γ' Δ' A B d' ih =>
    by_cases hAB : Formula.or A B = C
    · cases k with
      | zero =>
        simp only [Multiset.replicate_zero, Multiset.add_zero] at hΩ
        subst hΩ
        refine ⟨(Proof.orR d').cast rfl (by rw [repM_zero, Multiset.add_zero]), ?_, ?_⟩
        · rw [Proof.cutFormulas_cast]
        · intro hla; rw [bound_cast]; exact bound_of_isLocallyAnalytic hla
      | succ k' =>
        have hΔ' := multiset_cons_eq_add_replicate_of_pos (Nat.succ_pos k') (hAB ▸ hΩ)
        simp only [Nat.succ_sub_one] at hΔ'
        obtain ⟨p, hp_le, hp_b⟩ := ih (by rw [hΔ', Multiset.cons_add, Multiset.cons_add])
        obtain ⟨q, hq_le, hq_b⟩ := hOrR p hAB.symm
        refine ⟨q, ?_, ?_⟩
        · rw [Proof.cutFormulas_orR]; exact le_trans hq_le hp_le
        · intro hla; rw [Proof.isLocallyAnalytic_orR] at hla; exact hq_b (hp_b hla)
    · obtain ⟨U', hU, hΔ'⟩ := multiset_cons_eq_add_replicate_of_ne hAB hΩ
      obtain ⟨q, hq_le, hq_b⟩ := ih (by rw [hΔ', Multiset.cons_add, Multiset.cons_add])
      have hcast : Formula.or A B ::ₘ (U' + repM k Ψ) = U + repM k Ψ := by
        rw [hU, Multiset.cons_add]
      refine ⟨(Proof.orR (q.cast rfl (by rw [Multiset.cons_add, Multiset.cons_add]))).cast
        rfl hcast, ?_, ?_⟩
      · rw [Proof.cutFormulas_cast, Proof.cutFormulas_orR, Proof.cutFormulas_cast,
          Proof.cutFormulas_orR]
        exact hq_le
      · intro hla
        rw [Proof.isLocallyAnalytic_orR] at hla
        exact (bound_cast rfl hcast _).mpr (bound_orR ((bound_cast rfl _ q).mpr (hq_b hla)))
  | @impL Γ' Δ' A B d₁ d₂ ih₁ ih₂ =>
    obtain ⟨q₁, hq₁_le, hq₁_b⟩ := ih₁ (by rw [hΩ, Multiset.cons_add])
    obtain ⟨q₂, hq₂_le, hq₂_b⟩ := ih₂ hΩ
    refine ⟨Proof.impL (q₁.cast rfl (Multiset.cons_add A U _)) q₂, ?_, ?_⟩
    · rw [Proof.cutFormulas_impL, Proof.cutFormulas_cast, Proof.cutFormulas_impL]
      exact multiset_add_le_add hq₁_le hq₂_le
    · intro hla
      rw [Proof.isLocallyAnalytic_impL] at hla
      exact bound_impL ((bound_cast rfl _ q₁).mpr (hq₁_b hla.1)) (hq₂_b hla.2)
  | @impR Γ' Δ' A B d' ih =>
    have hne : Formula.imp A B ≠ C := fun h ↦ hC_imp A B h.symm
    obtain ⟨U', hU, hΔ'⟩ := multiset_cons_eq_add_replicate_of_ne hne hΩ
    obtain ⟨q, hq_le, hq_b⟩ := ih (by rw [hΔ', Multiset.cons_add])
    have hcast : Formula.imp A B ::ₘ (U' + repM k Ψ) = U + repM k Ψ := by
      rw [hU, Multiset.cons_add]
    refine ⟨(Proof.impR (q.cast rfl (Multiset.cons_add B U' _))).cast rfl hcast, ?_, ?_⟩
    · rw [Proof.cutFormulas_cast, Proof.cutFormulas_impR, Proof.cutFormulas_cast,
        Proof.cutFormulas_impR]
      exact hq_le
    · intro hla
      rw [Proof.isLocallyAnalytic_impR] at hla
      exact (bound_cast rfl hcast _).mpr (bound_impR ((bound_cast rfl _ q).mpr (hq_b hla)))
  | @boxL Γ' Δ' A d' ih =>
    obtain ⟨q, hq_le, hq_b⟩ := ih hΩ
    refine ⟨Proof.boxL q, ?_, ?_⟩
    · rw [Proof.cutFormulas_boxL, Proof.cutFormulas_boxL]; exact hq_le
    · intro hla
      rw [Proof.isLocallyAnalytic_boxL] at hla
      exact bound_boxL (hq_b hla)
  | @boxR Γ₀ Θ₀ A d₀ _ =>
    cases k with
    | zero =>
      simp only [Multiset.replicate_zero, Multiset.add_zero] at hΩ
      subst hΩ
      refine ⟨(Proof.boxR d₀).cast rfl (by rw [repM_zero, Multiset.add_zero]), ?_, ?_⟩
      · rw [Proof.cutFormulas_cast]
      · intro hla; rw [bound_cast]; exact bound_of_isLocallyAnalytic hla
    | succ k' =>
      have hmem : C ∈ Formula.box A ::ₘ Θ₀.map Formula.box := by
        rw [hΩ]
        exact Multiset.mem_add.mpr (Or.inr (Multiset.mem_replicate.mpr ⟨Nat.succ_ne_zero k', rfl⟩))
      rcases Multiset.mem_cons.mp hmem with rfl | hmem'
      · exact (hC_box A rfl).elim
      · obtain ⟨B, _, rfl⟩ := Multiset.mem_map.mp hmem'
        exact (hC_box B rfl).elim

private theorem repM_pair_cast (A B : Formula α) (U : Multiset (Formula α)) (k : ℕ) :
    (A ::ₘ B ::ₘ U) + repM k (A ::ₘ {B}) = U + repM (k + 1) (A ::ₘ {B}) := by
  classical
  ext F
  simp only [Multiset.count_add, Multiset.count_cons, count_repM, Multiset.count_singleton]
  split_ifs <;> ring

private theorem repM_singleton_cast (A : Formula α) (U : Multiset (Formula α)) (k : ℕ) :
    (A ::ₘ U) + repM k {A} = U + repM (k + 1) {A} := by
  classical
  ext F
  simp only [Multiset.count_add, Multiset.count_cons, count_repM, Multiset.count_singleton]
  split_ifs <;> ring

/-- Cut-preserving invertibility of `∧_L` in `S5` (Section 4, item 2 & Section 4.1, line 1197):
from an `S5` proof of `Γ, A ∧ B ⇒ Δ`, obtain a proof of `Γ, A, B ⇒ Δ` with no new cuts
(`d'.cutFormulas ≤ d.cutFormulas`). -/
theorem invert_andL {Γ Δ : Multiset (Formula α)} {A B : Formula α}
    (d : Proof (.and A B ::ₘ Γ) Δ) :
    ∃ d' : Proof (A ::ₘ B ::ₘ Γ) Δ,
      d'.cutFormulas ≤ d.cutFormulas ∧ (d.IsLocallyAnalytic → d'.IsLocallyAnalytic) := by
  have hΛ : Formula.and A B ::ₘ Γ = Γ + Multiset.replicate 1 (.and A B) := by
    rw [Multiset.replicate_one, Multiset.add_comm, Multiset.singleton_add]
  obtain ⟨q, hq_le, hq_b⟩ := invertAntS5 (C := .and A B) (Ψ := A ::ₘ {B}) true
    (fun _ h ↦ nomatch h) (fun h ↦ nomatch h) (fun _ h ↦ nomatch h)
    (fun _ _ h ↦ nomatch h) (fun _ h ↦ nomatch h)
    (fun {A' B' U Δ' k} p hEq ↦ by
      have ⟨hAeq, hBeq⟩ : A = A' ∧ B = B' := Formula.and.inj hEq
      subst hAeq; subst hBeq
      refine ⟨p.cast (repM_pair_cast A B U k) rfl, by rw [Proof.cutFormulas_cast],
        fun hp ↦ (bound_cast (repM_pair_cast A B U k) rfl p).mpr hp⟩)
    (fun _ _ h ↦ nomatch h)
    (fun {E U Δ' k} hne hk hanal ↦ by
      rw [isAnalyticCut_iff, Sequent.hasSubformula_iff] at hanal ⊢
      rcases hanal with ⟨F, hF, hEF⟩ | ⟨F, hF, hEF⟩
      · rcases Multiset.mem_add.mp hF with hFU | hFrep
        · exact Or.inl ⟨F, Multiset.mem_add.mpr (Or.inl hFU), hEF⟩
        · rw [(Multiset.mem_replicate.mp hFrep).2] at hEF
          cases hEF with
          | refl => exact (hne rfl).elim
          | andLeft hEA =>
            have hmemA : A ∈ repM k (A ::ₘ ({B} : Multiset (Formula α))) := by
              obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
              rw [repM_succ]
              exact Multiset.mem_add.mpr (Or.inr (Multiset.mem_cons_self _ _))
            exact Or.inl ⟨A, Multiset.mem_add.mpr (Or.inr hmemA), hEA⟩
          | andRight hEB =>
            have hmemB : B ∈ repM k (A ::ₘ ({B} : Multiset (Formula α))) := by
              obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
              rw [repM_succ]
              exact Multiset.mem_add.mpr
                (Or.inr (Multiset.mem_cons_of_mem (Multiset.mem_singleton_self _)))
            exact Or.inl ⟨B, Multiset.mem_add.mpr (Or.inr hmemB), hEB⟩
      · exact Or.inr ⟨F, hF, hEF⟩)
    d hΛ
  have hcast : Γ + repM 1 (A ::ₘ {B}) = A ::ₘ B ::ₘ Γ := by
    rw [repM_succ, repM_zero, Multiset.zero_add, Multiset.add_comm Γ (A ::ₘ {B}),
      Multiset.cons_add, Multiset.singleton_add]
  refine ⟨q.cast hcast rfl, ?_, ?_⟩
  · rw [Proof.cutFormulas_cast]; exact hq_le
  · intro hla; rw [Proof.isLocallyAnalytic_cast]; exact hq_b hla

/-- Cut-preserving left invertibility of `∧_R` in `S5` (Section 4, item 2 & Section 4.1,
line 1197). -/
theorem invert_andR_left {Γ Δ : Multiset (Formula α)} {A B : Formula α}
    (d : Proof Γ (.and A B ::ₘ Δ)) :
    ∃ d' : Proof Γ (A ::ₘ Δ),
      d'.cutFormulas ≤ d.cutFormulas ∧
      (d.IsLocallyAnalytic → d'.AllNonAnalyticLt (Formula.and A B).size) := by
  have hΩ : Formula.and A B ::ₘ Δ = Δ + Multiset.replicate 1 (.and A B) := by
    rw [Multiset.replicate_one, Multiset.add_comm, Multiset.singleton_add]
  obtain ⟨q, hq_le, hq_b⟩ := invertSucS5 (C := .and A B) (Ψ := {A}) false
    (fun _ h ↦ nomatch h) (fun h ↦ nomatch h) (fun _ h ↦ nomatch h)
    (fun _ _ h ↦ nomatch h) (fun _ h ↦ nomatch h)
    (fun {A' B' Γ' U k} p₁ _ hEq ↦ by
      have ⟨hAeq, hBeq⟩ : A = A' ∧ B = B' := Formula.and.inj hEq
      subst hAeq; subst hBeq
      refine ⟨p₁.cast rfl (repM_singleton_cast A U k), ?_, ?_⟩
      · rw [Proof.cutFormulas_cast]; exact Multiset.le_add_right _ _
      · rintro ⟨hp₁, _⟩; exact (bound_cast rfl (repM_singleton_cast A U k) p₁).mpr hp₁)
    (fun _ h ↦ nomatch h)
    (fun {E Γ' U k} hne _ hanal ↦ redSucLt hne hanal)
    d hΩ
  have hcast : Δ + repM 1 {A} = A ::ₘ Δ := by
    rw [repM_succ, repM_zero, Multiset.zero_add, Multiset.add_comm Δ {A}, Multiset.singleton_add]
  refine ⟨q.cast rfl hcast, ?_, ?_⟩
  · rw [Proof.cutFormulas_cast]; exact hq_le
  · intro hla; rw [Proof.allNonAnalyticLt_cast]; exact hq_b hla

/-- Cut-preserving right invertibility of `∧_R` in `S5` (Section 4, item 2 & Section 4.1,
line 1197). -/
theorem invert_andR_right {Γ Δ : Multiset (Formula α)} {A B : Formula α}
    (d : Proof Γ (.and A B ::ₘ Δ)) :
    ∃ d' : Proof Γ (B ::ₘ Δ),
      d'.cutFormulas ≤ d.cutFormulas ∧
      (d.IsLocallyAnalytic → d'.AllNonAnalyticLt (Formula.and A B).size) := by
  have hΩ : Formula.and A B ::ₘ Δ = Δ + Multiset.replicate 1 (.and A B) := by
    rw [Multiset.replicate_one, Multiset.add_comm, Multiset.singleton_add]
  obtain ⟨q, hq_le, hq_b⟩ := invertSucS5 (C := .and A B) (Ψ := {B}) false
    (fun _ h ↦ nomatch h) (fun h ↦ nomatch h) (fun _ h ↦ nomatch h)
    (fun _ _ h ↦ nomatch h) (fun _ h ↦ nomatch h)
    (fun {A' B' Γ' U k} _ p₂ hEq ↦ by
      have ⟨hAeq, hBeq⟩ : A = A' ∧ B = B' := Formula.and.inj hEq
      subst hAeq; subst hBeq
      refine ⟨p₂.cast rfl (repM_singleton_cast B U k), ?_, ?_⟩
      · rw [Proof.cutFormulas_cast]; exact Multiset.le_add_left _ _
      · rintro ⟨_, hp₂⟩; exact (bound_cast rfl (repM_singleton_cast B U k) p₂).mpr hp₂)
    (fun _ h ↦ nomatch h)
    (fun {E Γ' U k} hne _ hanal ↦ redSucLt hne hanal)
    d hΩ
  have hcast : Δ + repM 1 {B} = B ::ₘ Δ := by
    rw [repM_succ, repM_zero, Multiset.zero_add, Multiset.add_comm Δ {B}, Multiset.singleton_add]
  refine ⟨q.cast rfl hcast, ?_, ?_⟩
  · rw [Proof.cutFormulas_cast]; exact hq_le
  · intro hla; rw [Proof.allNonAnalyticLt_cast]; exact hq_b hla

/-- Cut-preserving invertibility of `∨_R` in `S5` (Section 4, item 2 & Section 4.1, line 1197). -/
theorem invert_orR {Γ Δ : Multiset (Formula α)} {A B : Formula α}
    (d : Proof Γ (.or A B ::ₘ Δ)) :
    ∃ d' : Proof Γ (A ::ₘ B ::ₘ Δ),
      d'.cutFormulas ≤ d.cutFormulas ∧ (d.IsLocallyAnalytic → d'.IsLocallyAnalytic) := by
  have hΩ : Formula.or A B ::ₘ Δ = Δ + Multiset.replicate 1 (.or A B) := by
    rw [Multiset.replicate_one, Multiset.add_comm, Multiset.singleton_add]
  obtain ⟨q, hq_le, hq_b⟩ := invertSucS5 (C := .or A B) (Ψ := A ::ₘ {B}) true
    (fun _ h ↦ nomatch h) (fun h ↦ nomatch h) (fun _ h ↦ nomatch h)
    (fun _ _ h ↦ nomatch h) (fun _ h ↦ nomatch h)
    (fun _ _ h ↦ nomatch h)
    (fun {A' B' Γ' U k} p hEq ↦ by
      have ⟨hAeq, hBeq⟩ : A = A' ∧ B = B' := Formula.or.inj hEq
      subst hAeq; subst hBeq
      refine ⟨p.cast rfl (repM_pair_cast A B U k), by rw [Proof.cutFormulas_cast],
        fun hp ↦ (bound_cast rfl (repM_pair_cast A B U k) p).mpr hp⟩)
    (fun {E Γ' U k} hne hk hanal ↦ by
      rw [isAnalyticCut_iff, Sequent.hasSubformula_iff] at hanal ⊢
      rcases hanal with ⟨F, hF, hEF⟩ | ⟨F, hF, hEF⟩
      · exact Or.inl ⟨F, hF, hEF⟩
      · rcases Multiset.mem_add.mp hF with hFU | hFrep
        · exact Or.inr ⟨F, Multiset.mem_add.mpr (Or.inl hFU), hEF⟩
        · rw [(Multiset.mem_replicate.mp hFrep).2] at hEF
          cases hEF with
          | refl => exact (hne rfl).elim
          | orLeft hEA =>
            have hmemA : A ∈ repM k (A ::ₘ ({B} : Multiset (Formula α))) := by
              obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
              rw [repM_succ]
              exact Multiset.mem_add.mpr (Or.inr (Multiset.mem_cons_self _ _))
            exact Or.inr ⟨A, Multiset.mem_add.mpr (Or.inr hmemA), hEA⟩
          | orRight hEB =>
            have hmemB : B ∈ repM k (A ::ₘ ({B} : Multiset (Formula α))) := by
              obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
              rw [repM_succ]
              exact Multiset.mem_add.mpr
                (Or.inr (Multiset.mem_cons_of_mem (Multiset.mem_singleton_self _)))
            exact Or.inr ⟨B, Multiset.mem_add.mpr (Or.inr hmemB), hEB⟩)
    d hΩ
  have hcast : Δ + repM 1 (A ::ₘ {B}) = A ::ₘ B ::ₘ Δ := by
    rw [repM_succ, repM_zero, Multiset.zero_add, Multiset.add_comm Δ (A ::ₘ {B}),
      Multiset.cons_add, Multiset.singleton_add]
  refine ⟨q.cast rfl hcast, ?_, ?_⟩
  · rw [Proof.cutFormulas_cast]; exact hq_le
  · intro hla; rw [Proof.isLocallyAnalytic_cast]; exact hq_b hla

/-- Cut-preserving left invertibility of `∨_L` in `S5` (Section 4, item 2 & Section 4.1,
line 1197). -/
theorem invert_orL_left {Γ Δ : Multiset (Formula α)} {A B : Formula α}
    (d : Proof (.or A B ::ₘ Γ) Δ) :
    ∃ d' : Proof (A ::ₘ Γ) Δ,
      d'.cutFormulas ≤ d.cutFormulas ∧
      (d.IsLocallyAnalytic → d'.AllNonAnalyticLt (Formula.or A B).size) := by
  have hΛ : Formula.or A B ::ₘ Γ = Γ + Multiset.replicate 1 (.or A B) := by
    rw [Multiset.replicate_one, Multiset.add_comm, Multiset.singleton_add]
  obtain ⟨q, hq_le, hq_b⟩ := invertAntS5 (C := .or A B) (Ψ := {A}) false
    (fun _ h ↦ nomatch h) (fun h ↦ nomatch h) (fun _ h ↦ nomatch h)
    (fun _ _ h ↦ nomatch h) (fun _ h ↦ nomatch h)
    (fun _ h ↦ nomatch h)
    (fun {A' B' U Δ' k} p₁ _ hEq ↦ by
      have ⟨hAeq, hBeq⟩ : A = A' ∧ B = B' := Formula.or.inj hEq
      subst hAeq; subst hBeq
      refine ⟨p₁.cast (repM_singleton_cast A U k) rfl, ?_, ?_⟩
      · rw [Proof.cutFormulas_cast]; exact Multiset.le_add_right _ _
      · rintro ⟨hp₁, _⟩; exact (bound_cast (repM_singleton_cast A U k) rfl p₁).mpr hp₁)
    (fun {E U Δ' k} hne _ hanal ↦ redAntLt hne hanal)
    d hΛ
  have hcast : Γ + repM 1 {A} = A ::ₘ Γ := by
    rw [repM_succ, repM_zero, Multiset.zero_add, Multiset.add_comm Γ {A}, Multiset.singleton_add]
  refine ⟨q.cast hcast rfl, ?_, ?_⟩
  · rw [Proof.cutFormulas_cast]; exact hq_le
  · intro hla; rw [Proof.allNonAnalyticLt_cast]; exact hq_b hla

/-- Cut-preserving right invertibility of `∨_L` in `S5` (Section 4, item 2 & Section 4.1,
line 1197). -/
theorem invert_orL_right {Γ Δ : Multiset (Formula α)} {A B : Formula α}
    (d : Proof (.or A B ::ₘ Γ) Δ) :
    ∃ d' : Proof (B ::ₘ Γ) Δ,
      d'.cutFormulas ≤ d.cutFormulas ∧
      (d.IsLocallyAnalytic → d'.AllNonAnalyticLt (Formula.or A B).size) := by
  have hΛ : Formula.or A B ::ₘ Γ = Γ + Multiset.replicate 1 (.or A B) := by
    rw [Multiset.replicate_one, Multiset.add_comm, Multiset.singleton_add]
  obtain ⟨q, hq_le, hq_b⟩ := invertAntS5 (C := .or A B) (Ψ := {B}) false
    (fun _ h ↦ nomatch h) (fun h ↦ nomatch h) (fun _ h ↦ nomatch h)
    (fun _ _ h ↦ nomatch h) (fun _ h ↦ nomatch h)
    (fun _ h ↦ nomatch h)
    (fun {A' B' U Δ' k} _ p₂ hEq ↦ by
      have ⟨hAeq, hBeq⟩ : A = A' ∧ B = B' := Formula.or.inj hEq
      subst hAeq; subst hBeq
      refine ⟨p₂.cast (repM_singleton_cast B U k) rfl, ?_, ?_⟩
      · rw [Proof.cutFormulas_cast]; exact Multiset.le_add_left _ _
      · rintro ⟨_, hp₂⟩; exact (bound_cast (repM_singleton_cast B U k) rfl p₂).mpr hp₂)
    (fun {E U Δ' k} hne _ hanal ↦ redAntLt hne hanal)
    d hΛ
  have hcast : Γ + repM 1 {B} = B ::ₘ Γ := by
    rw [repM_succ, repM_zero, Multiset.zero_add, Multiset.add_comm Γ {B}, Multiset.singleton_add]
  refine ⟨q.cast hcast rfl, ?_, ?_⟩
  · rw [Proof.cutFormulas_cast]; exact hq_le
  · intro hla; rw [Proof.allNonAnalyticLt_cast]; exact hq_b hla

end S5

end Papers.arxiv_2203_01600
