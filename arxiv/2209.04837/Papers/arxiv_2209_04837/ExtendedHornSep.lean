module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shiguang Feng, Xishun Zhao, "The Complexity
   and Expressive Power of Second-Order Extended Logic", arXiv:2209.04837,
   https://arxiv.org/abs/2209.04837. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_04837.ExtendedHorn
public import Papers.arxiv_2209_04837.DatalogSeparation
public import Papers.arxiv_2209_04837.Expressiveness
import Mathlib.ModelTheory.Satisfiability
import Mathlib.Tactic.FinCases

/-!
# Infinite-Structure Separation: `SO-EHORN^r ⊈ Π¹₁` Over All Structures

While **Theorem 4** proves `SO-EHORN^r ≡ Π¹₁` on all **finite** structures, this module
establishes unconditionally that `SO-EHORN^r` (and even its `Π²₁` fragment `Π²₁-EHORN^r`) is
**not** contained in `Π¹₁` over arbitrary (infinite) structures:

* Using `dagFormula : DatalogFormula digraphLang 0` and Proposition 4
  (`prop4_datalog_to_soHorn`), `¬ dagFormula` is expressed on all structures by an existential
  `SO-HORN^r` formula, hence by a `Π²₁-EHORN^r` (and `SO-EHORN^r`) formula `Φ`.
* Via an explicit pre-fixed point, `¬ dagFormula` holds in every directed graph admitting an
  infinite forward chain `f 0 → f 1 → f 2 → ⋯`, while `dagFormula` holds on every finite
  directed path `P_M`.
* By first-order compactness (`Theory.isSatisfiable_iff_isFinitelySatisfiable`), any `Π¹₁`
  formula `Ψ` agreeing with `Φ` on all finite paths `P_M` must fail on some digraph with an
  infinite forward chain where `Φ` holds (`soEhornR_not_subset_pi11_all`).
-/

public section

namespace Papers.arxiv_2209_04837

open FirstOrder Language Structure

/-- If a directed graph `(M, E)` contains an infinite forward chain `f 0 → f 1 → f 2 → ⋯`, then
`dagFormula` is false on `M`. -/
theorem not_realize_dagFormula_of_chain {M : Type*} [digraphLang.Structure M]
    (f : ℕ → M) (hf : ∀ n : ℕ, RelMap dirEdge ![f n, f (n + 1)]) :
    ¬ dagFormula.Realize (M := M) Fin.elim0 := by
  let R : RelInterp dagArity M
    | ⟨0, _⟩ => {xs | ¬ ∃ k : ℕ, xs 0 = f (k + 1) ∧ xs 1 = f k}
    | ⟨1, _⟩ => {xs | ∀ k : ℕ, xs 0 ≠ f k}
    | ⟨2, _⟩ => ∅
  have hpre : dagProg.step M R ≤ R := by
    intro i xs hStep
    obtain ⟨r, hr, x, ⟨hBody, hLits, _⟩, hHead⟩ := hStep
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · have hi : i = 0 := (congrArg Sigma.fst hHead).symm
      subst hi
      cases hHead
      rintro ⟨k, hk1, hk0⟩
      have hLit := hLits _ (List.mem_singleton.mpr rfl)
      simp only [Literal.realize_mk, Bool.false_eq_true, ↓reduceIte,
        AtomFormula.realize_rel] at hLit
      apply hLit
      have hArgs : (fun j => Term.realize x ((![Term.var 0, Term.var 1] :
          Fin 2 → digraphLang.Term (Fin 2)) j)) = ![f k, f (k + 1)] := by
        funext j
        fin_cases j
        · exact hk0
        · exact hk1
      rw [hArgs]
      exact hf k
    · have hi : i = 0 := (congrArg Sigma.fst hHead).symm
      subst hi
      cases hHead
      rintro ⟨k, hk1, _⟩
      have hB := hBody _ (List.mem_singleton.mpr rfl)
      rw [RevisedAtom.holds_ofAtom] at hB
      rw [RelAtom.holds_def] at hB
      have hMem : ![x 1] ∈ R 1 := by
        convert hB using 1; funext j; fin_cases j; rfl
      exact hMem (k + 1) hk1
    · have hi : i = 1 := (congrArg Sigma.fst hHead).symm
      subst hi
      cases hHead
      intro k hxk
      have hB := hBody _ (List.mem_singleton.mpr rfl) (fun _ => f (k + 1))
      have hMem : ![f (k + 1), f k] ∈ R 0 := by
        convert hB using 1
        funext j; fin_cases j
        · rfl
        · exact hxk.symm
      exact hMem ⟨k, rfl, rfl⟩
    · have hi : i = 2 := (congrArg Sigma.fst hHead).symm
      subst hi
      cases hHead
      have hB := hBody _ (List.mem_singleton.mpr rfl) (fun _ => f 0)
      have hMem : ![f 0] ∈ R 1 := by
        convert hB using 1; funext j; fin_cases j; rfl
      exact hMem 0 rfl
  intro hDag
  have hLe := OrderHom.lfp_le (dagProg.step M) hpre
  exact hLe 2 hDag

/-- **Infinite-structure separation `SO-EHORN^r ⊈ Π¹₁`**:
There exists a `Π²₁-EHORN^r` (hence `SO-EHORN^r`) sentence `Φ` over `digraphLang` that is **not**
equivalent over all structures (even all nonempty structures) to any `Π¹₁` formula `Ψ`. -/
theorem soEhornR_not_subset_pi11_all :
    ∃ Φ : SOEHORNFormula digraphLang 0, Φ.IsEHORNR ∧ Φ.IsPi21 ∧
      ¬ ∃ Ψ : Pi11Formula digraphLang 0,
        ∀ (M : Type) [digraphLang.Structure M] [Nonempty M],
          Φ.Realize (M := M) Fin.elim0 ↔ Ψ.Realize (M := M) Fin.elim0 := by
  obtain ⟨Φ₀, hEx₀, _, _, hR₀, hEq₀⟩ := prop4_datalog_to_soHorn.{0, 0, 0} dagFormula
  let Φ := SOEHORNFormula.ofSOHorn Φ₀
  have hEHORNR : Φ.IsEHORNR := SOEHORNFormula.ofSOHorn_isEHORNR hEx₀
  have hPi21 : Φ.IsPi21 := SOEHORNFormula.ofSOHorn_isPi21 hEx₀
  have hΦ_eq : ∀ (M : Type) [digraphLang.Structure M],
      Φ.Realize (M := M) Fin.elim0 ↔ ¬ dagFormula.Realize (M := M) Fin.elim0 := fun M _ =>
    (SOEHORNFormula.realize_ofSOHorn Φ₀ (hR₀ dagProg_isDatalogR) Fin.elim0).trans (hEq₀ M _)
  refine ⟨Φ, hEHORNR, hPi21, ?_⟩
  rintro ⟨Ψ, hEquiv⟩
  let L' : Language.{0, 0} := addRels digraphLang Ψ.arity
  let L'' : Language.{0, 0} := L'[[ℕ]]
  let incl : L' →ᴸ L'' := L'.lhomWithConstants ℕ
  let negΨ : L''.Sentence := incl.onSentence (Formula.relabel Fin.elim0 (∼ Ψ.matrix))
  let edgeSent (n : ℕ) : L''.Sentence :=
    BoundedFormula.rel (Sum.inl (Sum.inl dirEdge : L'.Relations 2))
      ![Constants.term (Sum.inr n), Constants.term (Sum.inr (n + 1))]
  let T : L''.Theory := {negΨ} ∪ Set.range edgeSent
  have hFinSat : T.IsFinitelySatisfiable := by
    intro Δ hΔ
    have hBound : ∃ B : ℕ, ∀ s ∈ Δ, (∃ n : ℕ, s = edgeSent n) →
        ∃ n ≤ B, s = edgeSent n := by
      classical
      let fIdx (s : L''.Sentence) : ℕ :=
        if h : ∃ n, s = edgeSent n then Classical.choose h else 0
      refine ⟨Δ.sup fIdx, fun s hs ⟨n, hn⟩ => ?_⟩
      by_cases hSelf : ∃ m, s = edgeSent m
      · refine ⟨Classical.choose hSelf, ?_, Classical.choose_spec hSelf⟩
        have hle : fIdx s ≤ Δ.sup fIdx := Finset.le_sup hs
        dsimp only [fIdx] at hle
        split_ifs at hle
        exact hle
      · exact absurd ⟨n, hn⟩ hSelf
    obtain ⟨B, hB⟩ := hBound
    let K := B + 2
    let instDig : digraphLang.Structure (Fin K) := directedPathStruct K
    let _ : Nonempty (Fin K) := ⟨⟨0, by omega⟩⟩
    have hNotDag : ¬ Φ.Realize (M := Fin K) Fin.elim0 := by
      rw [hΦ_eq (Fin K)]
      exact not_not.mpr (realize_dagFormula_directedPath K)
    have hNotPsi : ¬ Ψ.Realize (M := Fin K) Fin.elim0 := by
      rwa [← hEquiv (Fin K)]
    have hNegEx : ∃ R : RelInterp Ψ.arity (Fin K),
        ¬ @Formula.Realize L' (Fin K) (addRelsStruct (Fin K) R) _ Ψ.matrix Fin.elim0 := by
      simpa [Pi11Formula.realize_def] using hNotPsi
    obtain ⟨R, hNegPsi⟩ := hNegEx
    let instL' : L'.Structure (Fin K) := @addRelsStruct digraphLang _ Ψ.arity (Fin K) instDig R
    let instN : (constantsOn ℕ).Structure (Fin K) :=
      constantsOn.structure fun i => ⟨min i (B + 1), by omega⟩
    let instL'' : L''.Structure (Fin K) :=
      @Language.withConstantsStructure L' (Fin K) instL' ℕ instN
    have hModNeg : @Sentence.Realize L'' (Fin K) instL'' negΨ := by
      rw [@LHom.realize_onSentence L' L'' (Fin K) instL' instL'' incl
        (L'.withConstants_expansion ℕ) (Formula.relabel Fin.elim0 (∼ Ψ.matrix))]
      rw [Sentence.Realize, Formula.realize_relabel]
      simp only [Formula.Realize, BoundedFormula.Realize]
      intro h
      exact hNegPsi ((congrArg (fun f => @Formula.Realize L' (Fin K) instL' (Fin 0) Ψ.matrix f)
        (funext fun i => i.elim0)).mp h)
    have hMod : @Theory.Model L'' (Fin K) instL'' (Δ : L''.Theory) := by
      refine ⟨fun s hs => ?_⟩
      have hsT := hΔ hs
      simp only [T, Set.mem_union, Set.mem_singleton_iff, Set.mem_range] at hsT
      rcases hsT with rfl | ⟨n, rfl⟩
      · exact hModNeg
      · obtain ⟨m, hmB, hEq⟩ := hB (edgeSent n) hs ⟨n, rfl⟩
        rw [hEq]
        rw [Sentence.Realize]
        simp only [edgeSent, Formula.Realize, BoundedFormula.Realize]
        have hTerm : ∀ k : ℕ, @Term.realize L'' (Fin K) instL'' (Empty ⊕ Fin 0)
            (Sum.elim default default) (Constants.term (Sum.inr k)) =
            ⟨min k (B + 1), by omega⟩ := fun k => by
          dsimp only [Constants.term]
          simp only [Term.realize]
          rfl
        have hGoal : @Structure.RelMap L'' (Fin K) instL'' 2
            (Sum.inl (Sum.inl dirEdge : L'.Relations 2))
            ![⟨min m (B + 1), by omega⟩, ⟨min (m + 1) (B + 1), by omega⟩] := by
          change (min m (B + 1)) + 1 = min (m + 1) (B + 1)
          simp only [min_eq_left (by omega : m ≤ B + 1),
            min_eq_left (by omega : m + 1 ≤ B + 1)]
        convert hGoal using 2
        rename_i i; fin_cases i <;> exact hTerm _
    exact ⟨@Theory.ModelType.of L'' (Δ : L''.Theory) (Fin K) instL'' hMod _⟩
  obtain ⟨Mmod⟩ := Theory.isSatisfiable_iff_isFinitelySatisfiable.mpr hFinSat
  let M : Type := Mmod
  have hModT : M ⊨ T := Theory.ModelType.is_model Mmod
  let instL' : L'.Structure M := incl.reduct M
  let instDig : digraphLang.Structure M :=
    @LHom.reduct _ _ (addRelsInl digraphLang Ψ.arity) M instL'
  let R : RelInterp Ψ.arity M := fun i =>
    {xs | @Structure.RelMap L' M instL' _ (.inr ⟨⟨i, rfl⟩⟩) xs}
  have hModNeg : M ⊨ negΨ := hModT.realize_of_mem negΨ (Set.mem_insert _ _)
  have hNegMat : ¬ @Formula.Realize L' M instL' (Fin 0) Ψ.matrix Fin.elim0 := by
    change @Sentence.Realize L'' M Mmod.struc negΨ at hModNeg
    rw [@LHom.realize_onSentence L' L'' M instL' Mmod.struc incl (by infer_instance)
      (Formula.relabel Fin.elim0 (∼ Ψ.matrix))] at hModNeg
    rw [Sentence.Realize, Formula.realize_relabel] at hModNeg
    simp only [Formula.Realize, BoundedFormula.Realize] at hModNeg
    intro h
    exact hModNeg ((congrArg (fun f => @Formula.Realize L' M instL' (Fin 0) Ψ.matrix f)
      (funext fun i => i.elim0)).mpr h)
  have hStructEq : @addRelsStruct digraphLang _ Ψ.arity M instDig R = instL' := by
    refine Structure.ext ?_ ?_
    · funext _ _ _; rfl
    · funext _ r xs
      cases r with
      | inl r₀ => rfl
      | inr u =>
        obtain ⟨⟨i, hi⟩⟩ := u
        subst hi
        rfl
  have hNotPsi : ¬ @Pi11Formula.Realize digraphLang 0 M instDig Ψ Fin.elim0 := by
    intro hAll
    apply hNegMat
    rw [← hStructEq]
    exact hAll R
  let f : ℕ → M := fun n => @Structure.funMap L'' M Mmod.struc 0 (Sum.inr n) Fin.elim0
  have hf : ∀ n : ℕ, @Structure.RelMap digraphLang M instDig 2 dirEdge ![f n, f (n + 1)] := by
    intro n
    have hEdge : M ⊨ edgeSent n :=
      hModT.realize_of_mem (edgeSent n) (Set.mem_insert_of_mem _ ⟨n, rfl⟩)
    rw [Sentence.Realize] at hEdge
    simp only [edgeSent, Formula.Realize, BoundedFormula.Realize] at hEdge
    have hTerm : ∀ k : ℕ, @Term.realize L'' M Mmod.struc (Empty ⊕ Fin 0)
        (Sum.elim default default) (Constants.term (Sum.inr k)) = f k := fun k => by
      dsimp only [Constants.term, f]
      simp only [Term.realize]
      congr 1; exact funext fun i => i.elim0
    have hFun : (fun i => @Term.realize L'' M Mmod.struc (Empty ⊕ Fin 0)
        (Sum.elim default default)
        ((![Constants.term (Sum.inr n), Constants.term (Sum.inr (n + 1))] :
          Fin 2 → L''.Term _) i)) = ![f n, f (n + 1)] := by
      funext i; fin_cases i <;> exact hTerm _
    rw [hFun] at hEdge
    exact hEdge
  have hPhi : @SOEHORNFormula.Realize digraphLang 0 M instDig Φ Fin.elim0 := by
    rw [hΦ_eq M]
    exact @not_realize_dagFormula_of_chain M instDig f hf
  have hEqM := (@hEquiv M instDig inferInstance).1 hPhi
  exact hNotPsi hEqM

end Papers.arxiv_2209_04837
