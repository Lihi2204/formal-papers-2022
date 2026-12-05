module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tapani Hyttinen, Jouko Väänänen, "On highly
   equivalent non-isomorphic countable models of arithmetic and set theory", arXiv:2208.13052,
   https://arxiv.org/abs/2208.13052. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_13052.Defs
public import Papers.arxiv_2208_13052.KarpBackAndForth
public import Papers.arxiv_2208_13052.ShelahEndExtension

import PaperLib.ModelTheory.LinearOrder.OrdinalEquivalence
import TauCeti.ModelTheory.Infinitary.Theory
import TauCeti.ModelTheory.ModelExistence.CountableModel
import Mathlib.Data.Finset.Sort
import Mathlib.ModelTheory.Encoding
import Mathlib.ModelTheory.Satisfiability
import Mathlib.SetTheory.Cardinal.Ordinal

/-!
# Main Theorem: Highly Equivalent Non-Isomorphic Countable Models of Shelah Theories and PA

Formalization of Theorem `\ref{main}` (Claims A–C, non-isomorphism) and Corollary 4 (`PA` Scott
heights unbounded in `ω₁`) from Hyttinen–Väänänen, *"On highly equivalent non-isomorphic countable
models of arithmetic and set theory"* (`arXiv:2208.13052`), strictly under standard Lean axioms.

## Main declarations

- `IsShelahTheory.exists_countable_model`, `skolemHull_isFormulaEndExtension`
- `ShelahTower`, `exists_shelahTower`, `towerSub`, `towerSub_countable`, `towerSub_mono`,
  `towerSub_le`, `base_mem_towerSub`, `gen_mem_towerSub`, `c_gt_towerSub`, `towerSub_limit`,
  `towerSub_succ`, `towerSub_inclusion`, `towerSub_isEndExtension`, `towerSub_almost_minimal`
- `claimB_realize_iff`, `hullOfTuple`, `base_mem_hullOfTuple`, `gen_mem_hullOfTuple`,
  `claimA_hullEquiv`, `claimA_hullEquiv_base`, `claimA_hullEquiv_gen`,
  `claimA_hullEquiv_unique`, `claimA_hullEquiv_le`
- `shelah_main_theorem`, `shelah_main_theorem_strict`, `pa_scottHeight_unbounded`

## Source correspondence & formalization notes

`main.tex` (`arXiv:2208.13052`), lines 138–213. No discrepancy in
this module (`qrank < α` vs `qrank ≤ α` is recorded under `## Formalization Notes` in
`Papers/arxiv-2208.13052/README.md`).
-/

public section

namespace Papers.arxiv_2208_13052

open FirstOrder FirstOrder.Language
open scoped Ordinal

section CountableModelAndEndExtension

universe u v w w'

private def rebind {L : Language.{u, v}} {m n : ℕ} (φ : L.BoundedFormula Empty m)
    (f : Fin m → Fin n) : L.BoundedFormula Empty n := φ.substBound fun i ↦ &(f i)
private lemma realize_rebind {L : Language.{u, v}} {M : Type w} [L.Structure M] {m n : ℕ}
    (φ : L.BoundedFormula Empty m) (f : Fin m → Fin n) (v : Empty → M) (xs : Fin n → M) :
    (rebind φ f).Realize v xs ↔ φ.Realize v (xs ∘ f) := by
  rw [rebind, BoundedFormula.realize_substBound]; rfl
private lemma realize_rebind_eq {L : Language.{u, v}} {M : Type w} [L.Structure M] {m n : ℕ}
    (φ : L.BoundedFormula Empty m) (f : Fin m → Fin n) (v : Empty → M) {xs : Fin n → M}
    {ys : Fin m → M} (h : ∀ i : Fin m, xs (f i) = ys i) :
    (rebind φ f).Realize v xs ↔ φ.Realize v ys :=
  (realize_rebind φ f v xs).trans (iff_of_eq (congrArg (φ.Realize v) (funext h)))
private lemma empty_elim_eq {α : Type*} (v : Empty → α) : v = Empty.elim := Subsingleton.elim _ _
private lemma snoc2_eq {α : Type*} (a b : α) : Fin.snoc (α := fun _ ↦ α) ![a] b = ![a, b] := by
  ext i; fin_cases i <;> rfl
private lemma comp_singleton {α β : Type*} (g : α → β) (x : α) : g ∘ ![x] = ![g x] :=
  funext fun i ↦ by rw [Fin.eq_zero i]; rfl
private lemma comp_pair {α β : Type*} (g : α → β) (x y : α) : g ∘ ![x, y] = ![g x, g y] :=
  funext fun i ↦ by fin_cases i <;> rfl

/-- Every Shelah theory `T` in a countable language admits a countable nonempty model in
`Type`. -/
theorem IsShelahTheory.exists_countable_model {L : Language.{u, v}} [Countable L.Symbols]
    {T : L.Theory} {ltF : L.BoundedFormula Empty 2} (hT : IsShelahTheory T ltF) :
    ∃ (M₀ : Type) (_ : L.Structure M₀), Countable M₀ ∧ Nonempty M₀ ∧ M₀ ⊨ T := by
  obtain ⟨Mbig⟩ := hT.isSatisfiable
  have hmod : Theoryω.Model (BoundedFormula.toOmega '' T) Mbig :=
    (Theoryω.model_image_toOmega_iff (T := T) (M := Mbig)).mpr inferInstance
  obtain ⟨M₀, instM₀, hcM₀, hneM₀, hmodM₀⟩ :=
    Theoryω.Model.exists_countable_model.{u, v, max u v, 0} ((Set.to_countable T).image _) hmod
  exact ⟨M₀, instM₀, hcM₀, hneM₀, (Theoryω.model_image_toOmega_iff (T := T) (M := M₀)).mp hmodM₀⟩

/-- An elementary embedding `f : M ↪ₑ[L] C` preserves and reflects membership in definable Skolem
hulls. -/
theorem mem_skolemHull_map_elementary {L : Language.{u, v}} (ltF : L.BoundedFormula Empty 2)
    {M : Type w} {C : Type w'} [L.Structure M] [L.Structure C] [Nonempty M] [Nonempty C]
    (hordM : M ⊨ strictLinearOrderSent ltF)
    (ha1M : ∀ {k : ℕ} (ψ : L.BoundedFormula Empty (k + 1)), M ⊨ a1LeastSent ltF ψ)
    (hordC : C ⊨ strictLinearOrderSent ltF)
    (ha1C : ∀ {k : ℕ} (ψ : L.BoundedFormula Empty (k + 1)), C ⊨ a1LeastSent ltF ψ)
    (f : M ↪ₑ[L] C) (B : Set M) (y : M) :
    y ∈ skolemHull ltF M hordM ha1M B ↔ f y ∈ skolemHull ltF C hordC ha1C (f '' B) := by
  classical
  constructor
  · intro hy
    obtain ⟨m, t, v, hv, htv⟩ := (mem_skolemHull_iff_exists_term ltF hordM ha1M B y).mp hy
    have hgrC := (f.map_boundedFormula (skolemTermGraphFormula ltF t) Empty.elim
      (Fin.snoc v y)).mpr ((realize_skolemTermGraphFormula ltF hordM ha1M t v y).mpr htv)
    rw [empty_elim_eq (f ∘ Empty.elim), Fin.comp_snoc] at hgrC
    exact (mem_skolemHull_iff_exists_term ltF hordC ha1C (f '' B) (f y)).mpr
      ⟨m, t, f ∘ v, fun i ↦ ⟨v i, hv i, rfl⟩,
        (realize_skolemTermGraphFormula ltF hordC ha1C t (f ∘ v) (f y)).mp hgrC⟩
  · intro hfy; obtain ⟨m, t, v, hv, htv⟩ :=
      (mem_skolemHull_iff_exists_term ltF hordC ha1C (f '' B) (f y)).mp hfy
    choose w hwB hwf using fun i : Fin m ↦ (Set.mem_image f B (v i)).mp (hv i)
    have hv_eq : f ∘ w = v := funext hwf
    have hgrC := (realize_skolemTermGraphFormula ltF hordC ha1C t v (f y)).mpr htv
    rw [← hv_eq, ← Fin.comp_snoc, ← empty_elim_eq (f ∘ Empty.elim),
      f.map_boundedFormula (skolemTermGraphFormula ltF t) Empty.elim (Fin.snoc w y)] at hgrC
    exact (mem_skolemHull_iff_exists_term ltF hordM ha1M B y).mpr
      ⟨m, t, w, hwB, (realize_skolemTermGraphFormula ltF hordM ha1M t w y).mp hgrC⟩

private def tgSwapF {L : Language.{u, v}} (ltF : L.BoundedFormula Empty 2) {m : ℕ}
    (t : (skolemLanguage L).Term (Fin m)) (mask : Fin m → Bool) :
    L.BoundedFormula Empty ((m + 1) + 1) :=
  rebind (skolemTermGraphFormula ltF t) (Fin.snoc (fun i : Fin m ↦
    if mask i then i.castSucc.castSucc else Fin.last (m + 1)) (Fin.castSucc (Fin.last m)))
private lemma realize_tgSwapF {L : Language.{u, v}} (ltF : L.BoundedFormula Empty 2)
    {K : Type*} [L.Structure K] {m : ℕ} (t : (skolemLanguage L).Term (Fin m))
    (mask : Fin m → Bool) (u : Fin m → K) (z x : K) :
    (tgSwapF ltF t mask).Realize Empty.elim (Fin.snoc (Fin.snoc u z) x) ↔
      (skolemTermGraphFormula ltF t).Realize Empty.elim
        (Fin.snoc (fun i ↦ if mask i then u i else x) z) :=
  realize_rebind_eq (skolemTermGraphFormula ltF t) _ Empty.elim (Fin.lastCases
    (by simp only [Fin.snoc_last, Fin.snoc_castSucc]) fun i ↦ by by_cases h : mask i <;>
      simp only [h, ↓reduceIte, Fin.snoc_last, Fin.snoc_castSucc, Bool.false_eq_true])
private noncomputable def evNotF {L : Language.{u, v}} [Countable L.Symbols]
    (ltF : L.BoundedFormula Empty 2) {m : ℕ} (φ₀ : L.BoundedFormula Empty ((m + 1) + 1)) :
    L.BoundedFormula Empty (m + 2) :=
  ∀' (ltApply ltF &(Fin.castSucc (Fin.last (m + 1))) &(Fin.last (m + 2)) ⟹
    (rebind (shelahFiniteConj ltF φ₀) ![Fin.last (m + 2)] ⟹
      ∼(rebind φ₀ (Fin.snoc (Fin.snoc (Fin.castSucc ∘ Fin.castSucc ∘ Fin.castSucc)
        (Fin.last m).castSucc.castSucc) (Fin.last (m + 2))))))
private lemma realize_evNotF {L : Language.{u, v}} [Countable L.Symbols]
    (ltF : L.BoundedFormula Empty 2) {K : Type*} [L.Structure K] {m : ℕ}
    (φ₀ : L.BoundedFormula Empty ((m + 1) + 1)) (u : Fin m → K) (z b : K) :
    (evNotF ltF φ₀).Realize Empty.elim (Fin.snoc (Fin.snoc u z) b) ↔
      ∀ x : K, ltOfFormula ltF K b x → (shelahFiniteConj ltF φ₀).Realize Empty.elim ![x] →
        ¬ φ₀.Realize Empty.elim (Fin.snoc (Fin.snoc u z) x) := by
  simp only [evNotF, BoundedFormula.realize_all, BoundedFormula.realize_imp,
    BoundedFormula.realize_not, realize_ltApply, Function.comp_apply, Term.realize_var,
    Sum.elim_inr, ltOfFormula_iff, Fin.snoc_last, Fin.snoc_castSucc]
  exact forall_congr' fun x ↦ imp_congr Iff.rfl (imp_congr
    (realize_rebind_eq _ _ Empty.elim fun i ↦ by rw [Fin.eq_zero i]; simp)
    (not_congr (realize_rebind_eq φ₀ _ Empty.elim (Fin.lastCases (by simp)
      (Fin.lastCases (by simp) fun i ↦ by simp [Function.comp_apply])))))
private def endExtΨ {L : Language.{u, v}} (ltF : L.BoundedFormula Empty 2) (m : ℕ)
    (E : L.BoundedFormula Empty (m + 2)) : L.BoundedFormula Empty (m + 2) :=
  ∀' (ltApply ltF &(Fin.last (m + 2)) &(Fin.castSucc (Fin.castSucc (Fin.last m))) ⟹
    ∃' (ltApply ltF &(Fin.last (m + 3)) &(Fin.castSucc (Fin.castSucc (Fin.last (m + 1)))) ⊓
      rebind E (Fin.snoc (Fin.snoc (Fin.castSucc ∘ Fin.castSucc ∘ Fin.castSucc ∘ Fin.castSucc)
        (Fin.castSucc (Fin.last (m + 2)))) (Fin.last (m + 3)))))
private lemma realize_endExtΨ {L : Language.{u, v}} (ltF : L.BoundedFormula Empty 2)
    {K : Type*} [L.Structure K] {m : ℕ} (E : L.BoundedFormula Empty (m + 2))
    (u : Fin m → K) (c₀ c₁ : K) :
    (endExtΨ ltF m E).Realize Empty.elim (Fin.snoc (Fin.snoc u c₀) c₁) ↔
      ∀ z : K, ltOfFormula ltF K z c₀ → ∃ b : K, ltOfFormula ltF K b c₁ ∧
        E.Realize Empty.elim (Fin.snoc (Fin.snoc u z) b) := by
  simp only [endExtΨ, BoundedFormula.realize_all, BoundedFormula.realize_imp,
    BoundedFormula.realize_ex, BoundedFormula.realize_inf, realize_ltApply, Function.comp_apply,
    Term.realize_var, Sum.elim_inr, ltOfFormula_iff, Fin.snoc_last, Fin.snoc_castSucc]
  exact forall_congr' fun z ↦ imp_congr Iff.rfl (exists_congr fun b ↦ and_congr Iff.rfl
    (realize_rebind_eq E _ Empty.elim (Fin.lastCases (by simp)
      (Fin.lastCases (by simp) fun i ↦ by simp [Function.comp_apply]))))
private noncomputable def unbChi {L : Language.{u, v}} [Countable L.Symbols]
    (ltF : L.BoundedFormula Empty 2) {m : ℕ} (φ₀ : L.BoundedFormula Empty ((m + 1) + 1)) :
    L.BoundedFormula Empty 1 :=
  ∃' (ltApply ltF &0 &1 ⊓ rebind (shelahFiniteConj ltF φ₀) ![Fin.last 1])
private lemma realize_unbChi {L : Language.{u, v}} [Countable L.Symbols]
    (ltF : L.BoundedFormula Empty 2) {K : Type*} [L.Structure K] {m : ℕ}
    (φ₀ : L.BoundedFormula Empty ((m + 1) + 1)) (z : K) :
    (unbChi ltF φ₀).Realize Empty.elim ![z] ↔
      ∃ x : K, ltOfFormula ltF K z x ∧ (shelahFiniteConj ltF φ₀).Realize Empty.elim ![x] := by
  simp only [unbChi, BoundedFormula.realize_ex, BoundedFormula.realize_inf, realize_ltApply,
    Function.comp_apply, Term.realize_var, Sum.elim_inr, snoc2_eq, Matrix.cons_val_zero,
    Matrix.cons_val_one, ltOfFormula_iff]
  exact exists_congr fun _ ↦ and_congr Iff.rfl
    (realize_rebind_eq _ _ Empty.elim fun i ↦ by rw [Fin.eq_zero i]; rfl)

/-- If `f : M ↪ₑ[L] N` (`M, N ⊨ T`), `a : N` realizes `shelahType ltF` strictly above
`Set.range f`, and `N` equals `skolemHull ltF N _ _ (Set.range f ∪ {a})`, then `f` is a
formula end-extension relative to `ltF`. -/
theorem skolemHull_isFormulaEndExtension {L : Language.{u, v}} [Countable L.Symbols]
    {T : L.Theory} {ltF : L.BoundedFormula Empty 2} (hT : IsShelahTheory T ltF)
    {M : Type w} {N : Type w'} [L.Structure M] [L.Structure N] [Nonempty M] [Nonempty N]
    [M ⊨ T] [N ⊨ T] (f : M ↪ₑ[L] N) {a : N}
    (ha : ∀ θ ∈ shelahType ltF, θ.Realize Empty.elim ![a])
    (hgt : ∀ m : M, ltOfFormula ltF N (f m) a)
    (hN_hull : let h := hT.realize_axioms N;
      (skolemHull ltF N h.1 h.2.1 (Set.range f ∪ {a}) : Set N) = Set.univ) :
    IsFormulaEndExtension ltF f := by
  classical
  rw [isFormulaEndExtension_iff]; intro m₀ y hym₀
  obtain ⟨hordM, ha1M, ha2M, ha3M⟩ := hT.realize_axioms M
  obtain ⟨hordN, ha1N, _, _⟩ := hT.realize_axioms N
  obtain ⟨m, t, v, hv, htv⟩ := (mem_skolemHull_iff_exists_term ltF hordN ha1N _ y).mp
    (SetLike.mem_coe.mp (hN_hull.symm ▸ Set.mem_univ y))
  let mask : Fin m → Bool := fun i ↦ decide (v i ∈ Set.range f)
  let w : Fin m → M := fun i ↦ if h : v i ∈ Set.range f then h.choose else Classical.arbitrary M
  have hv_eq : (fun i ↦ if mask i then f (w i) else a) = v := funext fun i ↦ by
    dsimp only [mask, w]; by_cases h : v i ∈ Set.range f
    · simp only [h, decide_true, ↓reduceIte]; exact h.choose_spec
    · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte]
      exact ((hv i).resolve_left h).symm
  let φ₀ := tgSwapF ltF t mask
  have hφ₀_N : φ₀.Realize Empty.elim (Fin.snoc (Fin.snoc (f ∘ w) y) a) := by
    rw [realize_tgSwapF, show (fun i ↦ if mask i then (f ∘ w) i else a) = v from hv_eq]
    exact (realize_skolemTermGraphFormula ltF hordN ha1N t v y).mpr htv
  by_cases hex : ∃ z₀ : M, (psiSchema ltF φ₀).Realize Empty.elim (Fin.snoc w z₀)
  · obtain ⟨z₀, hz₀⟩ := hex
    have hC := (unique_realize_shelahType ltF hordM ha1M ha2M ha3M f ha hgt φ₀
      (Fin.snoc w z₀)).mpr hz₀
    rw [Fin.comp_snoc, realize_tgSwapF, show (fun i ↦ if mask i then (f ∘ w) i else a) = v
      from hv_eq, realize_skolemTermGraphFormula ltF hordN ha1N t v (f z₀)] at hC
    exact ⟨z₀, hC.symm.trans htv⟩
  · push Not at hex
    have hunb (x₁ : M) : ∃ x : M, ltOfFormula ltF M x₁ x ∧
        (shelahFiniteConj ltF φ₀).Realize Empty.elim ![x] := by
      refine (realize_unbChi ltF φ₀ x₁).mp ((f.map_boundedFormula _ Empty.elim ![x₁]).mp ?_)
      simpa only [empty_elim_eq (f ∘ Empty.elim), comp_singleton] using (realize_unbChi
        ltF φ₀ (f x₁)).mpr ⟨a, hgt x₁, ha _ (shelahFiniteConj_mem_shelahType ltF φ₀)⟩
    have htot : ∀ z : M, ltOfFormula ltF M z m₀ →
        ∃ b : M, (evNotF ltF φ₀).Realize Empty.elim (Fin.snoc (Fin.snoc w z) b) := by
      intro z _; obtain ⟨b, hb⟩ :=
        shelahFiniteConj_eventually_const ltF hordM ha1M ha2M ha3M φ₀ (Fin.snoc w z)
      refine ⟨b, (realize_evNotF ltF φ₀ w z b).mpr fun x hbx hpx hφx ↦ hex z ?_⟩
      rw [realize_psiSchema]; intro x₁
      have hsto := (realize_strictLinearOrderSent ltF).mp hordM
      have hno := (realize_a3NoMaxSent ltF).mp ha3M
      obtain ⟨w₁, hw₁⟩ := hno x₁; obtain ⟨w₂, hw₂⟩ := hno b
      have ⟨w₀, hxw, hbw⟩ : ∃ w₀, ltOfFormula ltF M x₁ w₀ ∧ ltOfFormula ltF M b w₀ :=
        if h : ltOfFormula ltF M x₁ b then ⟨w₂, hsto.trans _ _ _ h hw₂, hw₂⟩
        else if h' : ltOfFormula ltF M b x₁ then ⟨w₁, hw₁, hsto.trans _ _ _ h' hw₁⟩
        else ⟨w₁, hw₁, hsto.trichotomous x₁ b h h' ▸ hw₁⟩
      obtain ⟨x', h0x', hpx'⟩ := hunb w₀
      exact ⟨x', hsto.trans _ _ _ hxw h0x', hpx',
        (hb x' x (hsto.trans _ _ _ hbw h0x') hbx hpx' hpx).mpr hφx⟩
    obtain ⟨B, hB⟩ :=
      shelah_bounded_collection ltF hordM ha1M ha2M ha3M (evNotF ltF φ₀) w m₀ htot
    have hΨ_N := (f.map_boundedFormula (endExtΨ ltF m (evNotF ltF φ₀)) Empty.elim
      (Fin.snoc (Fin.snoc w m₀) B)).mpr ((realize_endExtΨ ltF _ w m₀ B).mpr hB)
    rw [empty_elim_eq (f ∘ Empty.elim), Fin.comp_snoc, Fin.comp_snoc, realize_endExtΨ] at hΨ_N
    obtain ⟨b, hbB, hbE⟩ := hΨ_N y hym₀
    have hba := ((realize_strictLinearOrderSent ltF).mp hordN).trans b (f B) a hbB (hgt B)
    exact False.elim (((realize_evNotF ltF φ₀ (f ∘ w) y b).mp hbE a hba
      (ha _ (shelahFiniteConj_mem_shelahType ltF φ₀))) hφ₀_N)

end CountableModelAndEndExtension

section CompactnessTower

universe u v w w'

/-- A countable elementary tower of models over `M₀` of ordinal length `θ < ω₁` inside an
ambient model `C ⊨ T`, with realization witnesses `gen ξ` for `shelahType ltF` strictly above
earlier Skolem hulls. -/
structure ShelahTower {L : Language.{u, v}} [Countable L.Symbols] (T : L.Theory)
    (ltF : L.BoundedFormula Empty 2) (M₀ : Type w) [L.Structure M₀]
    (θ : Ordinal.{0}) (C : Type w') [L.Structure C] where
  /-- `C` satisfies the theory `T`. -/
  models : C ⊨ T
  /-- `C` is nonempty. -/
  nonempty : Nonempty C
  /-- Elementary embedding of the base model `M₀` into `C`. -/
  baseEmb : M₀ ↪ₑ[L] C
  /-- Sequence of generators indexed by `ξ < θ`. -/
  gen : {ξ : Ordinal.{0} // ξ < θ} → C
  /-- Each generator `gen ξ` realizes `shelahType ltF` in `C`. -/
  gen_realize_type :
    ∀ (ξ : {ξ : Ordinal.{0} // ξ < θ}) (φ : L.BoundedFormula Empty 1),
      φ ∈ shelahType ltF → φ.Realize Empty.elim ![gen ξ]
  /-- Each generator `gen ξ` lies strictly above the definable Skolem hull of
  `Set.range baseEmb ∪ (gen '' {ζ | ζ.1 < ξ.1})` in `C`. -/
  gen_gt_skolemHull :
    ∀ (hord : C ⊨ strictLinearOrderSent ltF)
      (ha1 : ∀ {k : ℕ} (ψ : L.BoundedFormula Empty (k + 1)), C ⊨ a1LeastSent ltF ψ)
      (ξ : {ξ : Ordinal.{0} // ξ < θ}) (y : C),
      y ∈ skolemHull ltF C hord ha1
        (Set.range baseEmb ∪ (gen '' {ζ : {ζ : Ordinal.{0} // ζ < θ} | ζ.1 < ξ.1})) →
      ltOfFormula ltF C y (gen ξ)

private noncomputable def constInstSent {L : Language.{u, v}} (α : Type*) {k : ℕ}
    (φ : L.BoundedFormula Empty k) (c : Fin k → α) : L[[α]].Sentence :=
  ((L.lhomWithConstants α).onBoundedFormula φ).substBound fun i ↦ Constants.term (L.con (c i))
private lemma realize_constInstSent {L : Language.{u, v}} {α N : Type*} [L.Structure N]
    [(L.withConstants α).Structure N] [(L.lhomWithConstants α).IsExpansionOn N] {k : ℕ}
    (φ : L.BoundedFormula Empty k) (c : Fin k → α) :
    N ⊨ constInstSent α φ c ↔ φ.Realize Empty.elim fun i ↦ (L.con (c i) : N) := by
  rw [constInstSent, Sentence.Realize, Formula.Realize, BoundedFormula.realize_substBound,
    LHom.realize_onBoundedFormula, empty_elim_eq (default : Empty → N)]
  exact iff_of_eq (congrArg (φ.Realize Empty.elim) (funext fun _ ↦ Term.realize_constants))
private noncomputable def termLtSent {L : Language.{u, v}} (ltF : L.BoundedFormula Empty 2)
    {M₀ : Type w} {θ : Ordinal.{0}} (η : {ξ : Ordinal.{0} // ξ < θ}) {m : ℕ}
    (t : (skolemLanguage L).Term (Fin m))
    (v : Fin m → M₀ ⊕ {ξ : {x : Ordinal.{0} // x < θ} // ξ.1 < η.1}) :
    L[[M₀ ⊕ {ξ : Ordinal.{0} // ξ < θ}]].Sentence :=
  let α := M₀ ⊕ {ξ : Ordinal.{0} // ξ < θ}
  let v' : Fin m → α := fun i ↦ Sum.elim Sum.inl (fun ξ ↦ Sum.inr ξ.1) (v i)
  let gr := ((L.lhomWithConstants α).onBoundedFormula
    (skolemTermGraphFormula ltF t)).substBound (Fin.snoc (α := fun _ ↦
      L[[α]].Term (Empty ⊕ Fin 1)) (fun i : Fin m ↦ Constants.term (L.con (v' i))) (&0))
  let ltC := ((L.lhomWithConstants α).onBoundedFormula ltF).substBound
    ![&0, Constants.term (L.con (Sum.inr η))]
  (gr ⊓ ltC).ex
private lemma realize_termLtSent {L : Language.{u, v}} (ltF : L.BoundedFormula Empty 2)
    {M₀ : Type w} {θ : Ordinal.{0}} (η : {ξ : Ordinal.{0} // ξ < θ}) {m : ℕ}
    (t : (skolemLanguage L).Term (Fin m))
    (v : Fin m → M₀ ⊕ {ξ : {x : Ordinal.{0} // x < θ} // ξ.1 < η.1})
    {N : Type*} [L.Structure N] [Nonempty N]
    [L[[M₀ ⊕ {ξ : Ordinal.{0} // ξ < θ}]].Structure N]
    [(L.lhomWithConstants (M₀ ⊕ {ξ : Ordinal.{0} // ξ < θ})).IsExpansionOn N]
    (hordN : N ⊨ strictLinearOrderSent ltF)
    (ha1N : ∀ {k : ℕ} (ψ : L.BoundedFormula Empty (k + 1)), N ⊨ a1LeastSent ltF ψ) :
    N ⊨ termLtSent ltF η t v ↔
      ltOfFormula ltF N
        (@Term.realize (skolemLanguage L) N (definableSkolemStructure ltF N hordN ha1N)
          (Fin m) (fun i ↦ (L.con (Sum.elim Sum.inl (fun ξ ↦ Sum.inr ξ.1) (v i) :
            M₀ ⊕ {ξ : Ordinal.{0} // ξ < θ}) : N)) t)
        (L.con (Sum.inr η : M₀ ⊕ {ξ : Ordinal.{0} // ξ < θ}) : N) := by
  let α := M₀ ⊕ {ξ : Ordinal.{0} // ξ < θ}
  let v' : Fin m → α := fun i ↦ Sum.elim Sum.inl (fun ξ ↦ Sum.inr ξ.1) (v i)
  rw [termLtSent, Sentence.Realize, Formula.Realize, BoundedFormula.realize_ex]
  simp only [BoundedFormula.realize_inf, BoundedFormula.realize_substBound,
    LHom.realize_onBoundedFormula, empty_elim_eq (default : Empty → N)]
  have h0 (y : N) : Fin.snoc (α := fun _ ↦ N) (default : Fin 0 → N) y 0 = y := by
    rw [← Fin.last_zero, Fin.snoc_last]
  have harg (y : N) :
      (fun i : Fin (m + 1) ↦ Term.realize
        (Sum.elim Empty.elim (Fin.snoc (default : Fin 0 → N) y))
        (Fin.snoc (α := fun _ ↦ L[[α]].Term (Empty ⊕ Fin 1))
          (fun j : Fin m ↦ Constants.term (L.con (v' j))) &0 i)) =
        Fin.snoc (fun j ↦ (L.con (v' j) : N)) y := by
    ext i; induction i using Fin.lastCases <;>
      simp [Function.comp_apply, Term.realize_var, Term.realize_constants, h0]
  have hltarg (y : N) :
      (fun i : Fin 2 ↦ Term.realize (Sum.elim Empty.elim (Fin.snoc (default : Fin 0 → N) y))
        (![(&0 : L[[α]].Term (Empty ⊕ Fin 1)), Constants.term (L.con (Sum.inr η : α))] i)) =
        ![y, (L.con (Sum.inr η : α) : N)] := by
    ext i; fin_cases i <;>
      simp [Function.comp_apply, Term.realize_var, Term.realize_constants, h0]
  constructor
  · rintro ⟨y, hgr, hlt⟩; rw [harg] at hgr; rw [hltarg] at hlt
    rwa [(realize_skolemTermGraphFormula ltF hordN ha1N t _ y).mp hgr]
  · exact fun hlt ↦ ⟨_, by rw [harg]; exact (realize_skolemTermGraphFormula
        ltF hordN ha1N t _ _).mpr rfl, by rw [hltarg]; exact hlt⟩
private noncomputable def towerTheory {L : Language.{u, v}} [Countable L.Symbols]
    (ltF : L.BoundedFormula Empty 2) (M₀ : Type w) [L.Structure M₀] (θ : Ordinal.{0}) :
    L[[M₀ ⊕ {ξ : Ordinal.{0} // ξ < θ}]].Theory :=
  (L.lhomWithConstantsMap (Sum.inl : M₀ → M₀ ⊕ {ξ : Ordinal.{0} // ξ < θ})).onTheory
      (L.elementaryDiagram M₀) ∪
    {s | ∃ (η : {ξ : Ordinal.{0} // ξ < θ}) (φ : L.BoundedFormula Empty 1),
      φ ∈ shelahType ltF ∧ s = constInstSent _ φ ![Sum.inr η]} ∪
    {s | ∃ (η : {ξ : Ordinal.{0} // ξ < θ}) (m : ℕ) (t : (skolemLanguage L).Term (Fin m))
      (v : Fin m → M₀ ⊕ {ξ : {x : Ordinal.{0} // x < θ} // ξ.1 < η.1}),
      s = termLtSent ltF η t v}
private lemma exists_finset_of_mem_towerTheory {L : Language.{u, v}} [Countable L.Symbols]
    (ltF : L.BoundedFormula Empty 2) (M₀ : Type w) [L.Structure M₀] (θ : Ordinal.{0})
    {σ : L[[M₀ ⊕ {ξ : Ordinal.{0} // ξ < θ}]].Sentence}
    (hσ : σ ∈ towerTheory ltF M₀ θ) :
    ∃ J : Finset {ξ : Ordinal.{0} // ξ < θ},
      (σ ∈ (L.lhomWithConstantsMap Sum.inl).onTheory (L.elementaryDiagram M₀)) ∨
      (∃ (η : {ξ : Ordinal.{0} // ξ < θ}) (φ : L.BoundedFormula Empty 1),
        η ∈ J ∧ φ ∈ shelahType ltF ∧ σ = constInstSent _ φ ![Sum.inr η]) ∨
      (∃ (η : {ξ : Ordinal.{0} // ξ < θ}) (m : ℕ) (t : (skolemLanguage L).Term (Fin m))
        (v : Fin m → M₀ ⊕ {ξ : {x : Ordinal.{0} // x < θ} // ξ.1 < η.1}),
        η ∈ J ∧ (∀ i ξ, v i = Sum.inr ξ → ξ.1 ∈ J) ∧ σ = termLtSent ltF η t v) := by
  classical
  rcases hσ with (h1 | ⟨η, φ, hφ, rfl⟩) | ⟨η, m, t, v, rfl⟩
  · exact ⟨∅, Or.inl h1⟩
  · exact ⟨{η}, Or.inr (Or.inl ⟨η, φ, Finset.mem_singleton_self η, hφ, rfl⟩)⟩
  · refine ⟨insert η (Finset.univ.image fun i : Fin m ↦
        match v i with | .inl _ => η | .inr ξ => ξ.1), Or.inr (Or.inr ⟨η, m, t, v,
      Finset.mem_insert_self η _, fun i ξ hvi ↦ Finset.mem_insert_of_mem
        (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, by simp [hvi]⟩), rfl⟩)⟩
private lemma exists_elem_of_skolem_image {L : Language.{u, v}}
    {ltF : L.BoundedFormula Empty 2} {K₀ : Type w} {K : Type w'} [L.Structure K₀] [L.Structure K]
    [Nonempty K₀] [Nonempty K] (hordK₀ : K₀ ⊨ strictLinearOrderSent ltF)
    (ha1K₀ : ∀ {k : ℕ} (ψ : L.BoundedFormula Empty (k + 1)), K₀ ⊨ a1LeastSent ltF ψ)
    (hordK : K ⊨ strictLinearOrderSent ltF)
    (ha1K : ∀ {k : ℕ} (ψ : L.BoundedFormula Empty (k + 1)), K ⊨ a1LeastSent ltF ψ)
    (f : K₀ ↪ₑ[L] K) (B : Set K₀) {y : K}
    (hy : y ∈ skolemHull ltF K hordK ha1K (f '' B)) :
    ∃ y₀ ∈ skolemHull ltF K₀ hordK₀ ha1K₀ B, f y₀ = y := by
  obtain ⟨m, t, v, hv, htv⟩ := (mem_skolemHull_iff_exists_term ltF hordK ha1K _ y).mp hy
  choose w hwB hw using fun k : Fin m ↦ (Set.mem_image _ _ _).mp (hv k)
  have hfw : f ∘ w = v := funext hw
  have hexK : (skolemTermGraphFormula ltF t).ex.Realize Empty.elim (f ∘ w) :=
    BoundedFormula.realize_ex.mpr
      ⟨y, hfw ▸ (realize_skolemTermGraphFormula ltF hordK ha1K t v y).mpr htv⟩
  obtain ⟨y₀, hy₀⟩ := BoundedFormula.realize_ex.mp ((f.map_boundedFormula
    (skolemTermGraphFormula ltF t).ex Empty.elim w).mp
    (by simpa only [empty_elim_eq (f ∘ Empty.elim)] using hexK))
  have hy₀K := (f.map_boundedFormula (skolemTermGraphFormula ltF t) Empty.elim
    (Fin.snoc w y₀)).mpr hy₀
  rw [empty_elim_eq (f ∘ Empty.elim), Fin.comp_snoc, hfw] at hy₀K
  exact ⟨y₀, (mem_skolemHull_iff_exists_term ltF hordK₀ ha1K₀ _ y₀).mpr ⟨m, t, w, hwB,
    (realize_skolemTermGraphFormula ltF hordK₀ ha1K₀ t w y₀).mp hy₀⟩,
    ((realize_skolemTermGraphFormula ltF hordK ha1K t v (f y₀)).mp hy₀K).symm.trans htv⟩
private lemma exists_chain_of_fin {L : Language.{u, v}} [Countable L.Symbols]
    {T : L.Theory} {ltF : L.BoundedFormula Empty 2} (hT : IsShelahTheory T ltF)
    (M₀ : Type w) [L.Structure M₀] [Nonempty M₀] [M₀ ⊨ T] (r : ℕ) :
    ∃ (K : Type w) (_ : L.Structure K) (_ : Nonempty K) (_ : K ⊨ T)
      (g : M₀ ↪ₑ[L] K) (a : Fin r → K),
      (∀ (i : Fin r) (φ : L.BoundedFormula Empty 1), φ ∈ shelahType ltF →
        φ.Realize Empty.elim ![a i]) ∧
      (∀ (hord : K ⊨ strictLinearOrderSent ltF)
        (ha1 : ∀ {k : ℕ} (ψ : L.BoundedFormula Empty (k + 1)), K ⊨ a1LeastSent ltF ψ)
        (i : Fin r) (y : K),
        y ∈ skolemHull ltF K hord ha1 (Set.range g ∪ (a '' {j : Fin r | j < i})) →
        ltOfFormula ltF K y (a i)) := by
  induction r with
  | zero => exact ⟨M₀, inferInstance, inferInstance, inferInstance,
      ElementaryEmbedding.refl L M₀, Fin.elim0, fun i ↦ Fin.elim0 i, fun _ _ i ↦ Fin.elim0 i⟩
  | succ r ih =>
    obtain ⟨K₀, _, _, _, g₀, a₀, ha₀_type, ha₀_gt⟩ := ih
    obtain ⟨K, _, _, _, f, a_last, ha_last_type, ha_last_gt, _, _⟩ :=
      exists_elementary_end_extension_realizing_shelahType hT K₀
    refine ⟨K, inferInstance, inferInstance, inferInstance, f.comp g₀,
      Fin.snoc (f ∘ a₀) a_last, fun i φ hφ ↦ ?_, fun hordK ha1K i y hy ↦ ?_⟩
    · cases i using Fin.lastCases with
      | cast j => simpa only [Fin.snoc_castSucc, Function.comp_apply,
          empty_elim_eq (f ∘ Empty.elim), comp_singleton] using
          (f.map_boundedFormula φ Empty.elim ![a₀ j]).mpr (ha₀_type j φ hφ)
      | last => simpa only [Fin.snoc_last] using ha_last_type φ hφ
    · have ⟨hordK₀, ha1K₀, _, _⟩ := hT.realize_axioms K₀
      cases i using Fin.lastCases with
      | last =>
        have hsub : Set.range (f.comp g₀) ∪ (Fin.snoc (f ∘ a₀) a_last ''
            {j : Fin (r + 1) | j < Fin.last r}) ⊆ f '' Set.univ := by
          rintro z (⟨m, rfl⟩ | ⟨j, hj, rfl⟩)
          · exact ⟨g₀ m, Set.mem_univ _, rfl⟩
          · obtain ⟨j', rfl⟩ : ∃ j' : Fin r, j'.castSucc = j := ⟨⟨j.val, hj⟩, Fin.ext rfl⟩
            exact ⟨a₀ j', Set.mem_univ _, by simp⟩
        obtain ⟨x, _, rfl⟩ := exists_elem_of_skolem_image hordK₀ ha1K₀ hordK ha1K f Set.univ
          (skolemHull_mono ltF hordK ha1K hsub hy)
        simpa only [Fin.snoc_last] using ha_last_gt x
      | cast j =>
        have hsub : Set.range (f.comp g₀) ∪ (Fin.snoc (f ∘ a₀) a_last ''
            {k : Fin (r + 1) | k < j.castSucc}) ⊆
            f '' (Set.range g₀ ∪ (a₀ '' {k : Fin r | k < j})) := by
          rintro z (⟨m, rfl⟩ | ⟨k, hk, rfl⟩)
          · exact ⟨g₀ m, Or.inl ⟨m, rfl⟩, rfl⟩
          · obtain ⟨k', rfl⟩ : ∃ k' : Fin r, k'.castSucc = k :=
              ⟨⟨k.val, hk.trans j.isLt⟩, Fin.ext rfl⟩
            exact ⟨a₀ k', Or.inr ⟨k', hk, rfl⟩, by simp⟩
        obtain ⟨y₀, hy₀_mem, rfl⟩ := exists_elem_of_skolem_image hordK₀ ha1K₀ hordK ha1K f _
          (skolemHull_mono ltF hordK ha1K hsub hy)
        have hltK := (f.map_boundedFormula ltF Empty.elim ![y₀, a₀ j]).mpr
          (ha₀_gt hordK₀ ha1K₀ j y₀ hy₀_mem)
        rw [empty_elim_eq (f ∘ Empty.elim), comp_pair] at hltK
        rw [ltOfFormula_iff]; simpa only [Fin.snoc_castSucc, Function.comp_apply] using hltK
private lemma towerTheory_isSatisfiable {L : Language.{u, v}} [Countable L.Symbols]
    {T : L.Theory} {ltF : L.BoundedFormula Empty 2} (hT : IsShelahTheory T ltF)
    (M₀ : Type w) [L.Structure M₀] [Nonempty M₀] [M₀ ⊨ T] (θ : Ordinal.{0}) :
    (towerTheory ltF M₀ θ).IsSatisfiable := by
  classical
  rw [Theory.isSatisfiable_iff_isFinitelySatisfiable]; intro s hs
  let I := {ξ : Ordinal.{0} // ξ < θ}
  let J : Finset I := s.attach.biUnion fun ⟨σ, hσ⟩ ↦
    (exists_finset_of_mem_towerTheory ltF M₀ θ (hs hσ)).choose
  let e : Fin J.card ≃o J := J.orderIsoOfFin rfl
  obtain ⟨K, _, _, _, g, a, ha_type, ha_gt⟩ := exists_chain_of_fin hT M₀ J.card
  let c : I → K := fun η ↦ if h : η ∈ J then a (e.symm ⟨η, h⟩) else g (Classical.arbitrary M₀)
  let _ : (constantsOn (M₀ ⊕ I)).Structure K := constantsOn.structure (Sum.elim g c)
  have _ : (L.lhomWithConstants (M₀ ⊕ I)).IsExpansionOn K := L.withConstants_expansion _
  let _ : (constantsOn M₀).Structure K := constantsOn.structure g
  have _ : (L.lhomWithConstants M₀).IsExpansionOn K := L.withConstants_expansion _
  have _ : (LHom.constantsOnMap (Sum.inl : M₀ → M₀ ⊕ I)).IsExpansionOn K :=
    constantsOnMap_isExpansionOn rfl
  have _ : (L.lhomWithConstantsMap (Sum.inl : M₀ → M₀ ⊕ I)).IsExpansionOn K :=
    LHom.sumMap_isExpansionOn _ _ K
  have ⟨hordK, ha1K, _, _⟩ := hT.realize_axioms K
  have _ : K ⊨ (s : L[[M₀ ⊕ I]].Theory) := by
    rw [Theory.model_iff]; intro σ hσ
    have hspec := (exists_finset_of_mem_towerTheory ltF M₀ θ (hs hσ)).choose_spec
    have hJsub : (exists_finset_of_mem_towerTheory ltF M₀ θ (hs hσ)).choose ⊆ J :=
      Finset.subset_biUnion_of_mem (u := fun p : s ↦
        (exists_finset_of_mem_towerTheory ltF M₀ θ (hs p.2)).choose) (Finset.mem_attach s ⟨σ, hσ⟩)
    rcases hspec with ⟨τ, hτ, rfl⟩ | ⟨η, φ, hη, hφ, rfl⟩ | ⟨η, m, t, v, hη, hv, rfl⟩
    · rw [LHom.realize_onSentence (M := K), ← Formula.realize_equivSentence_symm_con,
        show (fun x : M₀ ↦ (L.con x : K)) = g ∘ fun x : M₀ ↦ (L.con x : M₀) from rfl,
        g.map_formula, Formula.realize_equivSentence_symm_con]
      exact mem_completeTheory.mp hτ
    · have hηJ : η ∈ J := hJsub hη
      have hcη : (L.con (Sum.inr η : M₀ ⊕ I) : K) = a (e.symm ⟨η, hηJ⟩) := by
        change Sum.elim g c (Sum.inr η) = _; simp [c, hηJ]
      rw [realize_constInstSent, show (fun i : Fin 1 ↦ (L.con (![Sum.inr η] i : M₀ ⊕ I) : K)) =
          ![a (e.symm ⟨η, hηJ⟩)] from funext fun i ↦ by rw [Fin.eq_zero i]; exact hcη]
      exact ha_type (e.symm ⟨η, hηJ⟩) φ hφ
    · have hηJ : η ∈ J := hJsub hη; let iη : Fin J.card := e.symm ⟨η, hηJ⟩
      have hcη : (L.con (Sum.inr η : M₀ ⊕ I) : K) = a iη := by
        change Sum.elim g c (Sum.inr η) = _; simp [c, hηJ, iη]
      rw [realize_termLtSent ltF η t v hordK ha1K, hcη]
      refine ha_gt hordK ha1K iη _ ((mem_skolemHull_iff_exists_term ltF hordK ha1K _ _).mpr
        ⟨m, t, _, fun i ↦ ?_, rfl⟩)
      cases hvi : v i with
      | inl m₀ => exact Or.inl ⟨m₀, rfl⟩
      | inr ξ => exact Or.inr ⟨e.symm ⟨ξ.1, hJsub (hv i ξ hvi)⟩, e.symm.lt_iff_lt.mpr ξ.2, by
          change a _ = Sum.elim g c (Sum.inr ξ.1); simp [c, hJsub (hv i ξ hvi)]⟩
  exact Theory.Model.isSatisfiable K

/-- Existence of a countable `ShelahTower` of ordinal length `θ < ω₁` over any countable
nonempty model `M₀ ⊨ T`. -/
theorem exists_shelahTower {L : Language.{u, v}} [Countable L.Symbols]
    {T : L.Theory} {ltF : L.BoundedFormula Empty 2} (hT : IsShelahTheory T ltF)
    (M₀ : Type w) [L.Structure M₀] [Nonempty M₀] [Countable M₀] [M₀ ⊨ T]
    (θ : Ordinal.{0}) (hθ : θ < ω₁) :
    ∃ (C : Type w) (_ : L.Structure C),
      Countable C ∧ Nonempty (ShelahTower T ltF M₀ θ C) := by
  let I := {ξ : Ordinal.{0} // ξ < θ}
  have _ : Countable I := (Cardinal.countable_Iio_of_lt_omega_one hθ).to_subtype
  obtain ⟨Cbig⟩ := towerTheory_isSatisfiable hT M₀ θ
  have hmod : Theoryω.Model (BoundedFormula.toOmega '' towerTheory ltF M₀ θ) Cbig :=
    (Theoryω.model_image_toOmega_iff (T := towerTheory ltF M₀ θ) (M := Cbig)).mpr inferInstance
  obtain ⟨C, _, hcC, hneC, hmodC⟩ :=
    Theoryω.Model.exists_countable_model.{max u (max w 1), v, max (max u (max w 1)) v, w}
      ((Set.to_countable (towerTheory ltF M₀ θ)).image _) hmod
  have _ : C ⊨ towerTheory ltF M₀ θ :=
    (Theoryω.model_image_toOmega_iff (T := towerTheory ltF M₀ θ) (M := C)).mp hmodC
  let _ : L.Structure C := (L.lhomWithConstants (M₀ ⊕ I)).reduct C
  have _ : (L.lhomWithConstants (M₀ ⊕ I)).IsExpansionOn C := ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩
  let _ : L[[M₀]].Structure C := (L.lhomWithConstantsMap (Sum.inl : M₀ → M₀ ⊕ I)).reduct C
  have _ : (L.lhomWithConstantsMap (Sum.inl : M₀ → M₀ ⊕ I)).IsExpansionOn C :=
    ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩
  have _ : (L.lhomWithConstants M₀).IsExpansionOn C := ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩
  have hdiag : C ⊨ L.elementaryDiagram M₀ := (LHom.onTheory_model _ _).mp
    ((inferInstance : C ⊨ towerTheory ltF M₀ θ).mono
      (Set.subset_union_left.trans Set.subset_union_left))
  let g : M₀ ↪ₑ[L] C := ElementaryEmbedding.ofModelsElementaryDiagram L M₀ C
  let c : I → C := fun ξ ↦ (L.con (Sum.inr ξ : M₀ ⊕ I) : C)
  refine ⟨C, inferInstance, hcC, ⟨{
    models := (g.theory_model_iff T).mp inferInstance, nonempty := hneC, baseEmb := g, gen := c
    gen_realize_type := fun ξ φ hφ ↦ by
      simpa only [show (fun i : Fin 1 ↦ (L.con (![Sum.inr ξ] i : M₀ ⊕ I) : C)) = ![c ξ] from
        funext fun i ↦ by rw [Fin.eq_zero i]; rfl] using (realize_constInstSent φ _).mp
          (Theory.realize_sentence_of_mem (T := towerTheory ltF M₀ θ) (M := C)
            (Set.subset_union_left (Set.subset_union_right ⟨ξ, φ, hφ, rfl⟩)))
    gen_gt_skolemHull := fun hord ha1 ξ y hy ↦ by
      obtain ⟨m, t, v, hv, rfl⟩ := (mem_skolemHull_iff_exists_term ltF hord ha1 _ y).mp hy
      have hex : ∀ i : Fin m, ∃ q : M₀ ⊕ {ζ : I // ζ.1 < ξ.1},
          (L.con (Sum.elim Sum.inl (fun z ↦ Sum.inr z.1) q : M₀ ⊕ I) : C) = v i := fun i ↦
        (hv i).elim (fun ⟨m₀, hm₀⟩ ↦ ⟨Sum.inl m₀, hm₀⟩)
          fun ⟨ζ, hζ, hζeq⟩ ↦ ⟨Sum.inr ⟨ζ, hζ⟩, hζeq⟩
      choose w hw using hex
      have hlt := (realize_termLtSent ltF ξ t w hord ha1).mp
        (Theory.realize_sentence_of_mem (T := towerTheory ltF M₀ θ) (M := C)
          (Set.subset_union_right ⟨ξ, m, t, w, rfl⟩))
      rwa [show (fun i ↦ (L.con (Sum.elim Sum.inl (fun ζ ↦ Sum.inr ζ.1) (w i) :
        M₀ ⊕ I) : C)) = v from funext hw] at hlt }⟩⟩

section TowerLevels

variable {L : Language.{u, v}} [Countable L.Symbols] {T : L.Theory}
  {ltF : L.BoundedFormula Empty 2} (hT : IsShelahTheory T ltF) {M₀ : Type w} [L.Structure M₀]

/-- The `η`-th level of a `ShelahTower` as an elementary substructure of `C`. -/
noncomputable def towerSub {θ : Ordinal.{0}} {C : Type w'} [L.Structure C]
    (tw : ShelahTower T ltF M₀ θ C) (η : Ordinal.{0}) : L.ElementarySubstructure C :=
  let _ := tw.nonempty; let _ := tw.models; let h := hT.realize_axioms C
  skolemHull ltF C h.1 h.2.1
    (Set.range tw.baseEmb ∪ (tw.gen '' {ξ : {ξ : Ordinal.{0} // ξ < θ} | ξ.1 < η}))

/-- Each level `towerSub hT tw η` is countable when `M₀` is countable and `θ < ω₁`. -/
theorem towerSub_countable [Countable M₀] {θ : Ordinal.{0}} (hθ : θ < ω₁)
    {C : Type w'} [L.Structure C] (tw : ShelahTower T ltF M₀ θ C) (η : Ordinal.{0}) :
    Countable (towerSub hT tw η) := by
  let _ := tw.nonempty; let _ := tw.models
  have _ : Countable {ξ : Ordinal.{0} // ξ < θ} :=
    (Cardinal.countable_Iio_of_lt_omega_one hθ).to_subtype
  exact skolemHull_countable ltF (hT.realize_axioms C).1 (hT.realize_axioms C).2.1
    ((Set.countable_range tw.baseEmb).union ((Set.to_countable _).image tw.gen))

section
variable {θ : Ordinal.{0}} {C : Type w'} [L.Structure C] (tw : ShelahTower T ltF M₀ θ C)

/-- Monotonicity of `towerSub hT tw` as sets in `C`. -/
theorem towerSub_mono {η₁ η₂ : Ordinal.{0}} (h : η₁ ≤ η₂) :
    (towerSub hT tw η₁ : Set C) ⊆ (towerSub hT tw η₂ : Set C) :=
  let _ := tw.nonempty; let _ := tw.models; let ⟨hordC, ha1C, _, _⟩ := hT.realize_axioms C
  skolemHull_mono ltF hordC ha1C fun _ hx ↦ hx.elim Or.inl fun ⟨ξ, hξ, hxeq⟩ ↦
    Or.inr ⟨ξ, lt_of_lt_of_le hξ h, hxeq⟩

/-- Order monotonicity of `towerSub hT tw` in `L.ElementarySubstructure C`. -/
theorem towerSub_le {η₁ η₂ : Ordinal.{0}} (h : η₁ ≤ η₂) :
    towerSub hT tw η₁ ≤ towerSub hT tw η₂ := towerSub_mono hT tw h

/-- Every base element `tw.baseEmb m` lies in `towerSub hT tw η`. -/
theorem base_mem_towerSub (η : Ordinal.{0}) (m : M₀) : tw.baseEmb m ∈ towerSub hT tw η :=
  let _ := tw.nonempty; let _ := tw.models; let h := hT.realize_axioms C
  subset_skolemHull ltF h.1 h.2.1 _ (Or.inl ⟨m, rfl⟩)

/-- Every generator `tw.gen ξ` with `ξ.1 < η` lies in `towerSub hT tw η`. -/
theorem gen_mem_towerSub {ξ : {ξ : Ordinal.{0} // ξ < θ}} {η : Ordinal.{0}}
    (hξη : ξ.1 < η) : tw.gen ξ ∈ towerSub hT tw η :=
  let _ := tw.nonempty; let _ := tw.models; let h := hT.realize_axioms C
  subset_skolemHull ltF h.1 h.2.1 _ (Or.inr ⟨ξ, hξη, rfl⟩)

/-- Every element of `towerSub hT tw η` lies strictly `ltF`-below `tw.gen ⟨η, hη⟩`. -/
theorem c_gt_towerSub {η : Ordinal.{0}} (hη : η < θ) (y : C)
    (hy : y ∈ towerSub hT tw η) : ltOfFormula ltF C y (tw.gen ⟨η, hη⟩) :=
  let _ := tw.nonempty; let _ := tw.models; let ⟨hordC, ha1C, _, _⟩ := hT.realize_axioms C
  tw.gen_gt_skolemHull hordC ha1C ⟨η, hη⟩ y hy

private lemma towerSub_realize_iff {η : Ordinal.{0}} {m : ℕ}
    (φ : L.BoundedFormula Empty m) (xs : Fin m → towerSub hT tw η) :
    φ.Realize Empty.elim xs ↔ φ.Realize Empty.elim (Subtype.val ∘ xs) := by
  have h := ((towerSub hT tw η).subtype.map_boundedFormula φ Empty.elim xs).symm
  rwa [empty_elim_eq ((towerSub hT tw η).subtype ∘ Empty.elim)] at h
private lemma towerSub_lt_iff {η : Ordinal.{0}} (a b : towerSub hT tw η) :
    ltOfFormula ltF (towerSub hT tw η) a b ↔ ltOfFormula ltF C a.1 b.1 := by
  simpa only [ltOfFormula_iff, comp_pair] using towerSub_realize_iff hT tw ltF ![a, b]

/-- At any successor-limit ordinal `μ`, `towerSub hT tw μ` is the union of earlier levels. -/
theorem towerSub_limit {μ : Ordinal.{0}} (hμ : Order.IsSuccLimit μ) :
    (towerSub hT tw μ : Set C) = ⋃ η : {x // x < μ}, (towerSub hT tw η.1 : Set C) := by
  let _ := tw.nonempty; let _ := tw.models; have ⟨hordC, ha1C, _, _⟩ := hT.realize_axioms C
  have _ : Nonempty {x : Ordinal.{0} // x < μ} := ⟨⟨0, hμ.pos⟩⟩
  refine Set.Subset.antisymm ?_ (Set.iUnion_subset fun η ↦ towerSub_mono hT tw η.2.le)
  refine (skolemHull_mono ltF hordC ha1C ?_).trans (skolemHull_directed_iUnion_eq ltF hordC ha1C
    (fun η : {x : Ordinal.{0} // x < μ} ↦ towerSub hT tw η.1) fun η₁ η₂ ↦
      ⟨⟨max η₁.1 η₂.1, max_lt η₁.2 η₂.2⟩,
        towerSub_mono hT tw (le_max_left _ _), towerSub_mono hT tw (le_max_right _ _)⟩).le
  rintro x (⟨m, rfl⟩ | ⟨ξ, hξ, rfl⟩)
  · exact Set.mem_iUnion.mpr ⟨⟨0, hμ.pos⟩, base_mem_towerSub hT tw 0 m⟩
  · exact Set.mem_iUnion.mpr ⟨⟨ξ.1 + 1, hμ.add_one_lt hξ⟩, gen_mem_towerSub hT tw (lt_add_one _)⟩

/-- At `η + 1` (`η < θ`), `towerSub hT tw (η + 1)` equals the Skolem hull of
`towerSub hT tw η ∪ {tw.gen ⟨η, hη⟩}`. -/
theorem towerSub_succ {η : Ordinal.{0}} (hη : η < θ) :
    (towerSub hT tw (η + 1) : Set C) =
      let _ := tw.nonempty; let _ := tw.models; let h := hT.realize_axioms C
      (skolemHull ltF C h.1 h.2.1 ((towerSub hT tw η : Set C) ∪ {tw.gen ⟨η, hη⟩}) : Set C) := by
  let _ := tw.nonempty; let _ := tw.models; have ⟨hordC, ha1C, _, _⟩ := hT.realize_axioms C
  refine Set.Subset.antisymm (skolemHull_subset_of_elementary ltF hordC ha1C ?_)
    (skolemHull_subset_of_elementary ltF hordC ha1C ?_)
  · rintro x (⟨m, rfl⟩ | ⟨ξ, hξ, rfl⟩)
    · exact subset_skolemHull ltF hordC ha1C _ (Or.inl (base_mem_towerSub hT tw η m))
    · rcases (Order.lt_add_one_iff.mp (show ξ.1 < η + 1 from hξ)).lt_or_eq with hlt | heq
      · exact subset_skolemHull ltF hordC ha1C _ (Or.inl (gen_mem_towerSub hT tw hlt))
      · exact subset_skolemHull ltF hordC ha1C _
          (Or.inr (by simpa only [Set.mem_singleton_iff] using congrArg tw.gen (Subtype.ext heq)))
  · rintro x (hx | rfl)
    exacts [towerSub_mono hT tw (lt_add_one η).le hx, gen_mem_towerSub hT tw (lt_add_one η)]

/-- Canonical elementary embedding between `towerSub hT tw η₁` and `towerSub hT tw η₂` for
`η₁ ≤ η₂`. -/
def towerSub_inclusion {η₁ η₂ : Ordinal.{0}} (h : η₁ ≤ η₂) :
    towerSub hT tw η₁ ↪ₑ[L] towerSub hT tw η₂ where
  toFun x := ⟨x.1, towerSub_mono hT tw h x.2⟩
  map_formula' {_} φ x := ((towerSub hT tw η₂).subtype.map_formula φ
    (fun i ↦ ⟨(x i).1, towerSub_mono hT tw h (x i).2⟩)).symm.trans
    ((towerSub hT tw η₁).subtype.map_formula φ x)

private lemma towerSub_succ_hull {η : Ordinal.{0}} (hη : η < θ) :
    let _ := tw.nonempty; let _ := tw.models
    let a : towerSub hT tw (η + 1) := ⟨tw.gen ⟨η, hη⟩, gen_mem_towerSub hT tw (lt_add_one η)⟩
    let hinc := towerSub_inclusion hT tw (lt_add_one η).le
    (∀ φ ∈ shelahType ltF, φ.Realize Empty.elim ![a]) ∧
    (∀ m : towerSub hT tw η, ltOfFormula ltF (towerSub hT tw (η + 1)) (hinc m) a) ∧
    (let h := hT.realize_axioms (towerSub hT tw (η + 1)); (skolemHull ltF
      (towerSub hT tw (η + 1)) h.1 h.2.1 (Set.range hinc ∪ {a}) :
        Set (towerSub hT tw (η + 1))) = Set.univ) := by
  let _ := tw.nonempty; let _ := tw.models
  have ⟨hordC, ha1C, _, _⟩ := hT.realize_axioms C
  have ⟨hord1, ha11, _, _⟩ := hT.realize_axioms (towerSub hT tw (η + 1))
  let hinc := towerSub_inclusion hT tw (lt_add_one η).le
  let a : towerSub hT tw (η + 1) := ⟨tw.gen ⟨η, hη⟩, gen_mem_towerSub hT tw (lt_add_one η)⟩
  refine ⟨fun φ hφ ↦ ?_,
    fun m ↦ (towerSub_lt_iff hT tw (hinc m) a).mpr (c_gt_towerSub hT tw hη m.1 m.2), ?_⟩
  · have hsub := ((towerSub hT tw (η + 1)).subtype.map_boundedFormula φ Empty.elim ![a]).mp
    rw [empty_elim_eq ((towerSub hT tw (η + 1)).subtype ∘ Empty.elim), comp_singleton] at hsub
    exact hsub (tw.gen_realize_type ⟨η, hη⟩ φ hφ)
  · rw [Set.eq_univ_iff_forall]; intro z
    have hz_succ : z.1 ∈ (towerSub hT tw (η + 1) : Set C) := z.2
    rw [towerSub_succ hT tw hη] at hz_succ
    have him : (towerSub hT tw (η + 1)).subtype '' (Set.range hinc ∪ {a}) =
        (towerSub hT tw η : Set C) ∪ {tw.gen ⟨η, hη⟩} := by
      ext u; constructor
      · rintro ⟨_, ⟨m, rfl⟩ | rfl, rfl⟩; exacts [Or.inl m.2, Or.inr rfl]
      · rintro (hu | rfl)
        exacts [⟨hinc ⟨u, hu⟩, Or.inl ⟨⟨u, hu⟩, rfl⟩, rfl⟩, ⟨a, Or.inr rfl, rfl⟩]
    exact (mem_skolemHull_map_elementary ltF hord1 ha11 hordC ha1C
      (towerSub hT tw (η + 1)).subtype _ z).mpr (him ▸ hz_succ)

/-- Every inclusion `towerSub hT tw η₁ ⊆ towerSub hT tw η₂` (`η₁ ≤ η₂`) is an
`ltF`-end-extension. -/
theorem towerSub_isEndExtension {η₁ η₂ : Ordinal.{0}} (h : η₁ ≤ η₂)
    {y : C} (hy : y ∈ towerSub hT tw η₂) {x : C} (hx : x ∈ towerSub hT tw η₁)
    (hyx : ltOfFormula ltF C y x) : y ∈ towerSub hT tw η₁ := by
  let _ := tw.nonempty; let _ := tw.models; have ⟨hordC, ha1C, _, _⟩ := hT.realize_axioms C
  induction η₂ using Ordinal.limitRecOn generalizing y with
  | zero => obtain rfl := le_bot_iff.mp h; exact hy
  | add_one ζ ih =>
    rcases lt_or_eq_of_le h with hlt | rfl
    · have hle : η₁ ≤ ζ := Order.lt_add_one_iff.mp hlt
      by_cases hζ : ζ < θ
      · obtain ⟨ha_type, hgt, h_hull⟩ := towerSub_succ_hull hT tw hζ
        obtain ⟨y₀, hy₀⟩ := (isFormulaEndExtension_iff.mp (skolemHull_isFormulaEndExtension hT
          (towerSub_inclusion hT tw (lt_add_one ζ).le) ha_type hgt h_hull))
          ⟨x, towerSub_mono hT tw hle hx⟩ ⟨y, hy⟩ ((towerSub_lt_iff hT tw ⟨y, hy⟩
            (towerSub_inclusion hT tw (lt_add_one ζ).le
              ⟨x, towerSub_mono hT tw hle hx⟩)).mpr hyx)
        have hy_eq : (y₀ : C) = y := congrArg (fun w : towerSub hT tw (ζ + 1) ↦ (w : C)) hy₀
        exact ih hle (hy_eq ▸ y₀.2) hyx
      · have h_sub : (towerSub hT tw (ζ + 1) : Set C) ⊆ (towerSub hT tw ζ : Set C) :=
          skolemHull_mono ltF hordC ha1C fun _ hz ↦ hz.elim Or.inl fun ⟨ξ, hξ, heq⟩ ↦
            Or.inr ⟨ξ, (Order.lt_add_one_iff.mp hξ).lt_of_ne fun (e : ξ.1 = ζ) ↦
              hζ (e ▸ ξ.2), heq⟩
        exact ih hle (h_sub hy) hyx
    · exact hy
  | limit μ hμ ih =>
    rcases h.lt_or_eq with hlt | rfl
    · obtain ⟨γ, hγy⟩ := Set.mem_iUnion.mp (by rw [← towerSub_limit hT tw hμ]; exact hy)
      exact ih (max η₁ γ.1) (max_lt hlt γ.2) (le_max_left _ _)
        (towerSub_mono hT tw (le_max_right _ _) hγy) hyx
    · exact hy

/-- Almost minimality of each successor step `towerSub hT tw (η + 1)` over `towerSub hT tw η`. -/
theorem towerSub_almost_minimal {η : Ordinal.{0}} (hη : η < θ)
    (S : L.ElementarySubstructure (towerSub hT tw (η + 1)))
    (hMS : Set.range (towerSub_inclusion hT tw (lt_add_one η).le) ⊂ (S : Set _))
    (hSN : ∀ y ∈ S, ∀ x : towerSub hT tw (η + 1),
      ltOfFormula ltF (towerSub hT tw (η + 1)) x y → x ∈ S) :
    (S : Set (towerSub hT tw (η + 1))) = Set.univ := by
  let _ := tw.nonempty; let _ := tw.models; have h := towerSub_succ_hull hT tw hη
  exact shelah_almost_minimal hT (towerSub_inclusion hT tw (lt_add_one η).le) h.1 h.2.1 h.2.2
    S hMS hSN

end
end TowerLevels
end CompactnessTower

section ClaimsAndMainTheorem

universe u v w w'

private def exN {L : Language.{u, v}} :
    ∀ {m : ℕ} (k : ℕ), L.BoundedFormula Empty (m + k) → L.BoundedFormula Empty m
  | _, 0, φ => φ | m, k + 1, φ => exN (m := m) k φ.ex
private lemma realize_exN {L : Language.{u, v}} {M : Type*} [L.Structure M] :
    ∀ {m k : ℕ} (φ : L.BoundedFormula Empty (m + k)) (v : Empty → M) (xs : Fin m → M),
      (exN k φ).Realize v xs ↔ ∃ zs : Fin k → M, φ.Realize v (Fin.append xs zs)
  | _, 0, _, _, _ => by
    simp only [exN, show ∀ (xs : Fin _ → M) (zs : Fin 0 → M), Fin.append xs zs = xs from
      fun xs zs ↦ funext (Fin.append_left xs zs)]
    exact ⟨fun h ↦ ⟨Fin.elim0, h⟩, fun ⟨_, h⟩ ↦ h⟩
  | m, k + 1, φ, v, xs => (realize_exN (m := m) (k := k) φ.ex v xs).trans
      ⟨fun ⟨zs, hzs⟩ ↦ let ⟨z, hz⟩ := BoundedFormula.realize_ex.mp hzs
          ⟨Fin.snoc zs z, by simpa only [Fin.append_snoc] using hz⟩,
        fun ⟨zs, hz⟩ ↦ ⟨Fin.init zs, BoundedFormula.realize_ex.mpr ⟨zs (Fin.last k),
          by simpa only [← Fin.append_snoc, Fin.snoc_init_self] using hz⟩⟩⟩
private def conjFin {L : Language.{u, v}} {m : ℕ} :
    ∀ {k : ℕ}, (Fin k → L.BoundedFormula Empty m) → L.BoundedFormula Empty m
  | 0, _ => ⊤ | _ + 1, f => f 0 ⊓ conjFin (fun i ↦ f i.succ)
private lemma realize_conjFin {L : Language.{u, v}} {M : Type*} [L.Structure M] {m : ℕ}
    (v : Empty → M) (xs : Fin m → M) : ∀ {k : ℕ} (f : Fin k → L.BoundedFormula Empty m),
    (conjFin f).Realize v xs ↔ ∀ i : Fin k, (f i).Realize v xs
  | 0, _ => by simp [conjFin]
  | _ + 1, f => by
    simp only [conjFin, BoundedFormula.realize_inf, realize_conjFin, Fin.forall_fin_succ]
private lemma bfSeq_forth_finset {L : Language.{u, v}} {M N : Type*} [L.Structure M]
    [L.Structure N] {δ : Ordinal.{0}} {P : Ordinal.{0} → Set (FinitePartialIso L M N)}
    (hP : IsFiniteBackAndForthSeq δ P) (s : Finset M) {ξ : Ordinal.{0}}
    (hξ : ξ + (s.card : Ordinal.{0}) ≤ δ) {p : FinitePartialIso L M N}
    (hp : p ∈ P (ξ + (s.card : Ordinal.{0}))) : ∃ p' ∈ P ξ, p ≤ p' ∧ (s : Set M) ⊆ p'.dom := by
  classical
  induction s using Finset.induction generalizing p with
  | empty => exact ⟨p, by simpa using hp, le_rfl, by simp⟩
  | @insert a s ha ih =>
    rw [Finset.card_insert_of_notMem ha, Nat.cast_succ, ← add_assoc] at hξ hp
    obtain ⟨p₁, hp₁, hpp₁, ha₁⟩ := hP.forth ((Order.lt_succ _).trans_le hξ) p hp a
    obtain ⟨p', hp', hp₁p', hs'⟩ := ih (le_trans le_self_add hξ) hp₁
    exact ⟨p', hp', hpp₁.trans hp₁p',
      Finset.coe_insert a s ▸ Set.insert_subset (FinitePartialIso.dom_le_dom hp₁p' ha₁) hs'⟩
private lemma bfSeq_back_finset {L : Language.{u, v}} {M N : Type*} [L.Structure M]
    [L.Structure N] {δ : Ordinal.{0}} {P : Ordinal.{0} → Set (FinitePartialIso L M N)}
    (hP : IsFiniteBackAndForthSeq δ P) (s : Finset N) {ξ : Ordinal.{0}}
    (hξ : ξ + (s.card : Ordinal.{0}) ≤ δ) {p : FinitePartialIso L M N}
    (hp : p ∈ P (ξ + (s.card : Ordinal.{0}))) : ∃ p' ∈ P ξ, p ≤ p' ∧ (s : Set N) ⊆ p'.cod := by
  classical
  induction s using Finset.induction generalizing p with
  | empty => exact ⟨p, by simpa using hp, le_rfl, by simp⟩
  | @insert b s hb ih =>
    rw [Finset.card_insert_of_notMem hb, Nat.cast_succ, ← add_assoc] at hξ hp
    obtain ⟨p₁, hp₁, hpp₁, hb₁⟩ := hP.back ((Order.lt_succ _).trans_le hξ) p hp b
    obtain ⟨p', hp', hp₁p', hs'⟩ := ih (le_trans le_self_add hξ) hp₁
    exact ⟨p', hp', hpp₁.trans hp₁p',
      Finset.coe_insert b s ▸ Set.insert_subset (FinitePartialIso.cod_le_cod hp₁p' hb₁) hs'⟩

section Claims

variable {L : Language.{u, v}} [Countable L.Symbols] {T : L.Theory}
  {ltF : L.BoundedFormula Empty 2}

/-- Order-indiscernibility of tower generators: strictly increasing tuples `(c_{β₁}, …, c_{βₙ})`
and `(c_{γ₁}, …, c_{γₙ})` realize the same first-order formulas with parameters from
`baseEmb(M₀)`. -/
theorem claimB_realize_iff (hT : IsShelahTheory T ltF) {M₀ : Type w} [L.Structure M₀]
    {θ : Ordinal.{0}} {C : Type w'} [L.Structure C]
    (tw : ShelahTower T ltF M₀ θ C) {m n : ℕ} (φ : L.BoundedFormula Empty (m + n))
    (u : Fin m → M₀) {β γ : Fin n → {ξ : Ordinal.{0} // ξ < θ}}
    (hβ : StrictMono fun i ↦ (β i).1) (hγ : StrictMono fun i ↦ (γ i).1) :
    φ.Realize Empty.elim (Fin.append (tw.baseEmb ∘ u) (tw.gen ∘ β)) ↔
      φ.Realize Empty.elim (Fin.append (tw.baseEmb ∘ u) (tw.gen ∘ γ)) := by
  let _ := tw.nonempty; let _ := tw.models
  induction n with
  | zero =>
    have h0 (ρ : Fin 0 → {ξ : Ordinal.{0} // ξ < θ}) : Fin.append (tw.baseEmb ∘ u)
        (tw.gen ∘ ρ) = tw.baseEmb ∘ u := funext fun i ↦
      by conv_lhs => rw [show i = Fin.castAdd 0 i from rfl, Fin.append_left]
    rw [h0 β, h0 γ]
  | succ n ih =>
    have hstep {ρ : Fin (n + 1) → {ξ : Ordinal.{0} // ξ < θ}}
        (hρ : StrictMono fun i ↦ (ρ i).1) :
        φ.Realize Empty.elim (Fin.append (tw.baseEmb ∘ u) (tw.gen ∘ ρ)) ↔
          (psiSchema ltF φ).Realize Empty.elim
            (Fin.append (tw.baseEmb ∘ u) (tw.gen ∘ Fin.init ρ)) := by
      let ρL := ρ (Fin.last n); let Mρ := towerSub hT tw ρL.1
      let uρ : Fin (m + n) → Mρ := Fin.addCases
        (fun i ↦ ⟨tw.baseEmb (u i), base_mem_towerSub hT tw ρL.1 (u i)⟩)
        (fun i ↦ ⟨tw.gen (Fin.init ρ i), gen_mem_towerSub hT tw (hρ i.castSucc_lt_last)⟩)
      have huρ : Mρ.subtype ∘ uρ = Fin.append (tw.baseEmb ∘ u) (tw.gen ∘ Fin.init ρ) :=
        funext (Fin.addCases (fun i ↦ by simp [uρ, Fin.append_left])
          fun i ↦ by simp [uρ, Fin.append_right])
      have hsnoc : Fin.append (tw.baseEmb ∘ u) (tw.gen ∘ ρ) =
          Fin.snoc (Mρ.subtype ∘ uρ) (tw.gen ρL) := by
        rw [huρ, ← Fin.append_snoc, ← Fin.comp_snoc, Fin.snoc_init_self]
      have ⟨hord, ha1, ha2, ha3⟩ := hT.realize_axioms Mρ
      have hU := unique_realize_shelahType ltF hord ha1 ha2 ha3 Mρ.subtype
        (tw.gen_realize_type ρL) (fun z ↦ c_gt_towerSub hT tw ρL.2 z.1 z.2) φ uρ
      have hmap := (Mρ.subtype.map_boundedFormula (psiSchema ltF φ) Empty.elim uρ).symm
      rw [empty_elim_eq (Mρ.subtype ∘ Empty.elim), huρ] at hmap; rw [hsnoc, hU, hmap]
    rw [hstep hβ, hstep hγ]
    exact ih (psiSchema ltF φ) (fun _ _ hij ↦ hβ (Fin.castSucc_lt_castSucc_iff.mpr hij))
      (fun _ _ hij ↦ hγ (Fin.castSucc_lt_castSucc_iff.mpr hij))

variable (hT : IsShelahTheory T ltF) {M₀ : Type w} [L.Structure M₀]

/-- The elementary substructure `SH(baseEmb(M₀) ∪ {gen (β i) | i})` generated by `M₀` and a
finite tuple of tower generators. -/
noncomputable def hullOfTuple {θ : Ordinal.{0}} {C : Type w'} [L.Structure C]
    (tw : ShelahTower T ltF M₀ θ C) {n : ℕ} (β : Fin n → {ξ : Ordinal.{0} // ξ < θ}) :
    L.ElementarySubstructure C :=
  let _ := tw.nonempty; let _ := tw.models; let h := hT.realize_axioms C
  skolemHull ltF C h.1 h.2.1 (Set.range tw.baseEmb ∪ Set.range (tw.gen ∘ β))

/-- Every base element `tw.baseEmb x` belongs to `hullOfTuple hT tw β`. -/
theorem base_mem_hullOfTuple {θ : Ordinal.{0}} {C : Type w'} [L.Structure C]
    (tw : ShelahTower T ltF M₀ θ C) {n : ℕ} (β : Fin n → {ξ : Ordinal.{0} // ξ < θ})
    (x : M₀) : tw.baseEmb x ∈ hullOfTuple hT tw β :=
  let _ := tw.nonempty; let _ := tw.models; let h := hT.realize_axioms C
  subset_skolemHull ltF h.1 h.2.1 _ (Or.inl ⟨x, rfl⟩)

/-- Every generator `tw.gen (β i)` belongs to `hullOfTuple hT tw β`. -/
theorem gen_mem_hullOfTuple {θ : Ordinal.{0}} {C : Type w'} [L.Structure C]
    (tw : ShelahTower T ltF M₀ θ C) {n : ℕ} (β : Fin n → {ξ : Ordinal.{0} // ξ < θ})
    (i : Fin n) : tw.gen (β i) ∈ hullOfTuple hT tw β :=
  let _ := tw.nonempty; let _ := tw.models; let h := hT.realize_axioms C
  subset_skolemHull ltF h.1 h.2.1 _ (Or.inr ⟨i, rfl⟩)

private lemma snoc_append_natAdd {C : Type w'} {M n l : ℕ} (a : Fin (M + n) → C)
    (zs : Fin l → C) (j : Fin l) :
    Fin.append a zs ∘ Fin.snoc (Fin.castAdd l) (Fin.natAdd (M + n) j) = Fin.snoc a (zs j) := by
  ext i; induction i using Fin.lastCases <;> simp [Fin.append_left, Fin.append_right]
private def skTupleBind (ltF : L.BoundedFormula Empty 2) {M n k : ℕ}
    (ts : Fin k → (skolemLanguage L).Term (Fin (M + n)))
    (tail : L.BoundedFormula Empty (M + n + k)) : L.BoundedFormula Empty (M + n) :=
  exN k (conjFin (fun j : Fin k ↦ rebind (skolemTermGraphFormula ltF (ts j))
    (Fin.snoc (Fin.castAdd k) (Fin.natAdd (M + n) j))) ⊓ tail)

section
variable {θ : Ordinal.{0}} {C : Type w'} [L.Structure C] (tw : ShelahTower T ltF M₀ θ C)

include hT tw in
private noncomputable def skEval {k : ℕ} (t : (skolemLanguage L).Term (Fin k))
    (v : Fin k → C) : C :=
  let _ := tw.nonempty; let _ := tw.models; let h := hT.realize_axioms C
  @Term.realize (skolemLanguage L) C (definableSkolemStructure ltF C h.1 h.2.1) (Fin k) v t
private lemma skEval_var {k : ℕ} (i : Fin k) (v : Fin k → C) :
    skEval hT tw (Term.var i) v = v i :=
  let _ := tw.nonempty; let _ := tw.models; let h := hT.realize_axioms C
  @Term.realize_var (skolemLanguage L) C (definableSkolemStructure ltF C h.1 h.2.1) _ v i
private lemma skEval_relabel {k k' : ℕ} (t : (skolemLanguage L).Term (Fin k))
    (f : Fin k → Fin k') (v : Fin k' → C) :
    skEval hT tw (t.relabel f) v = skEval hT tw t (v ∘ f) :=
  let _ := tw.nonempty; let _ := tw.models; let h := hT.realize_axioms C
  let _ := definableSkolemStructure ltF C h.1 h.2.1; Term.realize_relabel
private lemma realize_graph_skEval {k : ℕ} (t : (skolemLanguage L).Term (Fin k))
    (v : Fin k → C) (x : C) :
    (skolemTermGraphFormula ltF t).Realize Empty.elim (Fin.snoc v x) ↔ skEval hT tw t v = x :=
  let _ := tw.nonempty; let _ := tw.models; let h := hT.realize_axioms C
  realize_skolemTermGraphFormula ltF h.1 h.2.1 t v x
private lemma mem_hullOfTuple_iff [Nonempty M₀] {n : ℕ}
    (β : Fin n → {ξ : Ordinal.{0} // ξ < θ}) (x : C) :
    x ∈ hullOfTuple hT tw β ↔
      ∃ (m : ℕ) (u : Fin m → M₀) (t : (skolemLanguage L).Term (Fin (m + n))),
        skEval hT tw t (Fin.append (tw.baseEmb ∘ u) (tw.gen ∘ β)) = x := by
  classical
  let _ := tw.nonempty; let _ := tw.models; have ⟨hordC, ha1C, _, _⟩ := hT.realize_axioms C
  constructor
  · intro hx
    obtain ⟨k, t, v, hv, htv⟩ := (mem_skolemHull_iff_exists_term ltF hordC ha1C _ x).mp hx
    let u : Fin k → M₀ := fun i ↦
      if h : v i ∈ Set.range tw.baseEmb then h.choose else Classical.arbitrary M₀
    let idx : Fin k → Fin (k + n) := fun i ↦ if h : v i ∈ Set.range tw.baseEmb then
      Fin.castAdd n i else Fin.natAdd k ((hv i).resolve_left h).choose
    refine ⟨k, u, t.relabel idx, ?_⟩; rw [skEval_relabel]
    have hcomp : Fin.append (tw.baseEmb ∘ u) (tw.gen ∘ β) ∘ idx = v := funext fun i ↦ by
      dsimp only [idx, u]; by_cases h : v i ∈ Set.range tw.baseEmb
      · simp only [h, ↓reduceDIte, Function.comp_apply, Fin.append_left]; exact h.choose_spec
      · simp only [h, ↓reduceDIte, Function.comp_apply, Fin.append_right]
        exact ((hv i).resolve_left h).choose_spec
    change skEval hT tw t _ = x; rwa [hcomp]
  · rintro ⟨m, u, t, rfl⟩
    exact (mem_skolemHull_iff_exists_term ltF hordC ha1C _ _).mpr ⟨m + n, t,
      Fin.append (tw.baseEmb ∘ u) (tw.gen ∘ β), Fin.addCases
        (fun i ↦ Or.inl ⟨u i, by simp [Fin.append_left]⟩)
        (fun j ↦ Or.inr ⟨j, by simp [Fin.append_right]⟩), rfl⟩
private lemma hullOfTuple_tuple_rep [Nonempty M₀] {n l : ℕ}
    (β : Fin n → {ξ : Ordinal.{0} // ξ < θ}) (xs : Fin l → hullOfTuple hT tw β) :
    ∃ (M : ℕ) (U : Fin M → M₀) (ts : Fin l → (skolemLanguage L).Term (Fin (M + n))),
      ∀ j : Fin l, skEval hT tw (ts j) (Fin.append (tw.baseEmb ∘ U) (tw.gen ∘ β)) =
        (xs j : C) := by
  classical
  choose m u t ht using fun j : Fin l ↦ (mem_hullOfTuple_iff hT tw β (xs j : C)).mp (xs j).2
  let e := Fintype.equivFin (Σ j : Fin l, Fin (m j))
  let M := Fintype.card (Σ j : Fin l, Fin (m j))
  let U : Fin M → M₀ := fun p ↦ u (e.symm p).1 (e.symm p).2
  let liftIdx (j : Fin l) : Fin (m j + n) → Fin (M + n) :=
    Fin.addCases (fun i ↦ Fin.castAdd n (e ⟨j, i⟩)) (Fin.natAdd M)
  refine ⟨M, U, fun j ↦ (t j).relabel (liftIdx j), fun j ↦ ?_⟩; rw [skEval_relabel]
  have hcomp : Fin.append (tw.baseEmb ∘ U) (tw.gen ∘ β) ∘ liftIdx j =
      Fin.append (tw.baseEmb ∘ u j) (tw.gen ∘ β) := funext (Fin.addCases
    (fun i ↦ by dsimp only [Function.comp_apply, liftIdx]; rw [Fin.addCases_left, Fin.append_left,
      Fin.append_left]; dsimp only [Function.comp_apply, U]; rw [e.symm_apply_apply])
    fun i ↦ by simp only [Function.comp_apply, liftIdx, Fin.addCases_right, Fin.append_right])
  rw [hcomp]; exact ht j
private lemma realize_graph_pair_eq
    {n m₁ m₂ : ℕ} {β γ : Fin n → {ξ : Ordinal.{0} // ξ < θ}}
    (hβ : StrictMono fun i ↦ (β i).1) (hγ : StrictMono fun i ↦ (γ i).1)
    (u₁ : Fin m₁ → M₀) (t₁ : (skolemLanguage L).Term (Fin (m₁ + n)))
    (u₂ : Fin m₂ → M₀) (t₂ : (skolemLanguage L).Term (Fin (m₂ + n))) :
    skEval hT tw t₁ (Fin.append (tw.baseEmb ∘ u₁) (tw.gen ∘ β)) =
      skEval hT tw t₂ (Fin.append (tw.baseEmb ∘ u₂) (tw.gen ∘ β)) ↔
    skEval hT tw t₁ (Fin.append (tw.baseEmb ∘ u₁) (tw.gen ∘ γ)) =
      skEval hT tw t₂ (Fin.append (tw.baseEmb ∘ u₂) (tw.gen ∘ γ)) := by
  let _ := tw.nonempty; let _ := tw.models
  let mkIdx {k : ℕ} (g : Fin k → Fin (m₁ + m₂)) : Fin ((k + n) + 1) → Fin ((m₁ + m₂ + n) + 1) :=
    Fin.lastCases (Fin.last _) (Fin.addCases (fun i ↦ (Fin.castAdd n (g i)).castSucc)
      (fun j ↦ (Fin.natAdd (m₁ + m₂) j).castSucc))
  let φ : L.BoundedFormula Empty ((m₁ + m₂) + n) :=
    (rebind (skolemTermGraphFormula ltF t₁) (mkIdx (Fin.castAdd m₂)) ⊓
      rebind (skolemTermGraphFormula ltF t₂) (mkIdx (Fin.natAdd m₁))).ex
  have hreal (ρ : Fin n → {ξ : Ordinal.{0} // ξ < θ}) :
      φ.Realize Empty.elim (Fin.append (tw.baseEmb ∘ Fin.append u₁ u₂) (tw.gen ∘ ρ)) ↔
        skEval hT tw t₁ (Fin.append (tw.baseEmb ∘ u₁) (tw.gen ∘ ρ)) =
          skEval hT tw t₂ (Fin.append (tw.baseEmb ∘ u₂) (tw.gen ∘ ρ)) := by
    have harg {k : ℕ} (g : Fin k → Fin (m₁ + m₂)) (u : Fin k → M₀)
        (hg : ∀ i, Fin.append u₁ u₂ (g i) = u i) (z : C) :
        Fin.snoc (Fin.append (tw.baseEmb ∘ Fin.append u₁ u₂) (tw.gen ∘ ρ)) z ∘ mkIdx g =
          Fin.snoc (Fin.append (tw.baseEmb ∘ u) (tw.gen ∘ ρ)) z := by
      ext i; cases i using Fin.lastCases with
      | last => dsimp only [Function.comp_apply, mkIdx]; simp
      | cast j => cases j using Fin.addCases with
        | left a => dsimp only [Function.comp_apply, mkIdx]; rw [Fin.lastCases_castSucc,
            Fin.addCases_left, Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.append_left,
            Fin.append_left]; exact congrArg tw.baseEmb (hg a)
        | right b => dsimp only [Function.comp_apply, mkIdx]; rw [Fin.lastCases_castSucc,
            Fin.addCases_right, Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.append_right,
            Fin.append_right]
    simp only [φ, BoundedFormula.realize_ex, BoundedFormula.realize_inf, realize_rebind,
      harg (Fin.castAdd m₂) u₁ (Fin.append_left u₁ u₂),
      harg (Fin.natAdd m₁) u₂ (Fin.append_right u₁ u₂), realize_graph_skEval hT tw]
    exact ⟨fun ⟨z, h1, h2⟩ ↦ h1.trans h2.symm, fun h ↦ ⟨_, rfl, h.symm⟩⟩
  rw [← hreal β, ← hreal γ]; exact claimB_realize_iff hT tw φ (Fin.append u₁ u₂) hβ hγ
private noncomputable def mapHull [Nonempty M₀]
    {n : ℕ} {β γ : Fin n → {ξ : Ordinal.{0} // ξ < θ}}
    (x : hullOfTuple hT tw β) : hullOfTuple hT tw γ :=
  let h := (mem_hullOfTuple_iff hT tw β x.1).mp x.2
  ⟨skEval hT tw h.choose_spec.choose_spec.choose
    (Fin.append (tw.baseEmb ∘ h.choose_spec.choose) (tw.gen ∘ γ)),
    (mem_hullOfTuple_iff hT tw γ _).mpr ⟨_, _, _, rfl⟩⟩
private lemma mapHull_eval [Nonempty M₀]
    {n : ℕ} {β γ : Fin n → {ξ : Ordinal.{0} // ξ < θ}}
    (hβ : StrictMono fun i ↦ (β i).1) (hγ : StrictMono fun i ↦ (γ i).1)
    {m : ℕ} (u : Fin m → M₀) (t : (skolemLanguage L).Term (Fin (m + n)))
    (x : hullOfTuple hT tw β)
    (hx : skEval hT tw t (Fin.append (tw.baseEmb ∘ u) (tw.gen ∘ β)) = x.1) :
    (mapHull hT tw (γ := γ) x : C) =
      skEval hT tw t (Fin.append (tw.baseEmb ∘ u) (tw.gen ∘ γ)) :=
  let h := (mem_hullOfTuple_iff hT tw β x.1).mp x.2
  (realize_graph_pair_eq hT tw hβ hγ _ _ u t).mp
    (h.choose_spec.choose_spec.choose_spec.trans hx.symm)
private lemma realize_skTupleBind {M n k : ℕ}
    (ts : Fin k → (skolemLanguage L).Term (Fin (M + n)))
    (tail : L.BoundedFormula Empty (M + n + k))
    (u : Fin M → M₀) (ρ : Fin n → {ξ : Ordinal.{0} // ξ < θ}) :
    (skTupleBind ltF ts tail).Realize Empty.elim (Fin.append (tw.baseEmb ∘ u) (tw.gen ∘ ρ)) ↔
      tail.Realize Empty.elim (Fin.append (Fin.append (tw.baseEmb ∘ u) (tw.gen ∘ ρ))
        fun j ↦ skEval hT tw (ts j) (Fin.append (tw.baseEmb ∘ u) (tw.gen ∘ ρ))) := by
  rw [skTupleBind, realize_exN]
  simp only [BoundedFormula.realize_inf, realize_conjFin, realize_rebind,
    snoc_append_natAdd, realize_graph_skEval hT tw]
  exact ⟨fun ⟨zs, hzs, ht⟩ ↦ by rwa [show (fun j ↦ skEval hT tw (ts j) _) = zs from funext hzs],
    fun ht ↦ ⟨_, fun _ ↦ rfl, ht⟩⟩
end

/-- For any two strictly increasing `n`-tuples `β, γ` of ordinal indices `< θ`, mapping
`tw.gen (β i) ↦ tw.gen (γ i)` and fixing `tw.baseEmb(M₀)` determines an isomorphism
`hullOfTuple hT tw β ≃[L] hullOfTuple hT tw γ`. -/
noncomputable def claimA_hullEquiv [Nonempty M₀]
    {θ : Ordinal.{0}} {C : Type w'} [L.Structure C] (tw : ShelahTower T ltF M₀ θ C)
    {n : ℕ} {β γ : Fin n → {ξ : Ordinal.{0} // ξ < θ}}
    (hβ : StrictMono fun i ↦ (β i).1) (hγ : StrictMono fun i ↦ (γ i).1) :
    hullOfTuple hT tw β ≃[L] hullOfTuple hT tw γ where
  toFun := mapHull hT tw
  invFun := mapHull hT tw
  left_inv x := let ⟨_, u, t, ht⟩ := (mem_hullOfTuple_iff hT tw β x.1).mp x.2; Subtype.ext <|
    (mapHull_eval hT tw hγ hβ u t _ (mapHull_eval hT tw hβ hγ u t x ht).symm).trans ht
  right_inv y := let ⟨_, u, t, ht⟩ := (mem_hullOfTuple_iff hT tw γ y.1).mp y.2; Subtype.ext <|
    (mapHull_eval hT tw hβ hγ u t _ (mapHull_eval hT tw hγ hβ u t y ht).symm).trans ht
  map_fun' {l} f xs := by
    let y : hullOfTuple hT tw β := Structure.funMap f xs
    obtain ⟨M, U, ts, hts⟩ := hullOfTuple_tuple_rep hT tw β (Fin.snoc xs y)
    let env (ρ : Fin n → {ξ : Ordinal.{0} // ξ < θ}) :=
      Fin.append (tw.baseEmb ∘ U) (tw.gen ∘ ρ)
    have hts' (j : Fin l) : skEval hT tw (ts j.castSucc) (env β) = (xs j : C) := by
      simpa [env, Fin.snoc_castSucc] using hts j.castSucc
    have htsL : skEval hT tw (ts (Fin.last l)) (env β) = (y : C) := by
      simpa [env, Fin.snoc_last] using hts (Fin.last l)
    let φ := skTupleBind ltF ts ((Term.func f fun j : Fin l ↦
      &(Fin.natAdd (M + n) j.castSucc)) =' &(Fin.natAdd (M + n) (Fin.last l)))
    have hφ (ρ : Fin n → {ξ : Ordinal.{0} // ξ < θ}) :
        φ.Realize Empty.elim (env ρ) ↔ Structure.funMap (L := L) f
          (fun j ↦ skEval hT tw (ts j.castSucc) (env ρ)) =
          skEval hT tw (ts (Fin.last l)) (env ρ) := by
      rw [realize_skTupleBind hT tw]; simp only [env, BoundedFormula.realize_bdEqual,
        Term.realize_func, Function.comp_apply, Term.realize_var, Sum.elim_inr, Fin.append_right]
    have hγ_true := (hφ γ).mp ((claimB_realize_iff hT tw φ U hβ hγ).mp
      ((hφ β).mpr (by rw [funext hts', htsL]; rfl)))
    exact Subtype.ext <| (mapHull_eval hT tw hβ hγ U _ y htsL).trans <| hγ_true.symm.trans <|
      congrArg (Structure.funMap (L := L) f)
        (funext fun j ↦ (mapHull_eval hT tw hβ hγ U _ (xs j) (hts' j)).symm)
  map_rel' {l} R xs := by
    obtain ⟨M, U, ts, hts⟩ := hullOfTuple_tuple_rep hT tw β xs
    let env (ρ : Fin n → {ξ : Ordinal.{0} // ξ < θ}) :=
      Fin.append (tw.baseEmb ∘ U) (tw.gen ∘ ρ)
    let φ := skTupleBind ltF ts (R.boundedFormula fun j : Fin l ↦ &(Fin.natAdd (M + n) j))
    have hφ (ρ : Fin n → {ξ : Ordinal.{0} // ξ < θ}) : φ.Realize Empty.elim (env ρ) ↔
        Structure.RelMap R (fun j ↦ skEval hT tw (ts j) (env ρ)) := by
      rw [realize_skTupleBind hT tw]; simp only [env, BoundedFormula.realize_rel,
        Function.comp_apply, Term.realize_var, Sum.elim_inr, Fin.append_right]
    have hrel := (hφ β).symm.trans ((claimB_realize_iff hT tw φ U hβ hγ).trans (hφ γ))
    change Structure.RelMap R (fun j ↦ (mapHull hT tw (γ := γ) (xs j) : C)) ↔
      Structure.RelMap R (fun j ↦ (xs j : C))
    rw [show (fun j ↦ (mapHull hT tw (γ := γ) (xs j) : C)) = fun j ↦
        skEval hT tw (ts j) (env γ) from
        funext fun j ↦ mapHull_eval hT tw hβ hγ U _ (xs j) (hts j),
      show (fun j ↦ (xs j : C)) = fun j ↦ skEval hT tw (ts j) (env β) from
        funext fun j ↦ (hts j).symm]
    exact hrel.symm

/-- `claimA_hullEquiv` fixes `tw.baseEmb(M₀)` pointwise. -/
theorem claimA_hullEquiv_base [Nonempty M₀]
    {θ : Ordinal.{0}} {C : Type w'} [L.Structure C] (tw : ShelahTower T ltF M₀ θ C)
    {n : ℕ} {β γ : Fin n → {ξ : Ordinal.{0} // ξ < θ}}
    (hβ : StrictMono fun i ↦ (β i).1) (hγ : StrictMono fun i ↦ (γ i).1) (x : M₀) :
    (claimA_hullEquiv hT tw hβ hγ ⟨tw.baseEmb x, base_mem_hullOfTuple hT tw β x⟩ : C) =
      tw.baseEmb x := by
  have h0 (ρ : Fin n → {ξ : Ordinal.{0} // ξ < θ}) : skEval hT tw (Term.var (Fin.castAdd n 0))
      (Fin.append (tw.baseEmb ∘ ![x]) (tw.gen ∘ ρ)) = tw.baseEmb x :=
    (skEval_var hT tw _ _).trans (Fin.append_left _ _ _)
  exact (mapHull_eval hT tw hβ hγ ![x] (Term.var (Fin.castAdd n 0))
    ⟨tw.baseEmb x, base_mem_hullOfTuple hT tw β x⟩ (h0 β)).trans (h0 γ)

/-- `claimA_hullEquiv` maps `tw.gen (β i)` to `tw.gen (γ i)`. -/
theorem claimA_hullEquiv_gen [Nonempty M₀]
    {θ : Ordinal.{0}} {C : Type w'} [L.Structure C] (tw : ShelahTower T ltF M₀ θ C)
    {n : ℕ} {β γ : Fin n → {ξ : Ordinal.{0} // ξ < θ}}
    (hβ : StrictMono fun i ↦ (β i).1) (hγ : StrictMono fun i ↦ (γ i).1) (i : Fin n) :
    (claimA_hullEquiv hT tw hβ hγ ⟨tw.gen (β i), gen_mem_hullOfTuple hT tw β i⟩ : C) =
      tw.gen (γ i) := by
  have h0 (ρ : Fin n → {ξ : Ordinal.{0} // ξ < θ}) : skEval hT tw (Term.var (Fin.natAdd 0 i))
      (Fin.append (tw.baseEmb ∘ (Fin.elim0 : Fin 0 → M₀)) (tw.gen ∘ ρ)) = tw.gen (ρ i) :=
    (skEval_var hT tw _ _).trans (Fin.append_right _ _ _)
  exact (mapHull_eval hT tw hβ hγ Fin.elim0 (Term.var (Fin.natAdd 0 i))
    ⟨tw.gen (β i), gen_mem_hullOfTuple hT tw β i⟩ (h0 β)).trans (h0 γ)

/-- Any `L`-isomorphism `hullOfTuple hT tw β ≃[L] hullOfTuple hT tw γ` fixing `tw.baseEmb(M₀)` and
mapping `tw.gen (β i) ↦ tw.gen (γ i)` equals `claimA_hullEquiv`. -/
theorem claimA_hullEquiv_unique [Nonempty M₀]
    {θ : Ordinal.{0}} {C : Type w'} [L.Structure C] (tw : ShelahTower T ltF M₀ θ C)
    {n : ℕ} {β γ : Fin n → {ξ : Ordinal.{0} // ξ < θ}}
    (hβ : StrictMono fun i ↦ (β i).1) (hγ : StrictMono fun i ↦ (γ i).1)
    (e : hullOfTuple hT tw β ≃[L] hullOfTuple hT tw γ)
    (he_base : ∀ x : M₀, (e ⟨tw.baseEmb x, base_mem_hullOfTuple hT tw β x⟩ : C) = tw.baseEmb x)
    (he_gen : ∀ i : Fin n, (e ⟨tw.gen (β i), gen_mem_hullOfTuple hT tw β i⟩ : C) = tw.gen (γ i)) :
    e = claimA_hullEquiv hT tw hβ hγ := by
  let _ := tw.nonempty; let _ := tw.models; ext z
  obtain ⟨m, u, t, htz⟩ := (mem_hullOfTuple_iff hT tw β z.1).mp z.2
  let xs : Fin (m + n) → hullOfTuple hT tw β := Fin.addCases
    (fun i ↦ ⟨tw.baseEmb (u i), base_mem_hullOfTuple hT tw β (u i)⟩)
    (fun i ↦ ⟨tw.gen (β i), gen_mem_hullOfTuple hT tw β i⟩)
  have hsubβ : (hullOfTuple hT tw β).subtype ∘ xs = Fin.append (tw.baseEmb ∘ u) (tw.gen ∘ β) :=
    funext (Fin.addCases (fun i ↦ by simp [xs, Fin.append_left])
      fun i ↦ by simp [xs, Fin.append_right])
  have hsubγ : (hullOfTuple hT tw γ).subtype ∘ (e ∘ xs) =
      Fin.append (tw.baseEmb ∘ u) (tw.gen ∘ γ) :=
    funext (Fin.addCases (fun i ↦ by simpa [xs, Fin.append_left] using he_base (u i))
      fun i ↦ by simpa [xs, Fin.append_right] using he_gen i)
  have hgrC := (realize_graph_skEval hT tw t _ z.1).mpr htz
  rw [← hsubβ, show z.1 = (hullOfTuple hT tw β).subtype z from rfl, ← Fin.comp_snoc,
    ← empty_elim_eq ((hullOfTuple hT tw β).subtype ∘ Empty.elim),
    (hullOfTuple hT tw β).subtype.map_boundedFormula] at hgrC
  have hgre := (StrongHomClass.realize_boundedFormula e (skolemTermGraphFormula ltF t)
    (v := Empty.elim) (xs := Fin.snoc xs z)).mpr hgrC
  rw [empty_elim_eq (e ∘ Empty.elim), Fin.comp_snoc,
    ← (hullOfTuple hT tw γ).subtype.map_boundedFormula,
    empty_elim_eq ((hullOfTuple hT tw γ).subtype ∘ Empty.elim), Fin.comp_snoc, hsubγ] at hgre
  exact (((realize_graph_skEval hT tw t _ _).mp hgre).symm).trans
    (mapHull_eval hT tw hβ hγ u t z htz).symm

/-- Coherent extension compatibility of Skolem-hull isomorphisms: if `β = β' ∘ ι` and `γ = γ' ∘ ι`,
then `claimA_hullEquiv hβ' hγ'` extends `claimA_hullEquiv hβ hγ`. -/
theorem claimA_hullEquiv_le [Nonempty M₀]
    {θ : Ordinal.{0}} {C : Type w'} [L.Structure C] (tw : ShelahTower T ltF M₀ θ C)
    {n n' : ℕ} {β γ : Fin n → {ξ : Ordinal.{0} // ξ < θ}}
    {β' γ' : Fin n' → {ξ : Ordinal.{0} // ξ < θ}}
    (hβ : StrictMono fun i ↦ (β i).1) (hγ : StrictMono fun i ↦ (γ i).1)
    (hβ' : StrictMono fun i ↦ (β' i).1) (hγ' : StrictMono fun i ↦ (γ' i).1)
    (ι : Fin n → Fin n') (hιβ : β' ∘ ι = β) (hιγ : γ' ∘ ι = γ) :
    (hullOfTuple hT tw β : Set C) ⊆ (hullOfTuple hT tw β' : Set C) ∧
    (hullOfTuple hT tw γ : Set C) ⊆ (hullOfTuple hT tw γ' : Set C) ∧
    ∀ (x : hullOfTuple hT tw β) (hx' : (x : C) ∈ hullOfTuple hT tw β'),
      (claimA_hullEquiv hT tw hβ' hγ' ⟨x.1, hx'⟩ : C) =
        (claimA_hullEquiv hT tw hβ hγ x : C) := by
  let _ := tw.nonempty; let _ := tw.models; have ⟨hordC, ha1C, _, _⟩ := hT.realize_axioms C
  have hsub {ρ : Fin n → {ξ : Ordinal.{0} // ξ < θ}} {ρ' : Fin n' → {ξ : Ordinal.{0} // ξ < θ}}
      (hι : ρ' ∘ ι = ρ) : (hullOfTuple hT tw ρ : Set C) ⊆ (hullOfTuple hT tw ρ' : Set C) :=
    skolemHull_mono ltF hordC ha1C fun _ hz ↦ hz.elim Or.inl fun ⟨i, hi⟩ ↦
      Or.inr ⟨ι i, by simpa [← hι] using hi⟩
  refine ⟨hsub hιβ, hsub hιγ, fun x hx' ↦ ?_⟩
  obtain ⟨m, u, t, htz⟩ := (mem_hullOfTuple_iff hT tw β x.1).mp x.2
  let f : Fin (m + n) → Fin (m + n') := Fin.addCases (Fin.castAdd n') (fun i ↦ Fin.natAdd m (ι i))
  have hcomp (ρ : Fin n → {ξ : Ordinal.{0} // ξ < θ}) (ρ' : Fin n' → {ξ : Ordinal.{0} // ξ < θ})
      (hι : ρ' ∘ ι = ρ) : Fin.append (tw.baseEmb ∘ u) (tw.gen ∘ ρ') ∘ f =
        Fin.append (tw.baseEmb ∘ u) (tw.gen ∘ ρ) :=
    funext (Fin.addCases (fun i ↦ by simp [f, Fin.append_left])
      fun i ↦ by simp [f, Fin.append_right, ← hι])
  have htz' : skEval hT tw (t.relabel f) (Fin.append (tw.baseEmb ∘ u) (tw.gen ∘ β')) = x.1 := by
    rw [skEval_relabel, hcomp β β' hιβ]; exact htz
  change (mapHull hT tw (γ := γ') ⟨x.1, hx'⟩ : C) = (mapHull hT tw (γ := γ) x : C)
  rw [mapHull_eval hT tw hβ' hγ' u (t.relabel f) ⟨x.1, hx'⟩ htz',
    mapHull_eval hT tw hβ hγ u t x htz, skEval_relabel, hcomp γ γ' hιγ]

section
variable {θ : Ordinal.{0}} {C : Type w'} [L.Structure C] (tw : ShelahTower T ltF M₀ θ C)

private lemma mem_towerSub_exists_finset {η : Ordinal.{0}} (hη : η ≤ θ) {x : C}
    (hx : x ∈ towerSub hT tw η) :
    ∃ s : Finset η.ToType,
      let _ := tw.nonempty; let _ := tw.models; let h := hT.realize_axioms C
      x ∈ skolemHull ltF C h.1 h.2.1 (Set.range tw.baseEmb ∪
        ((fun a : η.ToType ↦ tw.gen ⟨(a : Ordinal), a.toOrd.2.trans_le hη⟩) ''
          (s : Set η.ToType))) := by
  classical
  let _ := tw.nonempty; let _ := tw.models; have ⟨hordC, ha1C, _, _⟩ := hT.realize_axioms C
  obtain ⟨k, t, v, hv, rfl⟩ := (mem_skolemHull_iff_exists_term ltF hordC ha1C _ x).mp hx
  let pick (i : Fin k) : Finset η.ToType := if h : v i ∈ Set.range tw.baseEmb then ∅
    else {Ordinal.ToType.mk ⟨((hv i).resolve_left h).choose.1,
      ((hv i).resolve_left h).choose_spec.1⟩}
  refine ⟨Finset.univ.biUnion pick,
    (mem_skolemHull_iff_exists_term ltF hordC ha1C _ _).mpr ⟨k, t, v, fun i ↦ ?_, rfl⟩⟩
  by_cases h : v i ∈ Set.range tw.baseEmb
  · exact Or.inl h
  · let q := ((hv i).resolve_left h).choose; let hq := ((hv i).resolve_left h).choose_spec
    let a₀ : η.ToType := Ordinal.ToType.mk ⟨q.1, hq.1⟩
    refine Or.inr ⟨a₀, Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, by
      dsimp only [pick]; simp only [h, ↓reduceDIte]; exact Finset.mem_singleton_self _⟩), ?_⟩
    change tw.gen ⟨(a₀ : Ordinal), a₀.toOrd.2.trans_le hη⟩ = v i
    rw [show (⟨(a₀ : Ordinal), a₀.toOrd.2.trans_le hη⟩ : {ξ : Ordinal.{0} // ξ < θ}) = q from
      Subtype.ext (by change (Ordinal.ToType.mk.symm (Ordinal.ToType.mk _)).1 = _
                      rw [OrderIso.symm_apply_apply])]
    exact hq.2
private lemma iso_realize_iff {α : Ordinal.{0}} (π : towerSub hT tw α ≃[L] towerSub hT tw θ)
    {m : ℕ} (φ : L.BoundedFormula Empty m) (xs : Fin m → towerSub hT tw α) :
    φ.Realize Empty.elim (fun i ↦ (π (xs i) : C)) ↔
      φ.Realize Empty.elim (Subtype.val ∘ xs) := by
  have h1 := (towerSub_realize_iff hT tw φ (π ∘ xs)).symm
  have h2 := StrongHomClass.realize_boundedFormula π φ (v := Empty.elim) (xs := xs)
  rw [empty_elim_eq (π ∘ Empty.elim)] at h2
  exact h1.trans (h2.trans (towerSub_realize_iff hT tw φ xs))
private lemma iso_lt_iff {α : Ordinal.{0}} (π : towerSub hT tw α ≃[L] towerSub hT tw θ)
    (a b : towerSub hT tw α) :
    ltOfFormula ltF C (π a : C) (π b : C) ↔ ltOfFormula ltF C a.1 b.1 := by
  simpa only [ltOfFormula_iff, comp_pair, show (fun i : Fin 2 ↦ (π (![a, b] i) : C)) =
    ![↑(π a), ↑(π b)] from funext fun i ↦ by fin_cases i <;> rfl] using
    iso_realize_iff hT tw π ltF ![a, b]
private lemma exists_towerSub_base_image_bound {α : Ordinal.{0}} (hα : 0 < α) (hαθ : α ≤ θ)
    (hθ_lim : Order.IsSuccLimit θ) (π : towerSub hT tw α ≃[L] towerSub hT tw θ) :
    ∃ ξ < θ, ∀ y : C, ∀ hy0 : y ∈ towerSub hT tw 0,
      (π ⟨y, towerSub_mono hT tw hα.le hy0⟩ : C) ∈ towerSub hT tw ξ := by
  let _ := tw.nonempty; let _ := tw.models
  let c₀ : towerSub hT tw α := ⟨tw.gen ⟨0, hα.trans_le hαθ⟩, gen_mem_towerSub hT tw hα⟩
  have hb_mem : (π c₀ : C) ∈ (towerSub hT tw θ : Set C) := (π c₀).2
  rw [towerSub_limit hT tw hθ_lim] at hb_mem; obtain ⟨ξ, hξ⟩ := Set.mem_iUnion.mp hb_mem
  exact ⟨ξ.1, ξ.2, fun y hy0 ↦ towerSub_isEndExtension hT tw ξ.2.le
    (π ⟨y, towerSub_mono hT tw hα.le hy0⟩).2 hξ
    ((iso_lt_iff hT tw π ⟨y, towerSub_mono hT tw hα.le hy0⟩ c₀).mpr
      (c_gt_towerSub hT tw (hα.trans_le hαθ) y hy0))⟩
private lemma towerSub_iso_induction {α : Ordinal.{0}} (hαθ : α ≤ θ)
    (hadd : ∀ ξ < θ, ξ + α < θ) (π : towerSub hT tw α ≃[L] towerSub hT tw θ)
    {ξ : Ordinal.{0}} (hξ : ξ < θ) (h0 : ∀ y : C, ∀ hy0 : y ∈ towerSub hT tw 0,
      (π ⟨y, towerSub_mono hT tw zero_le hy0⟩ : C) ∈ towerSub hT tw ξ)
    {η : Ordinal.{0}} (hη : η ≤ α) : ∀ y : C, ∀ hy : y ∈ towerSub hT tw η,
      (π ⟨y, towerSub_mono hT tw hη hy⟩ : C) ∈ towerSub hT tw (ξ + η) := by
  classical
  let _ := tw.nonempty; let _ := tw.models; have ⟨hordC, _, _, _⟩ := hT.realize_axioms C
  have hstoC := (realize_strictLinearOrderSent ltF).mp hordC
  induction η using Ordinal.limitRecOn with
  | zero => simpa only [add_zero] using h0
  | limit μ hμ ih =>
    intro y hy; have hy' : y ∈ (towerSub hT tw μ : Set C) := hy
    rw [towerSub_limit hT tw hμ] at hy'; obtain ⟨γ, hγy⟩ := Set.mem_iUnion.mp hy'
    exact towerSub_mono hT tw (add_le_add_right γ.2.le ξ) (ih γ.1 γ.2 (γ.2.le.trans hη) y hγy)
  | add_one ζ ih =>
    have hζα : ζ < α := (lt_add_one ζ).trans_le hη
    have hξζθ : ξ + ζ < θ := (add_lt_add_right hζα ξ).trans (hadd ξ hξ)
    have hN₂θ : ξ + ζ + 1 ≤ θ :=
      (add_assoc ξ ζ 1 ▸ (add_le_add_right hη ξ).trans_lt (hadd ξ hξ)).le
    by_contra hnot; push Not at hnot; obtain ⟨y₀, hy₀, hy₀_not⟩ := hnot
    rw [← add_assoc] at hy₀_not
    let M₂ := towerSub hT tw (ζ + 1); let N₂ := towerSub hT tw (ξ + ζ + 1)
    let toA (x : M₂) : towerSub hT tw α := ⟨x.1, towerSub_mono hT tw hη x.2⟩
    let y₀A : towerSub hT tw α := toA ⟨y₀, hy₀⟩
    have hπ_symm (w : towerSub hT tw θ) : (π (π.symm w) : C) = w.1 :=
      congrArg (fun u : towerSub hT tw θ ↦ (u : C)) (π.apply_symm_apply w)
    have hlt_y₀ (z : towerSub hT tw α) (hzN : (π z : C) ∈ N₂) : ltOfFormula ltF C z.1 y₀ := by
      by_contra hny; by_cases hyz : ltOfFormula ltF C y₀ z.1
      · exact hy₀_not (towerSub_isEndExtension hT tw hN₂θ (π y₀A).2 hzN
          ((iso_lt_iff hT tw π y₀A z).mpr hyz))
      · obtain rfl := (hstoC.trichotomous z.1 y₀ hny hyz).symm; exact hy₀_not hzN
    let S_sub : L.Substructure M₂ :=
      { carrier := {y : M₂ | (π (toA y) : C) ∈ N₂}
        fun_mem := fun {k} f xs hxs ↦ by
          change (π (toA (Structure.funMap f xs)) : C) ∈ N₂
          rw [show toA (Structure.funMap f xs) = Structure.funMap f (toA ∘ xs) from
            Subtype.ext rfl, π.map_fun]
          exact (N₂ : L.Substructure C).fun_mem f (fun i ↦ (π (toA (xs i)) : C)) hxs }
    let S : L.ElementarySubstructure M₂ := S_sub.toElementarySubstructure fun m φ xs a hφa ↦ by
      let xsA : Fin m → towerSub hT tw α := fun i ↦ toA (xs i).1
      have hxsA : Subtype.val ∘ Fin.snoc xsA (toA a) =
          Subtype.val ∘ Fin.snoc (Subtype.val ∘ xs) a := by
        ext i; rw [Fin.comp_snoc, Fin.comp_snoc]; cases i using Fin.lastCases <;> simp [xsA, toA]
      have hφA : φ.Realize Empty.elim (Fin.snoc xsA (toA a)) :=
        (towerSub_realize_iff hT tw φ _).mpr (hxsA ▸ (towerSub_realize_iff hT tw φ _).mp
          (empty_elim_eq (default : Empty → M₂) ▸ hφa))
      let xsN₂ : Fin m → N₂ := fun i ↦ ⟨(π (xsA i) : C), (xs i).2⟩
      obtain ⟨bN₂, hbN₂⟩ := BoundedFormula.realize_ex.mp <|
        (towerSub_realize_iff hT tw φ.ex xsN₂).mpr ((iso_realize_iff hT tw π φ.ex xsA).mpr
          ((towerSub_realize_iff hT tw φ.ex xsA).mp (BoundedFormula.realize_ex.mpr ⟨toA a, hφA⟩)))
      let bA : towerSub hT tw α := π.symm ⟨bN₂.1, towerSub_mono hT tw hN₂θ bN₂.2⟩
      have hπb : (π bA : C) = bN₂.1 := hπ_symm _
      have hb_in_N₂ : (π bA : C) ∈ N₂ := hπb ▸ bN₂.2
      have hbC := (towerSub_realize_iff hT tw φ (Fin.snoc xsN₂ bN₂)).mp hbN₂
      have harg_eq : (fun i ↦ (π (Fin.snoc (α := fun _ ↦ towerSub hT tw α) xsA bA i) : C)) =
          Subtype.val ∘ Fin.snoc xsN₂ bN₂ := by
        ext i; induction i using Fin.lastCases <;> simp [hπb, xsN₂]
      rw [← harg_eq, iso_realize_iff hT tw π φ (Fin.snoc xsA bA)] at hbC
      refine ⟨⟨⟨bA.1, towerSub_isEndExtension hT tw hη bA.2 hy₀ (hlt_y₀ bA hb_in_N₂)⟩, hb_in_N₂⟩,
        empty_elim_eq (default : Empty → M₂) ▸
          (towerSub_realize_iff hT tw φ (Fin.snoc (Subtype.val ∘ xs) _)).mpr ?_⟩
      dsimp only [xsA, bA, toA] at hbC ⊢; rw [Fin.comp_snoc] at hbC ⊢; exact hbC
    let wA : towerSub hT tw α := π.symm ⟨tw.gen ⟨ξ + ζ, hξζθ⟩, towerSub_mono hT tw hN₂θ
      (gen_mem_towerSub hT tw (lt_add_one (ξ + ζ)))⟩
    have hπw : (π wA : C) = tw.gen ⟨ξ + ζ, hξζθ⟩ := hπ_symm _
    have hw_in_N₂ : (π wA : C) ∈ N₂ := hπw.symm ▸ gen_mem_towerSub hT tw (lt_add_one (ξ + ζ))
    have hMS : Set.range (towerSub_inclusion hT tw (lt_add_one ζ).le) ⊂ (S : Set M₂) := by
      refine Set.ssubset_iff_exists.mpr ⟨Set.range_subset_iff.mpr fun z ↦ towerSub_mono hT tw
          (lt_add_one (ξ + ζ)).le (ih hζα.le z.1 z.2),
        ⟨⟨wA.1, towerSub_isEndExtension hT tw hη wA.2 hy₀ (hlt_y₀ wA hw_in_N₂)⟩, hw_in_N₂, ?_⟩⟩
      rintro ⟨z, hz⟩
      have hpeq : (π ⟨z.1, towerSub_mono hT tw hζα.le z.2⟩ : C) = tw.gen ⟨ξ + ζ, hξζθ⟩ := by
        rw [← hπw, show (⟨z.1, towerSub_mono hT tw hζα.le z.2⟩ : towerSub hT tw α) = wA from
          Subtype.ext (congrArg (fun u : M₂ ↦ u.1) hz)]
      exact hstoC.irrefl _ (c_gt_towerSub hT tw hξζθ _ (hpeq ▸ ih hζα.le z.1 z.2))
    have hy₀S : (⟨y₀, hy₀⟩ : M₂) ∈ (S : Set M₂) :=
      (towerSub_almost_minimal hT tw (hζα.trans_le hαθ) S hMS fun y hyS x hxy ↦
        towerSub_isEndExtension hT tw hN₂θ (π (toA x)).2 hyS ((iso_lt_iff hT tw π
          (toA x) (toA y)).mpr ((towerSub_lt_iff hT tw x y).mp hxy))).symm ▸ Set.mem_univ _
    exact hy₀_not hy₀S

end
end Claims

private lemma strictMono_sortFinset {α : Ordinal.{0}} (s : Finset α.ToType) :
    StrictMono (fun i : Fin s.card ↦ ((s.orderIsoOfFin rfl i : α.ToType) : Ordinal)) :=
  fun _ _ hij ↦ Ordinal.ToType.mk.symm.lt_iff_lt.mpr ((s.orderIsoOfFin rfl).strictMono hij)

/-- **Exact-rank highly equivalent non-isomorphic models of Shelah theories**: for any consistent
Shelah theory `T` in a countable language and any countable ordinal `δ < ω₁`, there exist
countable nonempty models `A, B ⊨ T` that are `L_{ω₁ω}`-equivalent up to quantifier rank `≤ δ`
(`InfEquivLe L ℕ δ A B`) yet non-isomorphic (`IsEmpty (A ≃[L] B)`). -/
theorem shelah_main_theorem {L : Language.{u, v}} [Countable L.Symbols]
    {T : L.Theory} {ltF : L.BoundedFormula Empty 2} (hT : IsShelahTheory T ltF)
    (δ : Ordinal.{0}) (hδ : δ < ω₁) :
    ∃ (A B : Type) (_ : L.Structure A) (_ : L.Structure B),
      Countable A ∧ Countable B ∧ Nonempty A ∧ Nonempty B ∧ A ⊨ T ∧ B ⊨ T ∧
      InfEquivLe L ℕ δ A B ∧ IsEmpty (A ≃[L] B) := by
  classical
  obtain ⟨M₀, instM₀, hcM₀, hneM₀, hmodM₀⟩ := hT.exists_countable_model
  have hγ : ω * δ < ω₁ := Ordinal.isPrincipal_mul_omega 1 Ordinal.omega0_lt_omega_one hδ
  obtain ⟨α, _, hαω_ω₁, hα_pos, _, hadd, -, hbf, -, -⟩ :=
    Ordinal.exists_countable_isSuccLimit_bfEquiv_mul_omega0 hγ
  have hα_le : α ≤ α * ω :=
    (mul_one α).symm.le.trans (mul_le_mul_right Ordinal.one_lt_omega0.le α)
  have hθ_lim : Order.IsSuccLimit (α * ω) :=
    Ordinal.isSuccLimit_mul_right hα_pos Ordinal.isSuccLimit_omega0
  obtain ⟨C, _, _, ⟨tw⟩⟩ := exists_shelahTower hT M₀ (α * ω) hαω_ω₁
  let _ := tw.nonempty; let _ := tw.models; have ⟨hordC, ha1C, _, _⟩ := hT.realize_axioms C
  let A := towerSub hT tw α; let B := towerSub hT tw (α * ω)
  let _ := strictOrderStructure α.ToType; let _ := strictOrderStructure (α * ω).ToType
  obtain ⟨P, hP⟩ := FirstOrder.Language.exists_isFiniteBackAndForthSeq_of_bfEquiv hbf
  let F := FinitePartialIso Language.strictOrder α.ToType (α * ω).ToType
  let ord (p : F) := p.dom_finite.toFinset.orderIsoOfFin rfl
  let domPt (p : F) (i : Fin p.dom_finite.toFinset.card) : p.dom :=
    ⟨(ord p i : α.ToType), p.dom_finite.mem_toFinset.mp (ord p i).2⟩
  let βp (p : F) : Fin p.dom_finite.toFinset.card → {ξ : Ordinal.{0} // ξ < α * ω} := fun i ↦
    ⟨((ord p i : α.ToType) : Ordinal), (ord p i : α.ToType).toOrd.2.trans_le hα_le⟩
  let hβp (p : F) : StrictMono fun i ↦ (βp p i).1 := strictMono_sortFinset _
  let γp (p : F) : Fin p.dom_finite.toFinset.card → {ξ : Ordinal.{0} // ξ < α * ω} := fun i ↦
    let y : (α * ω).ToType := p.toEquiv (domPt p i); ⟨(y : Ordinal), y.toOrd.2⟩
  have hγp (p : F) : StrictMono fun i ↦ (γp p i).1 := fun i j hij ↦ by
    have hrel := p.map_rel (ltSymb : Language.strictOrder.Relations 2) ![domPt p i, domPt p j]
      ![(Term.var 0 : Language.strictOrder.Term (Fin 2)), Term.var 1]
    simp only [relMap_ltSymb, Term.realize_var, Matrix.cons_val_zero, Matrix.cons_val_one] at hrel
    exact Ordinal.ToType.mk.symm.lt_iff_lt.mpr (hrel.mp ((ord p).strictMono hij))
  have hβ_sub (p : F) : (hullOfTuple hT tw (βp p) : Set C) ⊆ (A : Set C) :=
    skolemHull_mono ltF hordC ha1C fun _ hz ↦ hz.elim Or.inl fun ⟨i, hi⟩ ↦
      Or.inr ⟨βp p i, (ord p i : α.ToType).toOrd.2, hi⟩
  have hγ_sub (p : F) : (hullOfTuple hT tw (γp p) : Set C) ⊆ (B : Set C) :=
    skolemHull_mono ltF hordC ha1C fun _ hz ↦ hz.elim Or.inl fun ⟨i, hi⟩ ↦
      Or.inr ⟨γp p i, (γp p i).2, hi⟩
  let toPE (p : F) : A ≃ₚ[L] B :=
    let eA := claimA_hullEquiv hT tw (hβp p) (hγp p)
    { dom := { carrier := {a : A | a.1 ∈ hullOfTuple hT tw (βp p)}, fun_mem := fun f xs hxs ↦
        (hullOfTuple hT tw (βp p) : L.Substructure C).fun_mem f (fun i ↦ (xs i).1) hxs }
      cod := { carrier := {b : B | b.1 ∈ hullOfTuple hT tw (γp p)}, fun_mem := fun f xs hxs ↦
        (hullOfTuple hT tw (γp p) : L.Substructure C).fun_mem f (fun i ↦ (xs i).1) hxs }
      toEquiv :=
        { toFun := fun a ↦ ⟨⟨(eA ⟨a.1.1, a.2⟩ : C), hγ_sub p (eA ⟨a.1.1, a.2⟩).2⟩,
            (eA ⟨a.1.1, a.2⟩).2⟩
          invFun := fun b ↦ ⟨⟨(eA.symm ⟨b.1.1, b.2⟩ : C), hβ_sub p (eA.symm ⟨b.1.1, b.2⟩).2⟩,
            (eA.symm ⟨b.1.1, b.2⟩).2⟩
          left_inv := fun a ↦ Subtype.ext (Subtype.ext (by
            dsimp only; exact congrArg Subtype.val (eA.symm_apply_apply ⟨a.1.1, a.2⟩)))
          right_inv := fun b ↦ Subtype.ext (Subtype.ext (by
            dsimp only; exact congrArg Subtype.val (eA.apply_symm_apply ⟨b.1.1, b.2⟩)))
          map_fun' := fun f xs ↦ Subtype.ext (Subtype.ext (by
            dsimp only; exact congrArg Subtype.val
              (eA.map_fun f fun i ↦ ⟨(xs i).1.1, (xs i).2⟩)))
          map_rel' := fun R xs ↦ eA.map_rel' R (fun i ↦ ⟨(xs i).1.1, (xs i).2⟩) } }
  have toPE_le {p p' : F} (hpp' : p ≤ p') : toPE p ≤ toPE p' := by
    let ι (i : Fin p.dom_finite.toFinset.card) : Fin p'.dom_finite.toFinset.card :=
      (ord p').symm ⟨(ord p i : α.ToType),
        p'.dom_finite.mem_toFinset.mpr (FinitePartialIso.dom_le_dom hpp' (domPt p i).2)⟩
    have hιx (i) : ((ord p' (ι i) : α.ToType)) = (ord p i : α.ToType) :=
      congrArg Subtype.val ((ord p').apply_symm_apply _)
    have hιβ : βp p' ∘ ι = βp p :=
      funext fun i ↦ Subtype.ext (congrArg (fun x : α.ToType ↦ (x : Ordinal)) (hιx i))
    have hιγ : γp p' ∘ ι = γp p := funext fun i ↦ Subtype.ext <| by
      have hdom : domPt p' (ι i) =
          ⟨(domPt p i).1, FinitePartialIso.dom_le_dom hpp' (domPt p i).2⟩ := Subtype.ext (hιx i)
      exact congrArg (fun y : (α * ω).ToType ↦ (y : Ordinal))
        ((congrArg (fun x : p'.dom ↦ (p'.toEquiv x : (α * ω).ToType)) hdom).trans
          (FinitePartialIso.toEquiv_apply_of_le hpp' (domPt p i).2))
    obtain ⟨hsubβ, hsubγ, hcoh⟩ :=
      claimA_hullEquiv_le hT tw (hβp p) (hγp p) (hβp p') (hγp p') ι hιβ hιγ
    exact PartialEquiv.le_iff.mpr ⟨fun _ ha ↦ hsubβ ha, fun _ hb ↦ hsubγ hb, fun a ↦
      Subtype.ext (Subtype.ext (hcoh ⟨a.1.1, a.2⟩ (hsubβ a.2)).symm)⟩
  let I_seq : Ordinal.{0} → Set (A ≃ₚ[L] B) := fun ξ ↦ {f | ∃ p ∈ P (ω * ξ), f = toPE p}
  have hord_step (β : Ordinal.{0}) (k : ℕ) (hβ : β < δ) :
      ω * β + (k : Ordinal.{0}) ≤ ω * (β + 1) ∧ ω * (β + 1) ≤ ω * δ :=
    ⟨by rw [mul_add, mul_one]; exact add_le_add_right (Ordinal.natCast_lt_omega0 k).le (ω * β),
      mul_le_mul_right (Order.add_one_le_of_lt hβ) ω⟩
  have hI : IsBackAndForthSeq δ I_seq :=
    { nonempty := let ⟨p, hp⟩ := hP.nonempty; ⟨toPE p, p, hp, rfl⟩
      antitone := by
        rintro _ _ hβγ hγα _ ⟨p, hp, rfl⟩
        exact ⟨p, hP.antitone (mul_le_mul_right hβγ ω) (mul_le_mul_right hγα ω) hp, rfl⟩
      forth := by
        rintro β hβ _ ⟨p, hp, rfl⟩ a
        obtain ⟨s, hs⟩ := mem_towerSub_exists_finset hT tw hα_le a.2
        have ⟨hle_ord, hδ_ord⟩ := hord_step β s.card hβ
        obtain ⟨p', hp', hpp', hdom⟩ :=
          bfSeq_forth_finset hP s (hle_ord.trans hδ_ord) (hP.antitone hle_ord hδ_ord hp)
        refine ⟨toPE p', ⟨p', hp', rfl⟩, toPE_le hpp', skolemHull_mono ltF hordC ha1C ?_ hs⟩
        rintro _ (⟨m, rfl⟩ | ⟨x, hx, rfl⟩)
        · exact Or.inl ⟨m, rfl⟩
        · let i := (ord p').symm ⟨x, p'.dom_finite.mem_toFinset.mpr (hdom hx)⟩
          have hx_eq : (ord p' i : α.ToType) = x :=
            congrArg Subtype.val ((ord p').apply_symm_apply _)
          exact Or.inr ⟨i, by simp only [Function.comp_apply, βp, hx_eq]⟩
      back := by
        rintro β hβ _ ⟨p, hp, rfl⟩ b
        obtain ⟨s, hs⟩ := mem_towerSub_exists_finset hT tw le_rfl b.2
        have ⟨hle_ord, hδ_ord⟩ := hord_step β s.card hβ
        obtain ⟨p', hp', hpp', hcod⟩ :=
          bfSeq_back_finset hP s (hle_ord.trans hδ_ord) (hP.antitone hle_ord hδ_ord hp)
        refine ⟨toPE p', ⟨p', hp', rfl⟩, toPE_le hpp', skolemHull_mono ltF hordC ha1C ?_ hs⟩
        rintro _ (⟨m, rfl⟩ | ⟨y, hy, rfl⟩)
        · exact Or.inl ⟨m, rfl⟩
        · let x := p'.toEquiv.symm ⟨y, hcod hy⟩
          let i := (ord p').symm ⟨x.1, p'.dom_finite.mem_toFinset.mpr x.2⟩
          have hx_eq : (ord p' i : α.ToType) = x.1 :=
            congrArg Subtype.val ((ord p').apply_symm_apply _)
          have hSub : domPt p' i = x := Subtype.ext hx_eq
          exact Or.inr ⟨i, by dsimp only [Function.comp_apply, γp]; simp [hSub, x]⟩ }
  refine ⟨A, B, inferInstance, inferInstance, towerSub_countable hT hαω_ω₁ tw α,
    towerSub_countable hT hαω_ω₁ tw (α * ω),
    ⟨⟨tw.baseEmb (Classical.arbitrary M₀), base_mem_towerSub hT tw α _⟩⟩,
    ⟨⟨tw.baseEmb (Classical.arbitrary M₀), base_mem_towerSub hT tw (α * ω) _⟩⟩,
    (A.subtype.theory_model_iff T).mpr tw.models, (B.subtype.theory_model_iff T).mpr tw.models,
    fun φ hφ ↦ hI.realize_sentenceInf_iff_of_qrank_le φ hφ, ⟨fun π ↦ ?_⟩⟩
  obtain ⟨ξ, hξ, h0⟩ := exists_towerSub_base_image_bound hT tw hα_pos hα_le hθ_lim π
  have hξα : ξ + α < α * ω := hadd ξ hξ
  let c_top : B := ⟨tw.gen ⟨ξ + α, hξα⟩, gen_mem_towerSub hT tw hξα⟩
  have hmem := towerSub_iso_induction hT tw hα_le hadd π hξ h0 le_rfl
    (π.symm c_top).1 (π.symm c_top).2
  rw [congrArg (fun w : B ↦ (w : C)) (π.apply_symm_apply c_top)] at hmem
  exact ((realize_strictLinearOrderSent ltF).mp hordC).irrefl _ (c_gt_towerSub hT tw hξα _ hmem)

/-- **Strict-rank highly equivalent non-isomorphic models of Shelah theories**: for any consistent
Shelah theory `T` in a countable language and any countable ordinal `δ < ω₁`, there exist
countable nonempty models `A, B ⊨ T` satisfying `InfEquivLt L ℕ δ A B` and `IsEmpty (A ≃[L] B)`. -/
theorem shelah_main_theorem_strict {L : Language.{u, v}} [Countable L.Symbols]
    {T : L.Theory} {ltF : L.BoundedFormula Empty 2} (hT : IsShelahTheory T ltF)
    (δ : Ordinal.{0}) (hδ : δ < ω₁) :
    ∃ (A B : Type) (_ : L.Structure A) (_ : L.Structure B),
      Countable A ∧ Countable B ∧ Nonempty A ∧ Nonempty B ∧ A ⊨ T ∧ B ⊨ T ∧
      InfEquivLt L ℕ δ A B ∧ IsEmpty (A ≃[L] B) :=
  let ⟨A, B, instA, instB, hcA, hcB, hneA, hneB, hmodA, hmodB, heqv, hiso⟩ :=
    shelah_main_theorem hT δ hδ
  ⟨A, B, instA, instB, hcA, hcB, hneA, hneB, hmodA, hmodB, heqv.toInfEquivLt, hiso⟩

/-- The Scott heights of countable models of `FirstOrder.Arithmetic.peanoTheory` are unbounded
in `ω₁`. -/
theorem pa_scottHeight_unbounded (α : Ordinal.{0}) (hα : α < ω₁) :
    ∃ (A B : Type) (_ : Language.arithmetic.Structure A) (_ : Language.arithmetic.Structure B),
      Countable A ∧ Countable B ∧ Nonempty A ∧ Nonempty B ∧
      A ⊨ FirstOrder.Arithmetic.peanoTheory ∧ B ⊨ FirstOrder.Arithmetic.peanoTheory ∧
      InfEquivLe Language.arithmetic ℕ (α + ω) A B ∧
      IsEmpty (A ≃[Language.arithmetic] B) ∧
      α < scottHeightGeneral Language.arithmetic A ∧
      α < scottHeightGeneral Language.arithmetic B := by
  have hαω : α + ω < ω₁ := Ordinal.isPrincipal_add_omega 1 hα Ordinal.omega0_lt_omega_one
  obtain ⟨A, B, instA, instB, hcA, hcB, hneA, hneB, hmodA, hmodB, heqv, hiso⟩ :=
    shelah_main_theorem peanoTheory_isShelahTheory (α + ω) hαω
  have hiso' : IsEmpty (B ≃[Language.arithmetic] A) := ⟨fun e ↦ hiso.false e.symm⟩
  exact ⟨A, B, instA, instB, hcA, hcB, hneA, hneB, hmodA, hmodB, heqv, hiso,
    lt_scottHeightGeneral_of_infEquivLt_add_omega hiso heqv.toInfEquivLt,
    lt_scottHeightGeneral_of_infEquivLt_add_omega hiso' heqv.symm.toInfEquivLt⟩

end ClaimsAndMainTheorem

end Papers.arxiv_2208_13052
