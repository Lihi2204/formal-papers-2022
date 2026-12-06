module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Laura Ciobanu, Albert Garreta, "Group
   equations with abelian predicates", arXiv:2204.13946 (v1), https://arxiv.org/abs/2204.13946.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_13946.RAAGDiagSubgroup
public import PaperLib.GroupTheory.Equations.DirectProducts

/-!
# Undecidability of `DP(A(Γ), ab)` for Non-Abelian Right-Angled Artin Groups

Formalizes Theorem A (`\label{thm:DP_RAAGS}`) of Ciobanu--Garreta (`arxiv:2204.13946`, Section 6):
for every finite graph `Γ` whose Right-Angled Artin Group `Γ.RightAngledArtinGroup` is
non-abelian, `DP(A(Γ), ab)` is undecidable.

## Main declarations

- `CiobanuGarreta.RAAGs.not_isDecidableDPAb_of_two_weakModules` (`\label{thm:DP_RAAGS}`, two
  non-adjacent weak modules case).
- `CiobanuGarreta.RAAGs.not_isDecidableDPAb_of_noncommutative_raag` (`\label{thm:DP_RAAGS}`,
  general non-abelian finite RAAG case).

## Source correspondence

- `main__1_.tex`:
  - `\label{thm:DP_RAAGS}`: `not_isDecidableDPAb_of_two_weakModules`,
    `not_isDecidableDPAb_of_noncommutative_raag`.

## Formalization notes

In `\label{thm:DP_RAAGS}`, the source passes from `A(Γ)` to `(G_d, ab_{G_d})` assuming
`G' ∩ G_d = G_d'`, which fails on `Γ₂` (`gamma2_diagSubgroup_commutator_witness` in
`RAAGDiagSubgroup.lean`). We bypass that step via `not_isDecidableDP_of_technical_subgroup`,
interpreting `(ℤ, [])` directly inside `(A(Γ), P, abelianPredSpec A(Γ))` with domain `G_d`.
Furthermore, in Case (ii) of `\label{thm:DP_RAAGS}`, vertices in `supp((h₁ b)^{h_b}) \ S₁` need
not form a clique; the proof below only uses that each `s ∈ S₁` is isolated in
`Γᶜ[supp((h₁ b)^{h_b})]`.
-/

@[expose] public section

namespace Papers.arxiv_2204_13946.RAAGs

open SimpleGraph.RightAngledArtinGroup
open Papers.arxiv_2204_13946 Papers.arxiv_2204_13946.Technical

/-! ### 1. Proof of Theorem A (`\label{thm:DP_RAAGS}`) -/

section TheoremA

private lemma isPEDefinableIn_commutator_const {V ι : Type*} {Γ : SimpleGraph V}
    (P : Group.Generators Γ.RightAngledArtinGroup ι)
    (h₁ : Γ.RightAngledArtinGroup) :
    Set.IsPEDefinableIn P (abelianPredSpec Γ.RightAngledArtinGroup) 2
      {a : Fin 2 → Γ.RightAngledArtinGroup | Commute (a 1) (h₁ * a 0)} := by
  obtain ⟨w, hw⟩ := P.lift_surjective h₁
  let wg : GroupEqWord ι := FreeGroup.map Sum.inl w
  have hwg : ∀ σ : ℕ → Γ.RightAngledArtinGroup, GroupEqWord.eval P σ wg = h₁ := fun σ ↦ by
    rw [← hw]
    change ((FreeGroup.lift (Sum.elim P.val σ)).comp (FreeGroup.map Sum.inl)) w = P.lift w
    congr 1; ext a; simp [FreeGroup.map.of]
  let lhs : GroupEqWord ι := FreeGroup.of (.inr 1) * (wg * FreeGroup.of (.inr 0))
  let rhs : GroupEqWord ι := (wg * FreeGroup.of (.inr 0)) * FreeGroup.of (.inr 1)
  refine ⟨[⟨[lhs * rhs⁻¹], []⟩], fun a ↦ ?_⟩
  simp only [Set.mem_ofPred_eq, GroupEqFormula.satisfies_def, List.mem_singleton, exists_eq_left,
    GroupEqClause.satisfies_def, forall_eq, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true, lhs, rhs, GroupEqWord.eval_mul, GroupEqWord.eval_inv, GroupEqWord.eval_of_inr, hwg]
  constructor
  · intro h
    refine ⟨fun i ↦ a ⟨min i 1, by omega⟩, fun i ↦ by fin_cases i <;> rfl, ?_⟩
    change a 1 * (h₁ * a 0) * ((h₁ * a 0) * a 1)⁻¹ = 1
    rw [h.eq, mul_inv_cancel]
  · rintro ⟨σ, hσ, hEq⟩
    have h0 : σ 0 = a 0 := hσ 0
    have h1 : σ 1 = a 1 := hσ 1
    rw [h0, h1] at hEq
    exact eq_of_mul_inv_eq_one hEq

private lemma cond2_formula_of_two_weakModules {V ι : Type*} [Finite V] [Primcodable ι]
    {Γ : SimpleGraph V} (P : Group.Generators Γ.RightAngledArtinGroup ι)
    {S₁ S₂ : Set V} (hS₁ : IsWeakModule Γ S₁) (hS₂ : IsWeakModule Γ S₂) (hne : S₁ ≠ S₂)
    (hno : ∀ u ∈ S₁, ∀ v ∈ S₂, ¬ Γ.Adj u v) {v₁ v₂ : V} (hv₁ : v₁ ∈ S₁) (hv₂ : v₂ ∈ S₂) :
    let G := Γ.RightAngledArtinGroup
    let H := diagSubgroup Γ S₁ S₂
    let h₁ := diagGen Γ S₁ hS₁.isClique
    ∃ Φ : GroupEqFormula ι, ∀ g x : G,
      (∃ σ : ℕ → G, σ 0 = g ∧ σ 1 = x ∧ Φ.Satisfies P (abelianPredSpec G) σ) ↔
        ∃ x₁ x₂ : G, x = x₁ * x₂ ∧ x₁ ∈ H ∧ x₂ ∈ KDiag Γ S₁ S₂ ∧ Commute x₁ (h₁ * g) := by
  intro G H h₁
  let R := abelianPredSpec G
  have hMul : Set.IsPEDefinableIn P R 3 {a : Fin 3 → G | a 0 * a 1 = a 2} := by
    refine ⟨[⟨[FreeGroup.of (.inr 0) * FreeGroup.of (.inr 1) * (FreeGroup.of (.inr 2))⁻¹], []⟩],
      fun a ↦ ?_⟩
    simp only [GroupEqFormula.satisfies_def, List.mem_singleton, exists_eq_left,
      GroupEqClause.satisfies_def, forall_eq, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
      and_true, GroupEqWord.eval_mul, GroupEqWord.eval_inv, GroupEqWord.eval_of_inr]
    constructor
    · intro h
      refine ⟨fun i ↦ a ⟨min i 2, by omega⟩, fun i ↦ by fin_cases i <;> rfl, ?_⟩
      change a 0 * a 1 * (a 2)⁻¹ = 1
      rw [show a 0 * a 1 = a 2 from h, mul_inv_cancel]
    · rintro ⟨σ, hσ, hEq⟩
      have h0 : σ 0 = a 0 := hσ 0
      have h1 : σ 1 = a 1 := hσ 1
      have h2 : σ 2 = a 2 := hσ 2
      rw [h0, h1, h2] at hEq
      exact eq_of_mul_inv_eq_one hEq
  have hOne : Set.IsPEDefinableIn P R 1 {a : Fin 1 → G | a 0 = 1} := by
    refine ⟨[⟨[FreeGroup.of (.inr 0)], []⟩], fun a ↦ ?_⟩
    simp only [GroupEqFormula.satisfies_def, List.mem_singleton, exists_eq_left,
      GroupEqClause.satisfies_def, forall_eq, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
      and_true, GroupEqWord.eval_of_inr]
    exact ⟨fun h ↦ ⟨fun _ ↦ a 0, fun i ↦ by fin_cases i; rfl, h⟩,
      fun ⟨σ, hσ, hEq⟩ ↦ (hσ 0).symm.trans hEq⟩
  obtain ⟨Φ_mul, hΦ_mul⟩ := hMul
  obtain ⟨Φ_one, hΦ_one⟩ := hOne
  obtain ⟨Φ_H, hΦ_H⟩ := isPEDefinableIn_diagSubgroup P hS₁ hS₂ hne hno
  obtain ⟨Φ_comm, hΦ_comm⟩ := isPEDefinableIn_commutator_const P h₁
  obtain ⟨Φ_R₁, hΦ_R₁⟩ := isPEDefinableIn_diagSubgroup_relElem_left P hS₁ hS₂ hne hno hv₁
  obtain ⟨Φ_R₂, hΦ_R₂⟩ := isPEDefinableIn_diagSubgroup_relElem_right P hS₁ hS₂ hne hno hv₂
  let conj : List (List ℕ × GroupEqFormula ι) :=
    [([2, 3, 1], Φ_mul), ([2], Φ_H), ([0, 2], Φ_comm), ([4], Φ_one),
      ([3, 4], Φ_R₁), ([3, 4], Φ_R₂)]
  have hdef : Set.IsPEDefinableIn P R 2 {a : Fin 2 → G |
      ∃ x₁ x₂ : G, a 1 = x₁ * x₂ ∧ x₁ ∈ H ∧ x₂ ∈ KDiag Γ S₁ S₂ ∧ Commute x₁ (h₁ * a 0)} := by
    refine isPEDefinableIn_exists_conjuncts P R 2 5 (by omega) conj ?_ fun a ↦ ?_
    · intro p hp u hu
      simp only [conj, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hu <;> omega
    · simp only [Set.mem_ofPred_eq, conj, conjSat_cons, conjSat_nil, and_true,
        conjSat_singleton_pred P R hΦ_mul [2, 3, 1] rfl,
        conjSat_singleton_pred P R hΦ_H [2] rfl,
        conjSat_singleton_pred P R hΦ_comm [0, 2] rfl,
        conjSat_singleton_pred P R hΦ_one [4] rfl,
        conjSat_singleton_pred P R hΦ_R₁ [3, 4] rfl,
        conjSat_singleton_pred P R hΦ_R₂ [3, 4] rfl]
      simp only [Fin.isValue, Fin.val_zero, Fin.val_one, List.getElem_cons_zero,
        List.getElem_cons_succ]
      constructor
      · rintro ⟨x₁, x₂, ha1, hx₁, hx₂, hcomm⟩
        have hx₂H : x₂ ∈ H := kDiag_le_diagSubgroup Γ S₁ S₂ hx₂
        have hx₂H' := (mem_diagSubgroup_iff Γ S₁ S₂ x₂).mp hx₂H
        have hx₂K := (mem_kDiag_iff Γ S₁ S₂ x₂).mp hx₂
        refine ⟨fun k ↦ match k with | 0 => a 0 | 1 => a 1 | 2 => x₁ | 3 => x₂ | _ => 1,
          fun i ↦ by fin_cases i <;> rfl,
          ha1.symm, hx₁, hcomm, rfl,
          ⟨hx₂H, H.one_mem, by simp [hx₂K v₁ (Or.inl hv₁)]⟩,
          ⟨hx₂H, H.one_mem, by simp [hx₂K v₂ (Or.inr hv₂)]⟩⟩
      · rintro ⟨σ, hσ, hmul, hx₁, hcomm, hone, ⟨hx₂H, -, hφ₁⟩, ⟨-, -, hφ₂⟩⟩
        have hx₂H' := (mem_diagSubgroup_iff Γ S₁ S₂ (σ 3)).mp hx₂H
        have hmul' : σ 2 * σ 3 = σ 1 := hmul
        have hone' : σ 4 = 1 := hone
        have h0 : σ 0 = a 0 := hσ 0
        have h1 : σ 1 = a 1 := hσ 1
        rw [h0] at hcomm
        rw [h1] at hmul'
        rw [hone', map_one] at hφ₁ hφ₂
        refine ⟨σ 2, σ 3, hmul'.symm, hx₁, ?_, hcomm⟩
        rw [mem_kDiag_iff]
        intro s hs
        rcases hs with hs₁ | hs₂
        · rw [hx₂H'.1 s hs₁ v₁ hv₁, hφ₁]
        · rw [hx₂H'.2 s hs₂ v₂ hv₂, hφ₂]
  obtain ⟨Φ, hΦ⟩ := hdef
  refine ⟨Φ, fun g x ↦ ?_⟩
  have h := hΦ ![g, x]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Fin.forall_fin_two] at h
  change (∃ σ, σ 0 = g ∧ σ 1 = x ∧ Φ.Satisfies P R σ) ↔
    ![g, x] ∈ {a : Fin 2 → G |
      ∃ x₁ x₂ : G, a 1 = x₁ * x₂ ∧ x₁ ∈ H ∧ x₂ ∈ KDiag Γ S₁ S₂ ∧ Commute x₁ (h₁ * a 0)}
  exact (exists_congr fun σ ↦ and_assoc).symm.trans h.symm

private lemma sup_normal_mem_iff {G : Type*} [Group G] (A B : Subgroup G) (hB : B.Normal)
    {x : G} : x ∈ A ⊔ B ↔ ∃ a ∈ A, ∃ b ∈ B, x = a * b := by
  let S : Subgroup G :=
    { carrier := {x | ∃ a ∈ A, ∃ b ∈ B, x = a * b}
      one_mem' := ⟨1, A.one_mem, 1, B.one_mem, (mul_one 1).symm⟩
      mul_mem' := by
        rintro _ _ ⟨a₁, ha₁, b₁, hb₁, rfl⟩ ⟨a₂, ha₂, b₂, hb₂, rfl⟩
        refine ⟨a₁ * a₂, A.mul_mem ha₁ ha₂, (a₂⁻¹ * b₁ * a₂) * b₂,
          B.mul_mem (by simpa [mul_assoc] using hB.conj_mem' b₁ hb₁ a₂) hb₂, ?_⟩
        group
      inv_mem' := by
        rintro _ ⟨a, ha, b, hb, rfl⟩
        refine ⟨a⁻¹, A.inv_mem ha, a * b⁻¹ * a⁻¹,
          hB.conj_mem b⁻¹ (B.inv_mem hb) a, ?_⟩
        group }
  have hle : A ⊔ B ≤ S := sup_le (fun a ha ↦ ⟨a, ha, 1, B.one_mem, (mul_one a).symm⟩)
    (fun b hb ↦ ⟨1, A.one_mem, b, hb, (one_mul b).symm⟩)
  constructor
  · intro hx
    exact hle hx
  · rintro ⟨a, ha, b, hb, rfl⟩
    exact Subgroup.mul_mem _ (Subgroup.mem_sup_left ha) (Subgroup.mem_sup_right hb)

private lemma zpow_mul_kDiag_mem {V : Type*} {Γ : SimpleGraph V} {S₁ S₂ : Set V}
    {a b : Γ.RightAngledArtinGroup} (hab : a⁻¹ * b ∈ KDiag Γ S₁ S₂) (t : ℤ) :
    a ^ (-t) * b ^ t ∈ KDiag Γ S₁ S₂ := by
  let K := KDiag Γ S₁ S₂
  have : K.Normal := kDiag_normal Γ S₁ S₂
  have hq : (QuotientGroup.mk a : Γ.RightAngledArtinGroup ⧸ K) = QuotientGroup.mk b :=
    QuotientGroup.eq.mpr hab
  have h1 : (QuotientGroup.mk (a ^ (-t) * b ^ t) : Γ.RightAngledArtinGroup ⧸ K) =
      QuotientGroup.mk 1 := by
    rw [QuotientGroup.mk_mul, QuotientGroup.mk_zpow, QuotientGroup.mk_zpow, hq, zpow_neg,
      inv_mul_cancel, QuotientGroup.mk_one]
  have hmem : (1 : Γ.RightAngledArtinGroup)⁻¹ * (a ^ (-t) * b ^ t) ∈ K :=
    QuotientGroup.eq.mp h1.symm
  rwa [inv_one, one_mul] at hmem

private lemma parabolicSubgroup_clique_ext {V : Type*} {Γ : SimpleGraph V}
    {S : Set V} (hS : Γ.IsClique S) {x y : Γ.RightAngledArtinGroup}
    (hx : x ∈ parabolicSubgroup Γ S) (hy : y ∈ parabolicSubgroup Γ S)
    (heq : ∀ v ∈ S, expSumHom Γ v x = expSumHom Γ v y) : x = y := by
  obtain ⟨u₁, hu₁⟩ := mem_parabolicSubgroup_def.mp hx
  obtain ⟨u₂, hu₂⟩ := mem_parabolicSubgroup_def.mp hy
  have hgen_comm : ∀ u v : S,
      Commute ((Γ.induce S).raagGen u) ((Γ.induce S).raagGen v) := by
    intro u v
    by_cases huv : u = v
    · subst huv; rfl
    · exact (Γ.induce S).commute_raagGen_of_adj (hS u.2 v.2 (Subtype.coe_ne_coe.mpr huv))
  have hcomm : IsMulCommutative (Γ.induce S).RightAngledArtinGroup := by
    refine ⟨⟨fun a b ↦ ?_⟩⟩
    obtain ⟨W₁, hW₁, rfl⟩ :=
      exists_isReducedSyllableWord_evalSyllableWord_eq (Γ := Γ.induce S) a
    obtain ⟨W₂, hW₂, rfl⟩ :=
      exists_isReducedSyllableWord_evalSyllableWord_eq (Γ := Γ.induce S) b
    clear hW₁ hW₂
    induction W₁ with
    | nil => simp
    | cons s₁ W₁ ih₁ =>
      rw [evalSyllableWord_cons]
      refine Commute.mul_left (Commute.zpow_left ?_ _) ih₁
      clear ih₁
      induction W₂ with
      | nil => simp
      | cons s₂ W₂ ih₂ =>
        rw [evalSyllableWord_cons]
        exact Commute.mul_right (Commute.zpow_right (hgen_comm s₁.1 s₂.1) _) ih₂
  have hbot : commutator (Γ.induce S).RightAngledArtinGroup = ⊥ := by
    rw [eq_bot_iff, commutator_eq_closure, Subgroup.closure_le]
    rintro z ⟨a, b, rfl⟩
    have hab : a * b = b * a := hcomm.is_comm.comm a b
    simp [commutatorElement_def, hab]
  have hof_inj : Function.Injective
      (Group.Abelianization.of : (Γ.induce S).RightAngledArtinGroup →* _) :=
    (injective_iff_map_eq_one _).mpr fun a ha ↦ by
      have ha_comm : a ∈ commutator (Γ.induce S).RightAngledArtinGroup := by
        rwa [← Group.Abelianization.ker_of]
      rwa [hbot, Subgroup.mem_bot] at ha_comm
  have hind_exp : ∀ (u : (Γ.induce S).RightAngledArtinGroup) (v : S),
      expSumHom (Γ.induce S) v u = expSumHom Γ v.1 (induceHom Γ S u) := fun u v ↦ by
    have hhom : expSumHom (Γ.induce S) v = (expSumHom Γ v.1).comp (induceHom Γ S) := by
      apply (Γ.induce S).raag_hom_ext
      intro w
      by_cases hwv : w = v
      · simp [hwv]
      · simp [hwv, Subtype.coe_ne_coe.mpr hwv]
    exact DFunLike.congr_fun hhom u
  have hret : u₁ = u₂ := by
    apply hof_inj
    rw [abelianization_of_eq_iff_toFinsuppInt_eq]
    apply Multiplicative.toAdd.injective
    ext ⟨v, hv⟩
    have h1 := hind_exp u₁ ⟨v, hv⟩
    have h2 := hind_exp u₂ ⟨v, hv⟩
    rw [hu₁] at h1
    rw [hu₂] at h2
    have h12 : expSumHom (Γ.induce S) ⟨v, hv⟩ u₁ = expSumHom (Γ.induce S) ⟨v, hv⟩ u₂ :=
      h1.trans ((heq v hv).trans h2.symm)
    simpa [expSumHom_def] using h12
  rw [← hu₁, ← hu₂, hret]

private lemma not_isDecidableDPAb_of_two_weakModules_cond2 {V : Type*} [Finite V]
    {Γ : SimpleGraph V} {S₁ S₂ : Set V}
    (hS₁ : IsWeakModule Γ S₁) (hS₂ : IsWeakModule Γ S₂) (hne : S₁ ≠ S₂)
    (hno : ∀ u ∈ S₁, ∀ v ∈ S₂, ¬ Γ.Adj u v) {v₁ v₂ : V} (hv₁ : v₁ ∈ S₁) (hv₂ : v₂ ∈ S₂)
    (g : Γ.RightAngledArtinGroup) (hgH : g ∈ diagSubgroup Γ S₁ S₂)
    (hg1 : expSumHom Γ v₁ g = 1) :
    ∃ h_g : Γ.RightAngledArtinGroup, ∀ x : Γ.RightAngledArtinGroup,
      (∃ x₁ x₂ : Γ.RightAngledArtinGroup, x = x₁ * x₂ ∧ x₁ ∈ diagSubgroup Γ S₁ S₂ ∧
        x₂ ∈ KDiag Γ S₁ S₂ ∧ Commute x₁ (diagGen Γ S₁ hS₁.isClique * g)) ↔
      x ∈ diagSubgroup Γ S₁ S₂ ∧
        ∃ t : ℤ, ∃ k ∈ KDiag Γ S₁ S₂,
          x = h_g⁻¹ * (diagGen Γ S₁ hS₁.isClique *
            diagGen Γ S₂ hS₂.isClique ^ Multiplicative.toAdd (expSumHom Γ v₂ g)) ^ t * k * h_g := by
  classical
  let G := Γ.RightAngledArtinGroup
  let H := diagSubgroup Γ S₁ S₂
  let K := KDiag Γ S₁ S₂
  let h₁ := diagGen Γ S₁ hS₁.isClique
  let h₂ := diagGen Γ S₂ hS₂.isClique
  have hH_norm : H.Normal := diagSubgroup_normal Γ S₁ S₂
  have hK_norm : K.Normal := kDiag_normal Γ S₁ S₂
  have hK_le_H : K ≤ H := kDiag_le_diagSubgroup Γ S₁ S₂
  have hh₁H : h₁ ∈ H := diagGen_mem_diagSubgroup_left hS₁.isClique (hS₁.disjoint_of_ne hS₂ hne)
  have hh₂H : h₂ ∈ H := diagGen_mem_diagSubgroup_right hS₂.isClique (hS₁.disjoint_of_ne hS₂ hne)
  obtain ⟨h₀, hc_cyc⟩ := exists_conj_isCyclicallyReduced Γ (h₁ * g)
  let c : G := h₀⁻¹ * (h₁ * g) * h₀
  refine ⟨h₀⁻¹, fun x ↦ ?_⟩
  rw [inv_inv]
  have hgH' := (mem_diagSubgroup_iff Γ S₁ S₂ g).mp hgH
  have hc_exp₁ : ∀ s ∈ S₁, expSumHom Γ s c = Multiplicative.ofAdd 1 := fun s hs ↦ by
    have hgs : expSumHom Γ s g = 1 := (hgH'.1 s hs v₁ hv₁).trans hg1
    have hs₂ : s ∉ S₂ := Set.disjoint_left.mp (hS₁.disjoint_of_ne hS₂ hne) hs
    simp [c, h₁, hs, hgs]
  have hc_exp₂ : ∀ s ∈ S₂, expSumHom Γ s c = expSumHom Γ v₂ g := fun s hs ↦ by
    have hs₁ : s ∉ S₁ := Set.disjoint_right.mp (hS₁.disjoint_of_ne hS₂ hne) hs
    have hgs : expSumHom Γ s g = expSumHom Γ v₂ g := hgH'.2 s hs v₂ hv₂
    simp [c, h₁, hs₁, hgs]
  have hS₁_supp : S₁ ⊆ (support c : Set V) := fun s hs ↦ by
    by_contra hns
    have := expSumHom_eq_one_of_notMem_support hns
    rw [hc_exp₁ s hs] at this
    exact absurd this (by decide)
  obtain ⟨ℓ, b, t, ht, hb_cyc, hb_root, hb_conn, hb_disj, hb_supp, hb_adj, hb_comm, hc_eq⟩ :=
    blockDecomposition_of_isCyclicallyReduced hc_cyc
  have hc_cent : Subgroup.centralizer {c} =
      Subgroup.closure (Set.range b) ⊔ parabolicSubgroup Γ (centralizerVerts Γ c) := by
    refine centralizer_eq_closure_sup_parabolicSubgroup hc_cyc (t := fun i ↦ (t i : ℤ))
      (fun i ↦ by have := ht i; omega) hb_root hb_conn hb_disj hb_supp hb_adj hb_comm ?_
    simpa [zpow_natCast] using hc_eq
  have hZ_sub : parabolicSubgroup Γ (centralizerVerts Γ c) ≤ K := by
    intro p hp
    rw [mem_kDiag_iff]
    intro s hs
    apply expSumHom_eq_one_of_notMem_support
    intro hps
    have hZ := mem_centralizerVerts_iff.mp (mem_parabolicSubgroup_iff_support_subset.mp hp hps)
    rcases hs with hs₁ | hs₂
    · exact Γ.loopless.irrefl s (hZ s (hS₁_supp hs₁))
    · exact hno v₁ hv₁ s hs₂ (hZ v₁ (hS₁_supp hv₁))
  by_cases hcase : ∃ u ∈ support c, u ∉ S₁ ∧ ∃ s ∈ S₁, ¬ Γ.Adj u s
  · -- Case (i)
    obtain ⟨u₀, hu₀_supp, hu₀S₁, s₀, hs₀, hnadj₀⟩ := hcase
    have hu₀_nadj : ∀ s ∈ S₁, ¬ Γ.Adj s u₀ := by
      intro s hs hadj
      have := (hS₁.adj_forall_iff hs₀ hu₀S₁).mp ⟨s, hs, hadj⟩ s₀ hs₀
      exact hnadj₀ this.symm
    have hu₀_uni : u₀ ∈ ⋃ i : Fin ℓ, (support (b i) : Set V) := hb_supp.symm ▸ hu₀_supp
    obtain ⟨i₀, hi₀⟩ := Set.mem_iUnion.mp hu₀_uni
    have hS₁_bi₀ : S₁ ⊆ (support (b i₀) : Set V) := by
      intro s hs
      have hs_uni : s ∈ ⋃ i : Fin ℓ, (support (b i) : Set V) := hb_supp.symm ▸ hS₁_supp hs
      obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hs_uni
      by_cases hji : j = i₀
      · exact hji ▸ hj
      · exact absurd (hb_adj j i₀ hji s hj u₀ hi₀) (hu₀_nadj s hs)
    have hS₂_bi₀ : S₂ ∩ (support c : Set V) ⊆ (support (b i₀) : Set V) := by
      intro s ⟨hs₂, hsc⟩
      have hs_uni : s ∈ ⋃ i : Fin ℓ, (support (b i) : Set V) := hb_supp.symm ▸ hsc
      obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hs_uni
      by_cases hji : j = i₀
      · exact hji ▸ hj
      · exact absurd (hb_adj i₀ j (Ne.symm hji) v₁ (hS₁_bi₀ hv₁) s hj) (hno v₁ hv₁ s hs₂)
    have hbi_K : ∀ i : Fin ℓ, i ≠ i₀ → b i ∈ K := by
      intro i hii₀
      rw [mem_kDiag_iff]
      intro s hs
      apply expSumHom_eq_one_of_notMem_support
      intro hsb
      rcases hs with hs₁ | hs₂
      · exact Finset.disjoint_left.mp (hb_disj i i₀ hii₀) hsb (hS₁_bi₀ hs₁)
      · have hsc : s ∈ (support c : Set V) := by
          rw [← hb_supp]; exact Set.mem_iUnion.mpr ⟨i, hsb⟩
        exact Finset.disjoint_left.mp (hb_disj i i₀ hii₀) hsb (hS₂_bi₀ ⟨hs₂, hsc⟩)
    have hprod_exp : ∀ (s : V), s ∈ S₁ ∪ S₂ →
        expSumHom Γ s c = (expSumHom Γ s (b i₀)) ^ (t i₀ : ℤ) := by
      intro s hs
      change expSumHom Γ s (h₀⁻¹ * (h₁ * g) * h₀) = _
      rw [hc_eq]
      suffices ∀ (M : List (Fin ℓ)), M.Nodup →
          expSumHom Γ s (M.map fun i ↦ b i ^ t i).prod =
            if i₀ ∈ M then (expSumHom Γ s (b i₀)) ^ (t i₀ : ℤ) else 1 by
        simpa [List.mem_finRange] using this (List.finRange ℓ) (List.nodup_finRange ℓ)
      intro M hnd
      induction M with
      | nil => simp
      | cons i M ih =>
        obtain ⟨hiM, hnd'⟩ := List.nodup_cons.mp hnd
        simp only [List.map_cons, List.prod_cons, map_mul, map_pow, ih hnd', List.mem_cons]
        by_cases hii₀ : i = i₀
        · subst hii₀
          simp [hiM]
        · have h1 : expSumHom Γ s (b i) = 1 := (mem_kDiag_iff _ _ _ _).mp (hbi_K i hii₀) s hs
          simp [h1, Ne.symm hii₀]
    have ht_one : t i₀ = 1 := by
      have hv1_eq := hprod_exp v₁ (Or.inl hv₁)
      rw [hc_exp₁ v₁ hv₁] at hv1_eq
      have hmul := congrArg Multiplicative.toAdd hv1_eq
      simp only [toAdd_ofAdd, toAdd_zpow, smul_eq_mul] at hmul
      have hti : (t i₀ : ℤ) ∣ 1 :=
        ⟨Multiplicative.toAdd (expSumHom Γ v₁ (b i₀)), hmul⟩
      rcases Int.isUnit_iff.mp (isUnit_of_dvd_one hti) with h1 | h1
      · exact Int.ofNat.inj h1
      · have := ht i₀; omega
    have hbi₀_exp₁ : ∀ s ∈ S₁, expSumHom Γ s (b i₀) = Multiplicative.ofAdd 1 := fun s hs ↦ by
      have h := hprod_exp s (Or.inl hs)
      rw [hc_exp₁ s hs, ht_one, Nat.cast_one, zpow_one] at h
      exact h.symm
    have hbi₀_exp₂ : ∀ s ∈ S₂, expSumHom Γ s (b i₀) = expSumHom Γ v₂ g := fun s hs ↦ by
      have h := hprod_exp s (Or.inr hs)
      rw [hc_exp₂ s hs, ht_one, Nat.cast_one, zpow_one] at h
      exact h.symm
    have hbi₀H : b i₀ ∈ H := by
      rw [mem_diagSubgroup_iff]
      exact ⟨fun u hu v hv ↦ (hbi₀_exp₁ u hu).trans (hbi₀_exp₁ v hv).symm,
        fun u hu v hv ↦ (hbi₀_exp₂ u hu).trans (hbi₀_exp₂ v hv).symm⟩
    let u₀ : G := h₁ * h₂ ^ Multiplicative.toAdd (expSumHom Γ v₂ g)
    have hu₀H : u₀ ∈ H := H.mul_mem hh₁H (H.zpow_mem hh₂H _)
    have hu₀_bi₀ : u₀⁻¹ * b i₀ ∈ K := by
      rw [mem_kDiag_iff]
      intro s hs
      rcases hs with hs₁ | hs₂
      · have hs₂ : s ∉ S₂ := Set.disjoint_left.mp (hS₁.disjoint_of_ne hS₂ hne) hs₁
        rw [map_mul, map_inv, hbi₀_exp₁ s hs₁]
        dsimp only [u₀]
        rw [map_mul, map_zpow, expSumHom_diagGen, expSumHom_diagGen]
        simp [hs₁, hs₂]
      · have hs₁ : s ∉ S₁ := Set.disjoint_right.mp (hS₁.disjoint_of_ne hS₂ hne) hs₂
        rw [map_mul, map_inv, hbi₀_exp₂ s hs₂]
        dsimp only [u₀]
        rw [map_mul, map_zpow, expSumHom_diagGen, expSumHom_diagGen]
        simp only [hs₁, hs₂, ↓reduceIte, one_mul, ← ofAdd_zsmul, smul_eq_mul, mul_one,
          ofAdd_toAdd, inv_mul_cancel]
    have hcent_le : Subgroup.centralizer {c} ≤ Subgroup.zpowers (b i₀) ⊔ K := by
      rw [hc_cent]
      refine sup_le ?_ (hZ_sub.trans le_sup_right)
      rw [Subgroup.closure_le]
      rintro _ ⟨i, rfl⟩
      by_cases hii₀ : i = i₀
      · subst hii₀; exact Subgroup.mem_sup_left (Subgroup.mem_zpowers _)
      · exact Subgroup.mem_sup_right (hbi_K i hii₀)
    constructor
    · rintro ⟨x₁, x₂, rfl, hx₁H, hx₂K, hcomm⟩
      refine ⟨H.mul_mem hx₁H (hK_le_H hx₂K), ?_⟩
      have hx₁'_cent : h₀⁻¹ * x₁ * h₀ ∈ Subgroup.centralizer {c} := by
        rw [Subgroup.mem_centralizer_singleton_iff]
        calc (h₀⁻¹ * x₁ * h₀) * c
            = h₀⁻¹ * (x₁ * (h₁ * g)) * h₀ := by dsimp only [c]; group
          _ = h₀⁻¹ * ((h₁ * g) * x₁) * h₀ := by rw [hcomm.eq]
          _ = c * (h₀⁻¹ * x₁ * h₀) := by dsimp only [c]; group
      have hx₁'_mem := hcent_le hx₁'_cent
      rw [sup_normal_mem_iff _ _ hK_norm] at hx₁'_mem
      obtain ⟨_, ⟨m, rfl⟩, k₁, hk₁K, hx₁'_eq⟩ := hx₁'_mem
      have hpowK : u₀ ^ (-m) * b i₀ ^ m ∈ K := zpow_mul_kDiag_mem hu₀_bi₀ m
      let k₂ : G := u₀ ^ (-m) * b i₀ ^ m
      have hx₂'_K : h₀⁻¹ * x₂ * h₀ ∈ K := hK_norm.conj_mem' x₂ hx₂K h₀
      refine ⟨m, k₂ * k₁ * (h₀⁻¹ * x₂ * h₀), K.mul_mem (K.mul_mem hpowK hk₁K) hx₂'_K, ?_⟩
      have hb_eq : b i₀ ^ m = u₀ ^ m * k₂ := by
        dsimp only [k₂]
        rw [← mul_assoc, ← zpow_add, add_neg_cancel, zpow_zero, one_mul]
      have hx₁_eq : x₁ = h₀ * (u₀ ^ m * (k₂ * k₁)) * h₀⁻¹ := by
        calc x₁ = h₀ * (h₀⁻¹ * x₁ * h₀) * h₀⁻¹ := by group
          _ = h₀ * (b i₀ ^ m * k₁) * h₀⁻¹ := by rw [hx₁'_eq]
          _ = h₀ * (u₀ ^ m * k₂ * k₁) * h₀⁻¹ := by rw [hb_eq]
          _ = h₀ * (u₀ ^ m * (k₂ * k₁)) * h₀⁻¹ := by group
      rw [hx₁_eq]
      dsimp only [u₀, h₁, h₂]
      group
    · rintro ⟨_, m, k, hkK, rfl⟩
      let x₁ : G := h₀ * (b i₀ ^ m) * h₀⁻¹
      let x₂ : G := x₁⁻¹ * (h₀ * u₀ ^ m * k * h₀⁻¹)
      refine ⟨x₁, x₂, ?_, ?_, ?_, ?_⟩
      · dsimp only [x₂, x₁, u₀, h₁, h₂]; group
      · exact hH_norm.conj_mem (b i₀ ^ m) (H.zpow_mem hbi₀H m) h₀
      · have hinvK : (b i₀)⁻¹ * u₀ ∈ K := by
          have := K.inv_mem hu₀_bi₀
          simpa using this
        have hpowK : b i₀ ^ (-m) * u₀ ^ m ∈ K := zpow_mul_kDiag_mem hinvK m
        have hx₂_eq : x₂ = h₀ * (b i₀ ^ (-m) * u₀ ^ m * k) * h₀⁻¹ := by
          dsimp only [x₂, x₁]
          group
        rw [hx₂_eq]
        exact hK_norm.conj_mem _ (K.mul_mem hpowK hkK) h₀
      · have hb_c : Commute (b i₀) c := by
          dsimp only [c]
          rw [hc_eq]
          exact Commute.list_prod_right _ _ fun _ hmem ↦ by
            obtain ⟨i, _, rfl⟩ := List.mem_map.mp hmem
            exact (hb_comm i₀ i).pow_right (t i)
        have hb_m : Commute (b i₀ ^ m) c := hb_c.zpow_left m
        calc x₁ * (h₁ * g)
            = h₀ * (b i₀ ^ m * c) * h₀⁻¹ := by dsimp only [x₁, c]; group
          _ = h₀ * (c * b i₀ ^ m) * h₀⁻¹ := by rw [hb_m.eq]
          _ = (h₁ * g) * x₁ := by dsimp only [x₁, c]; group
  · -- Case (ii)
    push Not at hcase
    have hS₂_empty : S₂ ∩ (support c : Set V) = ∅ := by
      ext s
      simp only [Set.mem_inter_iff, Finset.mem_coe, Set.mem_empty_iff_false, iff_false, not_and]
      intro hs₂ hsc
      have hs₁ : s ∉ S₁ := Set.disjoint_right.mp (hS₁.disjoint_of_ne hS₂ hne) hs₂
      exact hno v₁ hv₁ s hs₂ (hcase s hsc hs₁ v₁ hv₁).symm
    have hv₂_not : v₂ ∉ support c := fun h ↦ by
      have : v₂ ∈ S₂ ∩ (support c : Set V) := ⟨hv₂, h⟩
      rw [hS₂_empty] at this
      exact this
    have hg_v₂ : expSumHom Γ v₂ g = 1 := by
      rw [← hc_exp₂ v₂ hv₂]
      exact expSumHom_eq_one_of_notMem_support hv₂_not
    have hex_idx : ∀ s ∈ S₁, ∃ i : Fin ℓ, (support (b i) : Set V) = {s} := by
      intro s hs
      have hs_uni : s ∈ ⋃ i : Fin ℓ, (support (b i) : Set V) := hb_supp.symm ▸ hS₁_supp hs
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hs_uni
      refine ⟨i, Set.Subset.antisymm (fun w hw ↦ ?_) (by simpa using hi)⟩
      by_contra hws
      have hw_supp : w ∈ support c := by
        change w ∈ (support c : Set V)
        rw [← hb_supp]
        exact Set.mem_iUnion.mpr ⟨i, hw⟩
      have hadj_sw : Γ.Adj s w := by
        by_cases hwS₁ : w ∈ S₁
        · exact hS₁.isClique hs hwS₁ (fun h ↦ hws h.symm)
        · exact (hcase w hw_supp hwS₁ s hs).symm
      obtain ⟨walk⟩ := (hb_conn i).preconnected ⟨s, hi⟩ ⟨w, hw⟩
      have hwalk_ne : ¬ walk.Nil := fun hnil ↦ by
        cases hnil; exact hws rfl
      cases walk with
      | nil => exact hwalk_ne SimpleGraph.Walk.Nil.nil
      | @cons _ w' _ hadj_c _ =>
        have hw'_supp : w'.1 ∈ support c := by
          change w'.1 ∈ (support c : Set V)
          rw [← hb_supp]
          exact Set.mem_iUnion.mpr ⟨i, w'.2⟩
        have hw'_ne : w'.1 ≠ s := fun h ↦ hadj_c.1 h.symm
        have hadj_sw' : Γ.Adj s w'.1 := by
          by_cases hw'S₁ : w'.1 ∈ S₁
          · exact hS₁.isClique hs hw'S₁ hw'_ne.symm
          · exact (hcase w'.1 hw'_supp hw'S₁ s hs).symm
        exact hadj_c.2 hadj_sw'
    choose idx hidx using hex_idx
    have hbi_raag : ∀ (s : V) (hs : s ∈ S₁), b (idx s hs) = Γ.raagGen s := by
      intro s hs
      have hsupp : (support (b (idx s hs)) : Set V) = {s} := hidx s hs
      have hmem : b (idx s hs) ∈ parabolicSubgroup Γ {s} :=
        mem_parabolicSubgroup_iff_support_subset.mpr hsupp.subset
      let e : ℤ := Multiplicative.toAdd (expSumHom Γ s (b (idx s hs)))
      have he_eq : b (idx s hs) = Γ.raagGen s ^ e :=
        parabolicSubgroup_clique_ext (S := {s}) (by simp) hmem
          (Subgroup.zpow_mem _ (raagGen_mem_parabolicSubgroup_iff.mpr rfl) e)
          fun v hv ↦ by
            rcases hv with rfl
            rw [map_zpow, expSumHom_raagGen]; simp [e, ← ofAdd_zsmul]
      have hroot := hb_root (idx s hs)
      have hes_pm : e = 1 ∨ e = -1 := hroot.zpow_eq_one_or_neg_one he_eq
      have hprod_s : expSumHom Γ s c = (expSumHom Γ s (b (idx s hs))) ^ (t (idx s hs) : ℤ) := by
        change expSumHom Γ s (h₀⁻¹ * (h₁ * g) * h₀) = _
        rw [hc_eq]
        suffices ∀ (M : List (Fin ℓ)), M.Nodup →
            expSumHom Γ s (M.map fun i ↦ b i ^ t i).prod =
              if idx s hs ∈ M then (expSumHom Γ s (b (idx s hs))) ^ (t (idx s hs) : ℤ) else 1 by
          simpa [List.mem_finRange] using this (List.finRange ℓ) (List.nodup_finRange ℓ)
        intro M hnd
        induction M with
        | nil => simp
        | cons i M ih =>
          obtain ⟨hiM, hnd'⟩ := List.nodup_cons.mp hnd
          simp only [List.map_cons, List.prod_cons, map_mul, map_pow, ih hnd', List.mem_cons]
          by_cases hii : i = idx s hs
          · subst hii; simp [hiM]
          · have hnot : s ∉ support (b i) := fun hmem ↦
              Finset.disjoint_left.mp (hb_disj i (idx s hs) hii) hmem
                (by rw [← Finset.mem_coe, hidx s hs]; rfl)
            simp [expSumHom_eq_one_of_notMem_support hnot, Ne.symm hii]
      rw [hc_exp₁ s hs, he_eq, map_zpow, expSumHom_raagGen] at hprod_s
      simp only [↓reduceIte, ← ofAdd_zsmul] at hprod_s
      have hprod_s' : Multiplicative.ofAdd (1 : ℤ) =
          Multiplicative.ofAdd (e * (t (idx s hs) : ℤ)) := by
        simpa [smul_eq_mul, mul_one, mul_comm] using hprod_s
      have hmul : (1 : ℤ) = e * (t (idx s hs) : ℤ) :=
        congrArg Multiplicative.toAdd hprod_s'
      have hpos : 0 < (t (idx s hs) : ℤ) := by have := ht (idx s hs); omega
      have hes1 : e = 1 := by
        rcases hes_pm with he1 | he1
        · exact he1
        · rw [he1] at hmul; omega
      simpa [hes1] using he_eq
    have hcent_le : Subgroup.centralizer {c} ≤ parabolicSubgroup Γ S₁ ⊔ K := by
      rw [hc_cent]
      refine sup_le ?_ (hZ_sub.trans le_sup_right)
      rw [Subgroup.closure_le]
      rintro _ ⟨i, rfl⟩
      by_cases hiS₁ : ∃ s, ∃ hs : s ∈ S₁, i = idx s hs
      · obtain ⟨s, hs, rfl⟩ := hiS₁
        rw [hbi_raag s hs]
        exact Subgroup.mem_sup_left (raagGen_mem_parabolicSubgroup_iff.mpr hs)
      · refine Subgroup.mem_sup_right ?_
        rw [mem_kDiag_iff]
        intro s hs
        apply expSumHom_eq_one_of_notMem_support
        intro hsb
        rcases hs with hs₁ | hs₂
        · apply hiS₁ ⟨s, hs₁, ?_⟩
          by_contra hne_idx
          exact Finset.disjoint_left.mp (hb_disj i (idx s hs₁) hne_idx) hsb
            (by rw [← Finset.mem_coe, hidx s hs₁]; rfl)
        · have hsc : s ∈ (support c : Set V) := by
            rw [← hb_supp]
            exact Set.mem_iUnion.mpr ⟨i, hsb⟩
          have : s ∈ S₂ ∩ (support c : Set V) := ⟨hs₂, hsc⟩
          rw [hS₂_empty] at this
          exact this
    have h1_comm_c : Commute h₁ c := by
      dsimp only [h₁]
      rw [diagGen_def]
      let FS : Finset V := (Set.toFinite S₁).toFinset
      have haux : ∀ (m : Multiset V) (hm : m = (FS.toList : Multiset V))
          (hc : {x | x ∈ m.map Γ.raagGen}.Pairwise Commute),
          (m.map Γ.raagGen).noncommProd hc = (FS.toList.map Γ.raagGen).prod := by
        intro m hm hc; subst hm; exact Multiset.noncommProd_coe _ _
      have hprod : FS.noncommProd Γ.raagGen (fun _ hu _ hv hne' ↦
          Γ.commute_raagGen_of_adj (hS₁.isClique ((Set.Finite.mem_toFinset _).mp hu)
            ((Set.Finite.mem_toFinset _).mp hv) hne')) =
          (FS.toList.map Γ.raagGen).prod :=
        haux FS.1 FS.coe_toList.symm _
      rw [hprod]
      refine Commute.list_prod_left _ _ fun _ hmem ↦ ?_
      obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hmem
      have hs₁ : s ∈ S₁ := (Set.Finite.mem_toFinset _).mp (Finset.mem_toList.mp hs)
      dsimp only [c]
      rw [← hbi_raag s hs₁, hc_eq]
      exact Commute.list_prod_right _ _ fun _ hmem' ↦ by
        obtain ⟨i, _, rfl⟩ := List.mem_map.mp hmem'
        exact (hb_comm (idx s hs₁) i).pow_right (t i)
    simp only [hg_v₂, toAdd_one, zpow_zero, mul_one]
    constructor
    · rintro ⟨x₁, x₂, rfl, hx₁H, hx₂K, hcomm⟩
      refine ⟨H.mul_mem hx₁H (hK_le_H hx₂K), ?_⟩
      have hx₁'_cent : h₀⁻¹ * x₁ * h₀ ∈ Subgroup.centralizer {c} := by
        rw [Subgroup.mem_centralizer_singleton_iff]
        calc (h₀⁻¹ * x₁ * h₀) * c
            = h₀⁻¹ * (x₁ * (h₁ * g)) * h₀ := by dsimp only [c]; group
          _ = h₀⁻¹ * ((h₁ * g) * x₁) * h₀ := by rw [hcomm.eq]
          _ = c * (h₀⁻¹ * x₁ * h₀) := by dsimp only [c]; group
      have hx₁'_mem := hcent_le hx₁'_cent
      rw [sup_normal_mem_iff _ _ hK_norm] at hx₁'_mem
      obtain ⟨p, hp_par, k₁, hk₁K, hx₁'_eq⟩ := hx₁'_mem
      have hpH : p ∈ H := by
        have hx₁'_H : h₀⁻¹ * x₁ * h₀ ∈ H := hH_norm.conj_mem' x₁ hx₁H h₀
        have hp_eq : p = (h₀⁻¹ * x₁ * h₀) * k₁⁻¹ := by
          rw [hx₁'_eq, mul_assoc, mul_inv_cancel, mul_one]
        rw [hp_eq]
        exact H.mul_mem hx₁'_H (H.inv_mem (hK_le_H hk₁K))
      have hpH' := (mem_diagSubgroup_iff Γ S₁ S₂ p).mp hpH
      let m : ℤ := Multiplicative.toAdd (expSumHom Γ v₁ p)
      have hm_eq : p = h₁ ^ m :=
        parabolicSubgroup_clique_ext hS₁.isClique hp_par
          (Subgroup.zpow_mem _ (diagGen_mem_parabolicSubgroup Γ S₁ hS₁.isClique) m)
          fun s hs ↦ by
            rw [hpH'.1 s hs v₁ hv₁, map_zpow, expSumHom_diagGen]
            simp only [hs, ↓reduceIte, ← ofAdd_zsmul, smul_eq_mul, mul_one]
            exact (ofAdd_toAdd _).symm
      have hx₂'_K : h₀⁻¹ * x₂ * h₀ ∈ K := hK_norm.conj_mem' x₂ hx₂K h₀
      refine ⟨m, k₁ * (h₀⁻¹ * x₂ * h₀), K.mul_mem hk₁K hx₂'_K, ?_⟩
      rw [← hm_eq]
      calc x₁ * x₂
          = h₀ * (h₀⁻¹ * x₁ * h₀) * (h₀⁻¹ * x₂ * h₀) * h₀⁻¹ := by group
        _ = h₀ * (p * k₁) * (h₀⁻¹ * x₂ * h₀) * h₀⁻¹ := by rw [hx₁'_eq]
        _ = h₀ * p * (k₁ * (h₀⁻¹ * x₂ * h₀)) * h₀⁻¹ := by group
    · rintro ⟨_, m, k, hkK, rfl⟩
      refine ⟨h₀ * h₁ ^ m * h₀⁻¹, h₀ * k * h₀⁻¹, ?_, ?_, ?_, ?_⟩
      · dsimp only [h₁]; group
      · exact hH_norm.conj_mem (h₁ ^ m) (H.zpow_mem hh₁H m) h₀
      · exact hK_norm.conj_mem k hkK h₀
      · have hm := h1_comm_c.zpow_left m
        calc (h₀ * h₁ ^ m * h₀⁻¹) * (h₁ * g)
            = h₀ * (h₁ ^ m * c) * h₀⁻¹ := by dsimp only [c]; group
          _ = h₀ * (c * h₁ ^ m) * h₀⁻¹ := by rw [hm.eq]
          _ = (h₁ * g) * (h₀ * h₁ ^ m * h₀⁻¹) := by dsimp only [c]; group

/-- **Theorem A (Two-Weak-Modules Case)** (`\label{thm:DP_RAAGS}`): if `Γ` is a finite graph
having two distinct non-adjacent weak modules, then `DP(A(Γ), ab)` is undecidable relative to
any `Primcodable` generating family `P`. -/
theorem not_isDecidableDPAb_of_two_weakModules {V ι : Type*} [Finite V] [Primcodable ι]
    {Γ : SimpleGraph V} (P : Group.Generators Γ.RightAngledArtinGroup ι)
    {S₁ S₂ : Set V} (hS₁ : IsWeakModule Γ S₁) (hS₂ : IsWeakModule Γ S₂) (hne : S₁ ≠ S₂)
    (hno : ∀ u ∈ S₁, ∀ v ∈ S₂, ¬ Γ.Adj u v) :
    ¬ IsDecidableDPAb P := by
  obtain ⟨v₁, hv₁⟩ := hS₁.1
  obtain ⟨v₂, hv₂⟩ := hS₂.1
  have hdisj : Disjoint S₁ S₂ := hS₁.disjoint_of_ne hS₂ hne
  have hv₁₂ : v₁ ∉ S₂ := Set.disjoint_left.mp hdisj hv₁
  have hv₂₁ : v₂ ∉ S₁ := Set.disjoint_right.mp hdisj hv₂
  let h₁ := diagGen Γ S₁ hS₁.isClique
  let h₂ := diagGen Γ S₂ hS₂.isClique
  let φ₁ : Γ.RightAngledArtinGroup →* Multiplicative ℤ := expSumHom Γ v₁
  let φ₂ : Γ.RightAngledArtinGroup →* Multiplicative ℤ := expSumHom Γ v₂
  obtain ⟨Φ, hΦ⟩ := cond2_formula_of_two_weakModules P hS₁ hS₂ hne hno hv₁ hv₂
  refine not_isDecidableDP_of_technical_subgroup P (abelianPredSpec Γ.RightAngledArtinGroup)
    (diagSubgroup Γ S₁ S₂) (diagSubgroup_normal Γ S₁ S₂) h₁ h₂
    (diagGen_mem_diagSubgroup_left hS₁.isClique hdisj)
    (diagGen_mem_diagSubgroup_right hS₂.isClique hdisj)
    φ₁ φ₂
    (by simp [φ₁, h₁, hv₁]) (by simp [φ₁, h₂, hv₁₂])
    (by simp [φ₂, h₁, hv₂₁]) (by simp [φ₂, h₂, hv₂])
    (isPEDefinableIn_diagSubgroup P hS₁ hS₂ hne hno)
    (isPEDefinableIn_diagSubgroup_relElem_left P hS₁ hS₂ hne hno hv₁)
    (isPEDefinableIn_diagSubgroup_relPair P hS₁ hS₂ hne hno hv₁ hv₂)
    ⟨Φ, fun g hgH hg1 ↦ ?_⟩
  obtain ⟨h_g, hh_g⟩ := not_isDecidableDPAb_of_two_weakModules_cond2 hS₁ hS₂ hne hno hv₁ hv₂
    g hgH hg1
  refine ⟨h_g, fun x ↦ ?_⟩
  rw [hΦ g x, hh_g x]
  refine and_congr_right fun hxH ↦ exists_congr fun t ↦ ?_
  constructor
  · rintro ⟨k, hkK, rfl⟩
    have hkK' := (mem_kDiag_iff Γ S₁ S₂ k).mp hkK
    exact ⟨k, kDiag_le_diagSubgroup Γ S₁ S₂ hkK,
      hkK' v₁ (Or.inl hv₁), hkK' v₂ (Or.inr hv₂), rfl⟩
  · rintro ⟨k, hkH, hk1, hk2, rfl⟩
    have hkH' := (mem_diagSubgroup_iff Γ S₁ S₂ k).mp hkH
    refine ⟨k, ?_, rfl⟩
    rw [mem_kDiag_iff]
    intro s hs
    rcases hs with hs₁ | hs₂
    · exact (hkH'.1 s hs₁ v₁ hv₁).trans hk1
    · exact (hkH'.2 s hs₂ v₂ hv₂).trans hk2

private lemma isDecidableDPAb_of_mulEquiv {G H ι : Type*} [Group G] [Group H]
    [Primcodable ι] (e : G ≃* H) (P : Group.Generators G ι)
    (P' : Group.Generators H ι) (hP' : P'.val = fun i ↦ e (P.val i))
    (h : IsDecidableDPAb P') : IsDecidableDPAb P := by
  have heval : ∀ (σ : ℕ → G) (w : GroupEqWord ι),
      GroupEqWord.eval P' (fun n ↦ e (σ n)) w = e (GroupEqWord.eval P σ w) := by
    intro σ w
    rw [GroupEqWord.eval_def, GroupEqWord.eval_def]
    change FreeGroup.lift (Sum.elim P'.val (fun n ↦ e (σ n))) w =
      (e.toMonoidHom.comp (FreeGroup.lift (Sum.elim P.val σ))) w
    congr 1
    apply FreeGroup.ext_hom
    intro x
    rcases x with i | n <;> simp [hP']
  have heval_symm : ∀ (τ : ℕ → H) (w : GroupEqWord ι),
      GroupEqWord.eval P (fun n ↦ e.symm (τ n)) w = e.symm (GroupEqWord.eval P' τ w) := by
    intro τ w
    rw [GroupEqWord.eval_def, GroupEqWord.eval_def]
    change FreeGroup.lift (Sum.elim P.val (fun n ↦ e.symm (τ n))) w =
      (e.symm.toMonoidHom.comp (FreeGroup.lift (Sum.elim P'.val τ))) w
    congr 1
    apply FreeGroup.ext_hom
    intro x
    rcases x with i | n <;> simp [hP']
  refine ComputablePred.computable_of_manyOneReducible ⟨id, Computable.id, fun c ↦ ?_⟩ h
  simp only [id_eq, GroupEqClause.isSatisfiable_def, GroupEqClause.satisfies_def]
  constructor
  · rintro ⟨σ, heqs, hatoms⟩
    refine ⟨fun n ↦ e (σ n), fun w hw ↦ ?_, fun a ha ↦ ?_⟩
    · rw [heval, heqs w hw, map_one]
    · have ha' := hatoms a ha
      rw [GroupRelAtom.satisfies_def, abelianPredSpec_def] at ha' ⊢
      rcases a with ⟨rel, args⟩
      cases rel with
      | zero =>
        simp only [List.getElem?_cons_zero] at ha' ⊢
        obtain ⟨hlen, hEq⟩ := ha'
        refine ⟨hlen, ?_⟩
        simp only [heval]
        have hmap := congrArg (Group.Abelianization.map e.toMonoidHom) hEq
        simpa [Group.Abelianization.map_of] using hmap
      | succ k => simp at ha'
  · rintro ⟨τ, heqs, hatoms⟩
    refine ⟨fun n ↦ e.symm (τ n), fun w hw ↦ ?_, fun a ha ↦ ?_⟩
    · rw [heval_symm, heqs w hw, map_one]
    · have ha' := hatoms a ha
      rw [GroupRelAtom.satisfies_def, abelianPredSpec_def] at ha' ⊢
      rcases a with ⟨rel, args⟩
      cases rel with
      | zero =>
        simp only [List.getElem?_cons_zero] at ha' ⊢
        obtain ⟨hlen, hEq⟩ := ha'
        refine ⟨hlen, ?_⟩
        simp only [heval_symm]
        have hmap := congrArg (Group.Abelianization.map e.symm.toMonoidHom) hEq
        simpa [Group.Abelianization.map_of] using hmap
      | succ k => simp at ha'

private noncomputable def raag_generators_of_equiv {V ι : Type*} (Γ : SimpleGraph V) (e : V ≃ ι) :
    Group.Generators Γ.RightAngledArtinGroup ι where
  val i := Γ.raagGen (e.symm i)
  closure_eq_top := by
    rw [eq_top_iff]
    intro g hg
    clear hg
    obtain ⟨W, hW, rfl⟩ := exists_isReducedSyllableWord_evalSyllableWord_eq (Γ := Γ) g
    clear hW
    induction W with
    | nil => simp
    | cons s W ih =>
      rw [evalSyllableWord_cons]
      refine Subgroup.mul_mem _ (Subgroup.zpow_mem _ ?_ _) ih
      exact Subgroup.subset_closure ⟨e s.1, by simp⟩

private lemma not_isMulCommutative_of_mulEquiv_prod {G G₁ G₂ : Type*}
    [Group G] [Group G₁] [Group G₂] (e : G ≃* G₁ × G₂) (hnonab : ¬ IsMulCommutative G) :
    ¬ IsMulCommutative G₁ ∨ ¬ IsMulCommutative G₂ := by
  by_contra h
  push Not at h
  rcases h with ⟨h₁, h₂⟩
  apply hnonab
  refine ⟨⟨fun a b ↦ ?_⟩⟩
  apply e.injective
  ext
  · simp [map_mul, h₁.is_comm.comm]
  · simp [map_mul, h₂.is_comm.comm]

/-- **Theorem A: Undecidability of `DP(A(Γ), ab)` for Non-Abelian RAAGs**
(`\label{thm:DP_RAAGS}`): for every finite graph `Γ` whose Right-Angled Artin Group is
non-abelian, `DP(Γ.RightAngledArtinGroup, ab)` is undecidable relative to any finite generating
family. -/
theorem not_isDecidableDPAb_of_noncommutative_raag {V ι : Type*} [Finite V]
    [Finite ι] [Primcodable ι] (Γ : SimpleGraph V)
    (P : Group.Generators Γ.RightAngledArtinGroup ι)
    (hnonab : ¬ IsMulCommutative Γ.RightAngledArtinGroup) :
    ¬ IsDecidableDPAb P := by
  classical
  let instFin : Fintype V := Fintype.ofFinite V
  obtain ⟨k₀, ⟨eV⟩⟩ := Finite.exists_equiv_fin V
  rw [isDecidableDPAb_iff_of_generators P (raag_generators_of_equiv Γ eV)]
  suffices hstrong : ∀ n : ℕ, ∀ (W : Type _) [Fintype W] (Δ : SimpleGraph W),
      Fintype.card W = n → ¬ IsMulCommutative Δ.RightAngledArtinGroup →
      ∀ (k : ℕ) (eW : W ≃ Fin k), ¬ IsDecidableDPAb (raag_generators_of_equiv Δ eW) from
    hstrong (Fintype.card V) V Γ rfl hnonab k₀ eV
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro W _ Δ hcard hΔ_nonab k eW
    let Q := raag_generators_of_equiv Δ eW
    rcases weakModules_or_join_split Δ hΔ_nonab with
      ⟨S₁, S₂, hS₁, hS₂, hne, hno⟩ | ⟨M, hM, hMc, ⟨e⟩⟩
    · exact not_isDecidableDPAb_of_two_weakModules Q hS₁ hS₂ hne hno
    · let G₁ := (Δ.induce M).RightAngledArtinGroup
      let G₂ := (Δ.induce Mᶜ).RightAngledArtinGroup
      obtain ⟨k₁, ⟨e₁⟩⟩ := Finite.exists_equiv_fin M
      obtain ⟨k₂, ⟨e₂⟩⟩ := Finite.exists_equiv_fin (Mᶜ : Set W)
      let P₁ : Group.Generators G₁ (Fin k₁) := raag_generators_of_equiv (Δ.induce M) e₁
      let P₂ : Group.Generators G₂ (Fin k₂) := raag_generators_of_equiv (Δ.induce Mᶜ) e₂
      let P_prod : Group.Generators (G₁ × G₂) (Fin k) :=
        { val := fun i ↦ e (Q.val i)
          closure_eq_top := by
            rw [eq_top_iff]
            intro y _
            suffices hsub : ∀ z ∈ Subgroup.closure (Set.range Q.val),
                e z ∈ Subgroup.closure (Set.range fun i ↦ e (Q.val i)) by
              simpa using hsub (e.symm y) (by rw [Q.closure_eq_top]; trivial)
            intro z hz
            induction hz using Subgroup.closure_induction with
            | mem x hx =>
              obtain ⟨i, rfl⟩ := hx
              exact Subgroup.subset_closure ⟨i, rfl⟩
            | one => simp
            | mul a b _ _ iha ihb => simpa [map_mul] using Subgroup.mul_mem _ iha ihb
            | inv a _ iha => simpa [map_inv] using Subgroup.inv_mem _ iha }
      have hP_iff : IsDecidableDPAb Q → IsDecidableDPAb P_prod := fun hQ ↦
        isDecidableDPAb_of_mulEquiv e.symm P_prod Q (funext fun i ↦ by simp [P_prod]) hQ
      have hcardM : Fintype.card M < n := by
        rw [← hcard]
        obtain ⟨u, hu⟩ := hMc
        exact Fintype.card_subtype_lt hu
      have hcardMc : Fintype.card (Mᶜ : Set W) < n := by
        rw [← hcard]
        obtain ⟨v, hv⟩ := hM
        exact Fintype.card_subtype_lt (by simpa using hv)
      rcases not_isMulCommutative_of_mulEquiv_prod e hΔ_nonab with hG₁ | hG₂
      · have hnot₁ : ¬ IsDecidableDPAb P₁ := ih _ hcardM M (Δ.induce M) rfl hG₁ k₁ e₁
        intro hQ
        exact not_isDecidableDPAb_of_prod_left_finite P₁ P₂ P_prod hnot₁ (hP_iff hQ)
      · have hnot₂ : ¬ IsDecidableDPAb P₂ := ih _ hcardMc (Mᶜ : Set W) (Δ.induce Mᶜ) rfl hG₂ k₂ e₂
        intro hQ
        exact not_isDecidableDPAb_of_prod_right_finite P₁ P₂ P_prod hnot₂ (hP_iff hQ)

end TheoremA

end Papers.arxiv_2204_13946.RAAGs
