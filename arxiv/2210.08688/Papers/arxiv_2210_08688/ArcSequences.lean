module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
J. L. J. Fuentes-Maguiña and A. H. Tomita, "Comfort's question on powers in Q^(2^c) and a Wallace
semigroup whose cube is countably compact", arXiv:2210.08688 (v2),
https://arxiv.org/abs/2210.08688. Original paper copyright (c) 2022 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Order.Filter.SelectiveFamily
public import Papers.arxiv_2210_08688.ArcSolver
public import Papers.arxiv_2210_08688.RationalStackExists

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Nth
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring

/-!
# Nested Arc Function Sequences Across Incomparable Selective Ultrafilters

This module constructs compatible nested sequences of $\delta$-arc functions and integer scaling
factors across a countable family of pairwise Rudin–Keisler incomparable selective ultrafilters on
$\mathbb{N}$, proving the stage-by-stage arc-equation solvability claim and `lemma_stack_sequences`.

## Main declarations

- `Papers.arxiv_2210_08688.lemma_stack_sequences`: given pairwise Rudin–Keisler incomparable
  selective ultrafilters $(p_n)_{n \in \mathbb{N}}$, families $\mathcal{F}^n$ linearly independent
  with constant coordinate sequences in $\mathrm{Ult}_{p_n}(\mathbb{Q}^{(\kappa)})$, a nonzero
  vector $d \in \mathbb{Q}^{(\kappa)}$, a countable coordinate set $C$, and finite exhaustions
  $\mathcal{F}^{k, n}$ and $C_n$, produces strictly increasing positive sequences $(i_n), (b_n)$,
  selector map $r : \mathbb{N} \to \mathbb{N}$ with $\{b_k \mid r(k) = n\} \in p_n$, factorial
  divisible scaling products $Q_{\mathrm{ext}}$, and nested arc functions $(\varrho_n)$ separating
  $d$ from $0$ and mapping cleared vectors of $f(b_m)$ into target coordinate arcs.

## Source correspondence

- `main.tex` (`arXiv:2210.08688v2`), Section 3:
  - Lemma 3.8 and its internal stage-solvability Claim `(*)` ->
    `Papers.arxiv_2210_08688.lemma_stack_sequences`

## Formalization Notes

None.
-/

public section

open scoped Pointwise

namespace Papers.arxiv_2210_08688

section ArcSequenceHelpers

variable {κ : Type*}

private lemma closure_nsmul_subset_unitAddCircle (S : ℕ) (U : Set UnitAddCircle) :
    closure (S • U) ⊆ S • closure U := by
  have hadd (A B : Set UnitAddCircle) : closure (A + B) ⊆ closure A + closure B :=
    closure_minimal (Set.add_subset_add subset_closure subset_closure)
      (isClosed_closure.isCompact.add isClosed_closure.isCompact).isClosed
  induction S with
  | zero =>
    change closure (0 : Set UnitAddCircle) ⊆ 0
    have h0 : (0 : Set UnitAddCircle) = {0} := rfl
    rw [h0, closure_singleton]
  | succ m ih =>
    rw [succ_nsmul, succ_nsmul]
    exact (hadd (m • U) U).trans (Set.add_subset_add ih Set.Subset.rfl)

private lemma nsmul_set_mono_unitAddCircle (S : ℕ) {U V : Set UnitAddCircle} (h : U ⊆ V) :
    S • U ⊆ S • V := by
  induction S with
  | zero => exact Set.Subset.rfl
  | succ m ih =>
    rw [succ_nsmul, succ_nsmul]
    exact Set.add_subset_add ih h

private lemma coe_image_Ioo_ne_univ_of_lt_half {δ : ℝ} (hδ1 : δ < 1 / 2) (a : ℝ) :
    ((↑) : ℝ → UnitAddCircle) '' Set.Ioo a (a + δ) ≠ Set.univ := by
  intro hEq
  have hmem : ((a + 1 / 2 : ℝ) : UnitAddCircle) ∈
      ((↑) : ℝ → UnitAddCircle) '' Set.Ioo a (a + δ) := by rw [hEq]; trivial
  rcases hmem with ⟨t, ⟨ht1, ht2⟩, hcoe⟩
  have hsub : ((t - (a + 1 / 2) : ℝ) : UnitAddCircle) = 0 := by
    rw [AddCircle.coe_sub, hcoe, sub_self]
  rw [AddCircle.coe_eq_zero_iff] at hsub
  rcases hsub with ⟨n, hn⟩; simp only [zsmul_eq_mul, mul_one] at hn
  have hn_lt : n < 0 := by exact_mod_cast (by linarith : (n : ℝ) < 0)
  have hn_gt : -1 < n := by exact_mod_cast (by linarith : (-1 : ℝ) < (n : ℝ))
  omega

private lemma exists_extended_nested_arcFun {γ δ : ℝ} {φ : ArcFun κ} (hφ : φ.IsDelta γ)
    (hδ0 : 0 < δ) (hlt : δ < γ) (F : Finset κ) (hF : φ.support ⊆ F) :
    ∃ ϱ : ArcFun κ, ϱ.IsDelta δ ∧ ϱ.support = F ∧ ϱ.Le φ ∧
      ∀ α ∈ F, closure (ϱ α) ⊆ φ α := by
  classical
  have hδ1 : δ < 1 / 2 := lt_trans hlt hφ.2.1
  have hex : ∀ α ∈ F, ∃ V : Set UnitAddCircle, IsOpenArcOfLen δ V ∧ closure V ⊆ φ α := by
    intro α hα
    by_cases hαφ : α ∈ φ.support
    · exact exists_nested_isOpenArcOfLen (hφ.2.2 α hαφ) hδ0 hlt
    · rw [φ.apply_eq_univ_of_notMem_support hαφ]
      exact ⟨((↑) : ℝ → UnitAddCircle) '' Set.Ioo 0 δ,
        ⟨hδ0, 0, by rw [zero_add]⟩, Set.subset_univ _⟩
  choose V hV using fun α : F ↦ hex α.1 α.2
  let ϱ : ArcFun κ :=
    { toFun := fun α ↦ if hα : α ∈ F then V ⟨α, hα⟩ else Set.univ
      isOpenArc' := fun α ↦ by
        by_cases hα : α ∈ F
        · simp only [dite_eq_left hα]; exact (hV ⟨α, hα⟩).1.isOpenArc
        · simp only [dite_eq_right hα]; exact isOpenArc_univ
      finite_support' := F.finite_toSet.subset fun α hα ↦ by
        simp only [Set.mem_ofPred_eq] at hα
        by_contra hnot; exact hα (dite_eq_right hnot) }
  have hsupp : ϱ.support = F := by
    ext α; rw [ArcFun.mem_support_iff]
    by_cases hα : α ∈ F
    · simp only [ϱ, dite_eq_left hα]
      rcases (hV ⟨α, hα⟩).1 with ⟨_, a, hEq⟩
      rw [hEq]; exact iff_of_true (coe_image_Ioo_ne_univ_of_lt_half hδ1 a) hα
    · simp [ϱ, hα]
  have hdelta : ϱ.IsDelta δ := by
    refine ⟨hδ0, hδ1, fun α hα ↦ ?_⟩
    rw [hsupp] at hα
    simpa only [ϱ, dite_eq_left hα] using (hV ⟨α, hα⟩).1
  have hcl : ∀ α ∈ F, closure (ϱ α) ⊆ φ α := fun α hα ↦ by
    simpa only [ϱ, dite_eq_left hα] using (hV ⟨α, hα⟩).2
  have hle : ϱ.Le φ := fun α ↦ by
    by_cases hα : α ∈ F
    · exact Or.inr (hcl α hα)
    · have hnotφ : α ∉ φ.support := fun hm ↦ hα (hF hm)
      rw [φ.apply_eq_univ_of_notMem_support hnotφ]
      exact Or.inl (dite_eq_right hα)
  exact ⟨ϱ, hdelta, hsupp, hle, hcl⟩

private structure ArcStage (κ : Type*) (p : ℕ → Ultrafilter ℕ)
    (F_exh : ℕ → ℕ → Finset (ℕ → (κ →₀ ℚ))) (s : ℕ) where
  S : Fin (s + 1) → RationalStack κ
  delta : ℝ
  P_K : ℕ
  hPK_pos : 0 < P_K
  hdelta_pos : 0 < delta
  hdelta_PK : (P_K : ℝ) * delta ≤ 1 / (2 : ℝ) ^ (s + 1)
  hdelta_lt_half : delta < 1 / 2
  D : Finset κ
  B : Fin (s + 1) → Set ℕ
  hB_mem : ∀ k : Fin (s + 1), B k ∈ p k.1
  hB_sub_A : ∀ k : Fin (s + 1), B k ⊆ (S k).A
  gamma : Fin (s + 1) → ℕ → ℝ
  hgamma : ∀ (k : Fin (s + 1)), ∀ n ∈ B k, 0 < gamma k n ∧ gamma k n < 1 / 2
  hA_int : ∀ (k : Fin (s + 1)), ∀ n ∈ B k, ∀ f ∈ F_exh (s + 1) k.1,
    ∃ g : κ →₀ ℤ, intToRatFinsupp g = ((S k).K n : ℚ) • f n
  hsolve : ∀ (k : Fin (s + 1)), ∀ n ∈ B k,
    ∀ (U : (ℕ → (κ →₀ ℚ)) → Set UnitAddCircle),
    (∀ f ∈ F_exh (s + 1) k.1, IsOpenArcOfLen delta (U f)) →
    (∀ i : Fin (S k).k0, IsOpenArcOfLen delta (U (constSeq (chi ((S k).nu i))))) →
    ∀ (Γ : ArcFun κ), Γ.IsDelta delta → Γ.support ⊆ D →
    (∀ i : Fin (S k).k0, Γ ((S k).nu i) = U (constSeq (chi ((S k).nu i)))) →
    ∃ φ : ArcFun κ,
      φ.IsDelta (gamma k n) ∧
      (by classical exact
        φ.support ⊆ Γ.support ∪ (stackLayerUnion (S k)).biUnion fun g ↦ (g n).support) ∧
      (φ.scale ((S k).K n) (lt_of_lt_of_le Nat.zero_lt_two ((S k).hK_ge n))).Le Γ ∧
      ∀ f ∈ F_exh (s + 1) k.1, φ.eval (arcSolverIntScale (S k).K f n) ⊆ U f

private lemma buildArcStage_hstack {κ : Type*} [Nonempty κ]
    {p : ℕ → Ultrafilter ℕ} (hp_sel : ∀ n : ℕ, (p n).IsSelective)
    {F_seq : ℕ → Set (ℕ → (κ →₀ ℚ))}
    (hF_LI : ∀ n : ℕ, LinearIndependent ℚ
      (Sum.elim (fun f : F_seq n ↦ (f.1 : Filter.Germ (p n : Filter ℕ) (κ →₀ ℚ)))
        (fun μ : κ ↦ (constSeq (chi μ) : Filter.Germ (p n : Filter ℕ) (κ →₀ ℚ)))))
    {F_exh : ℕ → ℕ → Finset (ℕ → (κ →₀ ℚ))}
    (hF_sub : ∀ k n : ℕ, (F_exh k n : Set (ℕ → (κ →₀ ℚ))) ⊆ F_seq n)
    (s : ℕ) (k : Fin (s + 1)) :
    ∃ (S : RationalStack κ) (C_fam : Finset (ℕ → (κ →₀ ℚ)))
      (M N : (ℕ → (κ →₀ ℚ)) → (ℕ → (κ →₀ ℚ)) → ℤ),
      let A_fam : Finset (ℕ → (κ →₀ ℚ)) := by
        classical
        exact F_exh (s + 1) k.1 ∪
          Finset.univ.image (fun i : Fin S.k0 ↦ constSeq (chi (S.nu i)))
      S.A ⊆ Set.univ ∧ S.A ∈ p k.1 ∧
      (∀ n ∈ S.A, ∀ f ∈ A_fam, ∃ g : κ →₀ ℤ, intToRatFinsupp g = (S.K n : ℚ) • f n) ∧
      (∀ n ∈ S.A, ∀ h ∈ C_fam, ∃ g : κ →₀ ℤ, intToRatFinsupp g = (S.K n : ℚ) • h n) ∧
      (∀ h ∈ C_fam, ∃ g ∈ stackLayerUnion S, ∀ n ∈ S.A, arcSolverIntScale S.K h n = g n) ∧
      (∀ g ∈ stackLayerUnion S, ∃ h ∈ C_fam, ∀ n ∈ S.A, arcSolverIntScale S.K h n = g n) ∧
      Submodule.span ℚ
          (Set.range (fun f : A_fam ↦ (f.1 : Filter.Germ (p k.1 : Filter ℕ) (κ →₀ ℚ)))) =
        Submodule.span ℚ
          (Set.range (fun h : C_fam ↦ (h.1 : Filter.Germ (p k.1 : Filter ℕ) (κ →₀ ℚ)))) ∧
      (∀ c : A_fam → ℚ, (∀ n ∈ S.A, ∑ f : A_fam, c f • f.1 n = 0) → c = 0) ∧
      (∀ c : C_fam → ℚ, (∀ n ∈ S.A, ∑ h : C_fam, c h • h.1 n = 0) → c = 0) ∧
      (∀ n ∈ S.A, ∀ f ∈ A_fam, f n = ∑ h ∈ C_fam, (M f h : ℚ) • h n) ∧
      (∀ n ∈ S.A, ∀ h ∈ C_fam,
        h n = (1 / (S.T : ℚ) ^ 2) • ∑ f ∈ A_fam, (N h f : ℚ) • f n) := by
  classical
  let inc : F_exh (s + 1) k.1 → F_seq k.1 := fun f ↦ ⟨f.1, hF_sub (s + 1) k.1 f.2⟩
  have hinc_inj : Function.Injective inc := fun f₁ f₂ h ↦
    Subtype.ext (congrArg (Subtype.val : F_seq k.1 → _) h)
  have hli_sub : LinearIndependent ℚ
      (Sum.elim (fun f : F_exh (s + 1) k.1 ↦ (f.1 : Filter.Germ (p k.1 : Filter ℕ) (κ →₀ ℚ)))
        (fun μ : κ ↦ (constSeq (chi μ) : Filter.Germ (p k.1 : Filter ℕ) (κ →₀ ℚ)))) := by
    have h1 := (hF_LI k.1).comp (Sum.map inc id)
      (Sum.map_injective.mpr ⟨hinc_inj, Function.injective_id⟩)
    exact (show (Sum.elim
          (fun f : F_seq k.1 ↦ (f.1 : Filter.Germ (p k.1 : Filter ℕ) (κ →₀ ℚ)))
          (fun μ : κ ↦ (constSeq (chi μ) : Filter.Germ (p k.1 : Filter ℕ) (κ →₀ ℚ)))) ∘
        Sum.map inc id =
      Sum.elim (fun f : F_exh (s + 1) k.1 ↦ (f.1 : Filter.Germ (p k.1 : Filter ℕ) (κ →₀ ℚ)))
        (fun μ : κ ↦ (constSeq (chi μ) : Filter.Germ (p k.1 : Filter ℕ) (κ →₀ ℚ))) from
      funext fun x ↦ by cases x <;> rfl) ▸ h1
  exact prop_exists_rationalStack (hp_sel k.1) Filter.univ_mem (F_exh (s + 1) k.1) hli_sub

private lemma buildArcStage_solve_k {κ : Type*}
    (S : RationalStack κ) (C_fam : Finset (ℕ → (κ →₀ ℚ))) (D : Finset κ) (eps : ℝ)
    (hC_int : ∀ n ∈ S.A, ∀ h ∈ C_fam, ∃ g : κ →₀ ℤ, intToRatFinsupp g = (S.K n : ℚ) • h n)
    (hC_in_B : ∀ h ∈ C_fam, ∃ g ∈ stackLayerUnion S, ∀ n ∈ S.A, arcSolverIntScale S.K h n = g n)
    (hC_LI : ∀ c : C_fam → ℚ, (∀ n ∈ S.A, ∑ h : C_fam, c h • h.1 n = 0) → c = 0)
    (heps0 : 0 < eps) (heps1 : eps < 1 / 2) :
    ∃ (B_raw : Set ℕ) (γ : ℕ → ℝ),
      B_raw ⊆ S.A ∧ (S.A \ B_raw).Finite ∧
      (∀ n ∈ B_raw, 0 < γ n ∧ γ n < 1 / 2) ∧
      ∀ n ∈ B_raw, ∀ (W : C_fam → Set UnitAddCircle),
        (∀ h : C_fam, IsOpenArcOfLen eps (W h)) →
        ∀ (ψ : ArcFun κ), ψ.IsDelta eps →
        (∀ α ∈ ψ.support, α ∈ D ∧ ∀ i : Fin S.k0, S.nu i ≠ α) →
        ∃ φ : ArcFun κ,
          φ.IsDelta (γ n) ∧
          (∀ α ∈ φ.support,
            α ∈ ψ.support ∨ ∃ g ∈ stackLayerUnion S, α ∈ (g n).support) ∧
          (φ.scale (S.K n) (lt_of_lt_of_le Nat.zero_lt_two (S.hK_ge n))).Le ψ ∧
          ∀ h : C_fam, φ.eval (arcSolverIntScale S.K h.1 n) ⊆ W h := by
  classical
  obtain ⟨B_raw, γ, hBA, hfin, hγ, hsol⟩ :=
    prop_arcEquation_solve_linearIndep S hC_int hC_in_B hC_LI heps0 heps1 D
  refine ⟨B_raw, γ, hBA, hfin, hγ, fun n hn W hW ψ hψ hψ_cond ↦ ?_⟩
  obtain ⟨φ, hφ_del, hφ_supp, hφ_le, hφ_W⟩ := hsol n hn W hW ψ hψ hψ_cond
  refine ⟨φ, hφ_del, fun α hα ↦ ?_, hφ_le, hφ_W⟩
  have hmem := hφ_supp hα
  simp only [Finset.mem_union, Finset.mem_biUnion] at hmem
  exact hmem

private lemma buildArcStage_B_mem {p : Ultrafilter ℕ} (hp_sel : p.IsSelective)
    {A B_raw : Set ℕ} (hA_mem : A ∈ p) (hfin : (A \ B_raw).Finite) : B_raw ∈ p := by
  have hnot : A \ B_raw ∉ p :=
    (Ultrafilter.isFree_iff_notMem_of_finite p).mp hp_sel.isFree _ hfin
  have hc : (A \ B_raw)ᶜ ∈ p := Ultrafilter.compl_mem_iff_notMem.mpr hnot
  exact Filter.mem_of_superset (Filter.inter_mem hA_mem hc) fun n ⟨hnA, hnc⟩ ↦
    by_contra fun hnotB ↦ hnc ⟨hnA, hnotB⟩

private lemma buildArcStage_hsolve {κ : Type*}
    {F_exh : Finset (ℕ → (κ →₀ ℚ))}
    (S : RationalStack κ) (A_fam C_fam : Finset (ℕ → (κ →₀ ℚ)))
    (M_mat N_mat : (ℕ → (κ →₀ ℚ)) → (ℕ → (κ →₀ ℚ)) → ℤ)
    (D : Finset κ) (delta eps : ℝ) (B_raw : Set ℕ) (gamma : ℕ → ℝ)
    (hB_sub : B_raw ⊆ S.A)
    (hA_eq : A_fam = by
      classical
      exact F_exh ∪ Finset.univ.image (fun i : Fin S.k0 ↦ constSeq (chi (S.nu i))))
    (hA_int : ∀ n ∈ S.A, ∀ f ∈ A_fam,
      ∃ g : κ →₀ ℤ, intToRatFinsupp g = (S.K n : ℚ) • f n)
    (hC_int : ∀ n ∈ S.A, ∀ h ∈ C_fam, ∃ g : κ →₀ ℤ, intToRatFinsupp g = (S.K n : ℚ) • h n)
    (hLI_A : ∀ c : A_fam → ℚ, (∀ n ∈ S.A, ∑ f, c f • f.1 n = 0) → c = 0)
    (hM : ∀ n ∈ S.A, ∀ f ∈ A_fam, f n = ∑ h ∈ C_fam, (M_mat f h : ℚ) • h n)
    (hN : ∀ n ∈ S.A, ∀ h ∈ C_fam,
      h n = (1 / (S.T : ℚ) ^ 2) • ∑ f ∈ A_fam, (N_mat h f : ℚ) • f n)
    (hdelta0 : 0 < delta) (hdelta1 : delta < 1 / 2)
    (heps0 : 0 < eps) (heps_le : eps ≤ delta)
    (hrow_lt : ∀ f ∈ A_fam, (∑ h ∈ C_fam, |(M_mat f h : ℝ)|) * eps < delta)
    (hsol : ∀ n ∈ B_raw, ∀ (W : C_fam → Set UnitAddCircle),
      (∀ h : C_fam, IsOpenArcOfLen eps (W h)) →
      ∀ (ψ : ArcFun κ), ψ.IsDelta eps →
      (∀ α ∈ ψ.support, α ∈ D ∧ ∀ i : Fin S.k0, S.nu i ≠ α) →
      ∃ φ : ArcFun κ,
        φ.IsDelta (gamma n) ∧
        (∀ α ∈ φ.support, α ∈ ψ.support ∨ ∃ g ∈ stackLayerUnion S, α ∈ (g n).support) ∧
        (φ.scale (S.K n) (lt_of_lt_of_le Nat.zero_lt_two (S.hK_ge n))).Le ψ ∧
        ∀ h : C_fam, φ.eval (arcSolverIntScale S.K h.1 n) ⊆ W h) :
    ∀ n ∈ B_raw, ∀ (U : (ℕ → (κ →₀ ℚ)) → Set UnitAddCircle),
      (∀ f ∈ F_exh, IsOpenArcOfLen delta (U f)) →
      (∀ i : Fin S.k0, IsOpenArcOfLen delta (U (constSeq (chi (S.nu i))))) →
      ∀ (Γ : ArcFun κ), Γ.IsDelta delta → Γ.support ⊆ D →
      (∀ i : Fin S.k0, Γ (S.nu i) = U (constSeq (chi (S.nu i)))) →
      ∃ φ : ArcFun κ,
        φ.IsDelta (gamma n) ∧
        (by classical exact
          φ.support ⊆ Γ.support ∪ (stackLayerUnion S).biUnion fun g ↦ (g n).support) ∧
        (φ.scale (S.K n) (lt_of_lt_of_le Nat.zero_lt_two (S.hK_ge n))).Le Γ ∧
        ∀ f ∈ F_exh, φ.eval (arcSolverIntScale S.K f n) ⊆ U f := by
  classical
  subst hA_eq
  intro n hn U hUF hUnu Γ hΓ hΓ_D hΓ_nu
  have hnA : n ∈ S.A := hB_sub hn
  let A_fam : Finset (ℕ → (κ →₀ ℚ)) :=
    F_exh ∪ Finset.univ.image (fun i : Fin S.k0 ↦ constSeq (chi (S.nu i)))
  have hnu_mem : ∀ i : Fin S.k0, constSeq (chi (S.nu i)) ∈ A_fam :=
    fun i ↦ Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  let U_sub : A_fam → Set UnitAddCircle := fun f ↦ U f.1
  have hU_sub : ∀ f : A_fam, IsOpenArcOfLen delta (U_sub f) := fun f ↦ by
    rcases Finset.mem_union.mp f.2 with h1 | h2
    · exact hUF f.1 h1
    · rcases Finset.mem_image.mp h2 with ⟨i, _, hi⟩
      change IsOpenArcOfLen delta (U f.1)
      rw [← hi]
      exact hUnu i
  obtain ⟨W, hW, ψ, hψ_del, hψ_supp, hred⟩ :=
    prop_arcEquation_reduction S M_mat N_mat hA_int hC_int hM hN hLI_A hnu_mem
      hdelta0 hdelta1 heps0 heps_le (Or.inr hrow_lt) U_sub hU_sub Γ hΓ hΓ_nu
  have hψ_cond : ∀ α ∈ ψ.support, α ∈ D ∧ ∀ i : Fin S.k0, S.nu i ≠ α := by
    intro α hα
    rw [hψ_supp] at hα
    rcases Finset.mem_sdiff.mp hα with ⟨hαΓ, hα_not_nu⟩
    exact ⟨hΓ_D hαΓ, fun i hEq ↦ hα_not_nu (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, hEq⟩)⟩
  obtain ⟨φ, hφ_del, hφ_supp, hφ_le_ψ, hφ_W⟩ := hsol n hn W hW ψ hψ_del hψ_cond
  obtain ⟨hφ_le_Γ, hφ_U⟩ := hred n hnA φ ⟨hφ_le_ψ, hφ_W⟩
  refine ⟨φ, hφ_del, fun α hα ↦ ?_, hφ_le_Γ, fun f hf ↦ hφ_U ⟨f, Finset.mem_union_left _ hf⟩⟩
  rcases hφ_supp α hα with hαψ | ⟨g, hg, hαg⟩
  · exact Finset.mem_union_left _ (by rw [hψ_supp] at hαψ; exact Finset.sdiff_subset hαψ)
  · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨g, hg, hαg⟩)

private noncomputable def buildArcStage [Nonempty κ]
    {p : ℕ → Ultrafilter ℕ} (hp_sel : ∀ n : ℕ, (p n).IsSelective)
    {F_seq : ℕ → Set (ℕ → (κ →₀ ℚ))}
    (hF_LI : ∀ n : ℕ, LinearIndependent ℚ
      (Sum.elim (fun f : F_seq n ↦ (f.1 : Filter.Germ (p n : Filter ℕ) (κ →₀ ℚ)))
        (fun μ : κ ↦ (constSeq (chi μ) : Filter.Germ (p n : Filter ℕ) (κ →₀ ℚ)))))
    (d_int : κ →₀ ℤ) (ξ_target : ℕ → (ℕ → (κ →₀ ℚ)) → κ)
    {F_exh : ℕ → ℕ → Finset (ℕ → (κ →₀ ℚ))}
    (hF_sub : ∀ k n : ℕ, (F_exh k n : Set (ℕ → (κ →₀ ℚ))) ⊆ F_seq n)
    (C_exh : ℕ → Finset κ) (s : ℕ)
    (prev : ∀ r : ℕ, r < s → ArcStage κ p F_exh r) :
    { st : ArcStage κ p F_exh s //
      d_int.support ⊆ st.D ∧
      C_exh (s + 1) ⊆ st.D ∧
      (by classical exact ∀ k : Fin (s + 1), Finset.univ.image (st.S k).nu ⊆ st.D) ∧
      (by
        classical
        exact ∀ k : Fin (s + 1), (F_exh (s + 1) k.1).image (ξ_target k.1) ⊆ st.D) ∧
      (∀ (r : Fin s) (prev_st : ArcStage κ p F_exh r.1),
        prev_st = prev r.1 r.2 →
        prev_st.D ⊆ st.D ∧
        (∀ (l : Fin (r.1 + 1)) (t : ℕ), t < s + 1 →
          ∀ g ∈ stackLayerUnion (prev_st.S l), (g t).support ⊆ st.D) ∧
        (∀ (l : Fin (r.1 + 1)) (t : ℕ), t < s + 1 → t ∈ prev_st.B l →
          st.delta < prev_st.gamma l t)) ∧
      (∑ ξ ∈ d_int.support, (|d_int ξ| : ℝ)) * st.delta < 1 ∧
      st.P_K = ∏ r : Fin s, ∏ l : Fin (r.1 + 1), ∏ t ∈ Finset.range (s + 1),
        ((prev r.1 r.2).S l).K t } := by
  classical
  have hstack_k : ∀ k : Fin (s + 1), _ := fun k ↦
    buildArcStage_hstack hp_sel hF_LI hF_sub s k
  let S : Fin (s + 1) → RationalStack κ := fun k ↦ (hstack_k k).choose
  let C_fam : Fin (s + 1) → Finset (ℕ → (κ →₀ ℚ)) := fun k ↦ (hstack_k k).choose_spec.choose
  let M_mat : Fin (s + 1) → (ℕ → (κ →₀ ℚ)) → (ℕ → (κ →₀ ℚ)) → ℤ :=
    fun k ↦ (hstack_k k).choose_spec.choose_spec.choose
  let N_mat : Fin (s + 1) → (ℕ → (κ →₀ ℚ)) → (ℕ → (κ →₀ ℚ)) → ℤ :=
    fun k ↦ (hstack_k k).choose_spec.choose_spec.choose_spec.choose
  have hS_spec := fun k : Fin (s + 1) ↦
    (hstack_k k).choose_spec.choose_spec.choose_spec.choose_spec
  let D : Finset κ :=
    d_int.support ∪ C_exh (s + 1) ∪
      (Finset.univ.biUnion fun k : Fin (s + 1) ↦
        Finset.univ.image (S k).nu ∪ (F_exh (s + 1) k.1).image (ξ_target k.1)) ∪
      ((Finset.univ : Finset (Fin s)).biUnion fun r ↦
        let pst := prev r.1 r.2
        pst.D ∪ Finset.univ.biUnion fun l : Fin (r.1 + 1) ↦
          (Finset.range (s + 1)).biUnion fun t ↦
            (stackLayerUnion (pst.S l)).biUnion fun g ↦ (g t).support)
  let P_K : ℕ := ∏ r : Fin s, ∏ l : Fin (r.1 + 1), ∏ t ∈ Finset.range (s + 1),
    ((prev r.1 r.2).S l).K t
  have hPK_ge1 : 1 ≤ P_K := Finset.one_le_prod fun r _ ↦
    Finset.one_le_prod fun l _ ↦ Finset.one_le_prod fun t _ ↦
      le_trans (by decide : 1 ≤ 2) (((prev r.1 r.2).S l).hK_ge t)
  have hPK_pos : 0 < P_K := lt_of_lt_of_le Nat.zero_lt_one hPK_ge1
  let d_norm : ℝ := ∑ ξ ∈ d_int.support, (|d_int ξ| : ℝ)
  let base_cands : Finset ℝ := {1 / 4, 1 / (2 * (d_norm + 1))}
  let prev_cands : Finset ℝ :=
    (Finset.univ : Finset (Fin s)).biUnion fun r ↦
      let pst := prev r.1 r.2
      Finset.univ.biUnion fun l : Fin (r.1 + 1) ↦
        ((Finset.range (s + 1)).filter (· ∈ pst.B l)).image (pst.gamma l)
  let cands : Finset ℝ := base_cands ∪ prev_cands
  have hcands_ne : cands.Nonempty := ⟨1 / 4, by simp [cands, base_cands]⟩
  have hcands_pos : ∀ x ∈ cands, 0 < x := by
    intro x hx
    rcases Finset.mem_union.mp hx with hb | hp_mem
    · rcases Finset.mem_insert.mp hb with rfl | hb2
      · norm_num
      · rw [Finset.mem_singleton.mp hb2]
        have : 0 ≤ d_norm := Finset.sum_nonneg fun _ _ ↦ by positivity
        positivity
    · rcases Finset.mem_biUnion.mp hp_mem with ⟨r, _, h1⟩
      rcases Finset.mem_biUnion.mp h1 with ⟨l, _, h2⟩
      rcases Finset.mem_image.mp h2 with ⟨t, ht, rfl⟩
      exact ((prev r.1 r.2).hgamma l t (Finset.mem_filter.mp ht).2).1
  let min_prev : ℝ := cands.min' hcands_ne
  have hmin_pos : 0 < min_prev := (Finset.lt_min'_iff cands hcands_ne).mpr hcands_pos
  have hmin_le_quarter : min_prev ≤ 1 / 4 :=
    Finset.min'_le cands (1 / 4) (by simp [cands, base_cands])
  have hmin_le_d : min_prev ≤ 1 / (2 * (d_norm + 1)) :=
    Finset.min'_le cands _ (by simp [cands, base_cands])
  let factor : ℝ := (1 / (2 : ℝ) ^ (s + 1)) / (P_K : ℝ)
  have hPK_r_ge1 : (1 : ℝ) ≤ (P_K : ℝ) := by exact_mod_cast hPK_ge1
  have hPK_r_pos : (0 : ℝ) < (P_K : ℝ) := by positivity
  have hpow_pos : (0 : ℝ) < 1 / (2 : ℝ) ^ (s + 1) := by positivity
  have hfac_pos : 0 < factor := div_pos hpow_pos hPK_r_pos
  have hfac_lt_one : factor < 1 := by
    have h2 : (2 : ℝ) ≤ (2 : ℝ) ^ (s + 1) := by
      calc (2 : ℝ) = (2 : ℝ) ^ 1 := (pow_one 2).symm
        _ ≤ (2 : ℝ) ^ (s + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
    have hpow_le_half : 1 / (2 : ℝ) ^ (s + 1) ≤ 1 / 2 :=
      one_div_le_one_div_of_le (by norm_num) h2
    have hle : factor ≤ 1 / (2 : ℝ) ^ (s + 1) := div_le_self hpow_pos.le hPK_r_ge1
    linarith
  let delta : ℝ := factor * min_prev
  have hdelta_pos : 0 < delta := mul_pos hfac_pos hmin_pos
  have hdelta_lt_min : delta < min_prev := by nlinarith
  have hdelta_lt_half : delta < 1 / 2 := by linarith
  have hdelta_PK : (P_K : ℝ) * delta ≤ 1 / (2 : ℝ) ^ (s + 1) := by
    have hmul : (P_K : ℝ) * factor = 1 / (2 : ℝ) ^ (s + 1) := mul_div_cancel₀ _ hPK_r_pos.ne'
    calc (P_K : ℝ) * delta = ((P_K : ℝ) * factor) * min_prev := by dsimp only [delta]; ring
      _ = (1 / (2 : ℝ) ^ (s + 1)) * min_prev := by rw [hmul]
      _ ≤ (1 / (2 : ℝ) ^ (s + 1)) * 1 :=
          mul_le_mul_of_nonneg_left (by linarith) hpow_pos.le
      _ = 1 / (2 : ℝ) ^ (s + 1) := mul_one _
  have hd_norm_delta : d_norm * delta < 1 := by
    have hd_nn : 0 ≤ d_norm := Finset.sum_nonneg fun _ _ ↦ by positivity
    have hlt_d : delta < 1 / (2 * (d_norm + 1)) := lt_of_lt_of_le hdelta_lt_min hmin_le_d
    have hpos_den : 0 < 2 * (d_norm + 1) := by linarith
    have h1 : delta * (2 * (d_norm + 1)) < 1 := (lt_div_iff₀ hpos_den).mp hlt_d
    nlinarith
  let A_fam_k : ∀ k : Fin (s + 1), Finset (ℕ → (κ →₀ ℚ)) := fun k ↦
    F_exh (s + 1) k.1 ∪ Finset.univ.image (fun i : Fin (S k).k0 ↦ constSeq (chi ((S k).nu i)))
  let denom_k : Fin (s + 1) → ℝ := fun k ↦
    2 + ∑ f ∈ A_fam_k k, ∑ h ∈ C_fam k, |(M_mat k f h : ℝ)|
  let eps_k : Fin (s + 1) → ℝ := fun k ↦ delta / denom_k k
  have hdenom_ge2 : ∀ k : Fin (s + 1), 2 ≤ denom_k k := fun k ↦ by
    have hnn : 0 ≤ ∑ f ∈ A_fam_k k, ∑ h ∈ C_fam k, |(M_mat k f h : ℝ)| :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    dsimp only [denom_k]; linarith
  have heps_pos : ∀ k : Fin (s + 1), 0 < eps_k k := fun k ↦
    div_pos hdelta_pos (lt_of_lt_of_le zero_lt_two (hdenom_ge2 k))
  have heps_le : ∀ k : Fin (s + 1), eps_k k ≤ delta := fun k ↦
    div_le_self hdelta_pos.le (by linarith [hdenom_ge2 k])
  have heps_lt_half : ∀ k : Fin (s + 1), eps_k k < 1 / 2 := fun k ↦
    lt_of_le_of_lt (heps_le k) hdelta_lt_half
  have hsolve_k : ∀ k : Fin (s + 1), _ := fun k ↦
    buildArcStage_solve_k (S k) (C_fam k) D (eps_k k)
      (hS_spec k).2.2.2.1 (hS_spec k).2.2.2.2.1 (hS_spec k).2.2.2.2.2.2.2.2.1
      (heps_pos k) (heps_lt_half k)
  let B_raw : Fin (s + 1) → Set ℕ := fun k ↦ (hsolve_k k).choose
  let gamma : Fin (s + 1) → ℕ → ℝ := fun k ↦ (hsolve_k k).choose_spec.choose
  have hBraw_spec := fun k : Fin (s + 1) ↦ (hsolve_k k).choose_spec.choose_spec
  have hrow_lt : ∀ k : Fin (s + 1), ∀ f ∈ A_fam_k k,
      (∑ h ∈ C_fam k, |(M_mat k f h : ℝ)|) * eps_k k < delta := fun k f hf ↦ by
    have hle_sum : (∑ h ∈ C_fam k, |(M_mat k f h : ℝ)|) ≤
        ∑ f' ∈ A_fam_k k, ∑ h ∈ C_fam k, |(M_mat k f' h : ℝ)| :=
      Finset.single_le_sum (f := fun f' ↦ ∑ h ∈ C_fam k, |(M_mat k f' h : ℝ)|)
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) hf
    have hlt_den : (∑ h ∈ C_fam k, |(M_mat k f h : ℝ)|) < denom_k k := by
      dsimp only [denom_k]; linarith
    have hden_pos : 0 < denom_k k := lt_of_lt_of_le zero_lt_two (hdenom_ge2 k)
    calc (∑ h ∈ C_fam k, |(M_mat k f h : ℝ)|) * eps_k k
        < denom_k k * (delta / denom_k k) := mul_lt_mul_of_pos_right hlt_den (heps_pos k)
      _ = delta := mul_div_cancel₀ delta hden_pos.ne'
  let st : ArcStage κ p F_exh s :=
    { S := S
      delta := delta
      P_K := P_K
      hPK_pos := hPK_pos
      hdelta_pos := hdelta_pos
      hdelta_PK := hdelta_PK
      hdelta_lt_half := hdelta_lt_half
      D := D
      B := B_raw
      hB_mem := fun k ↦ buildArcStage_B_mem (hp_sel k.1) (hS_spec k).2.1 (hBraw_spec k).2.1
      hB_sub_A := fun k ↦ (hBraw_spec k).1
      gamma := gamma
      hgamma := fun k n hn ↦ (hBraw_spec k).2.2.1 n hn
      hA_int := fun k n hn f hf ↦
        (hS_spec k).2.2.1 n ((hBraw_spec k).1 hn) f (Finset.mem_union_left _ hf)
      hsolve := fun k ↦ buildArcStage_hsolve (S k) (A_fam_k k) (C_fam k) (M_mat k) (N_mat k)
        D delta (eps_k k) (B_raw k) (gamma k) (hBraw_spec k).1 rfl
        (hS_spec k).2.2.1 (hS_spec k).2.2.2.1
        (hS_spec k).2.2.2.2.2.2.2.1
        (hS_spec k).2.2.2.2.2.2.2.2.2.1 (hS_spec k).2.2.2.2.2.2.2.2.2.2
        hdelta_pos hdelta_lt_half (heps_pos k) (heps_le k) (hrow_lt k) (hBraw_spec k).2.2.2 }
  refine ⟨st, ?_, ?_, ?_, ?_, ?_, hd_norm_delta, rfl⟩
  · exact ((Finset.subset_union_left.trans Finset.subset_union_left).trans
      Finset.subset_union_left)
  · exact ((Finset.subset_union_right.trans Finset.subset_union_left).trans
      Finset.subset_union_left)
  · intro k α hα
    exact Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ k, Finset.mem_union_left _ hα⟩))
  · intro k α hα
    exact Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ k, Finset.mem_union_right _ hα⟩))
  · intro r prev_st hEq
    subst hEq
    refine ⟨?_, ?_, ?_⟩
    · intro α hα
      exact Finset.mem_union_right _
        (Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ r, Finset.mem_union_left _ hα⟩)
    · intro l t ht g hg α hα
      exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ r,
        Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨l, Finset.mem_univ l,
          Finset.mem_biUnion.mpr ⟨t, Finset.mem_range.mpr ht,
            Finset.mem_biUnion.mpr ⟨g, hg, hα⟩⟩⟩)⟩)
    · intro l t ht htB
      have hmem_c : (prev r.1 r.2).gamma l t ∈ cands :=
        Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ r,
          Finset.mem_biUnion.mpr ⟨l, Finset.mem_univ l,
            Finset.mem_image.mpr ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ht, htB⟩,
              rfl⟩⟩⟩)
      exact lt_of_lt_of_le hdelta_lt_min (Finset.min'_le cands _ hmem_c)

end ArcSequenceHelpers

section MainStackSequences

variable {κ : Type*}

/-- Construction of nested arc functions, strictly increasing selector indices, and factorial
divisible scaling products across a countable family of pairwise Rudin–Keisler incomparable
selective ultrafilters. -/
theorem lemma_stack_sequences
    {p : ℕ → Ultrafilter ℕ}
    (hp_sel : ∀ n : ℕ, (p n).IsSelective)
    (hp_inc : Ultrafilter.PairwiseRKIncomparable p)
    (F_seq : ℕ → Set (ℕ → (κ →₀ ℚ)))
    (hF_LI : ∀ n : ℕ, LinearIndependent ℚ
      (Sum.elim (fun f : F_seq n ↦ (f.1 : Filter.Germ (p n : Filter ℕ) (κ →₀ ℚ)))
        (fun μ : κ ↦ (constSeq (chi μ) : Filter.Germ (p n : Filter ℕ) (κ →₀ ℚ)))))
    {d : κ →₀ ℚ} (hd : d ≠ 0)
    (C : Set κ)
    (ξ_target : ℕ → (ℕ → (κ →₀ ℚ)) → κ)
    (F_exh : ℕ → ℕ → Finset (ℕ → (κ →₀ ℚ)))
    (hF_mono : ∀ n : ℕ, Monotone (fun k ↦ F_exh k n))
    (hF_union : ∀ n : ℕ, (⋃ k : ℕ, (F_exh k n : Set (ℕ → (κ →₀ ℚ)))) = F_seq n)
    (C_exh : ℕ → Finset κ)
    (hC_mono : Monotone C_exh)
    (hC_union : (⋃ n : ℕ, (C_exh n : Set κ)) = C)
    (hC_exh_supp : ∀ (n i k : ℕ), i ≤ n + 1 → k ≤ n + 1 →
      ∀ f ∈ F_exh (n + 1) i, (f k).support ⊆ C_exh n) :
    ∃ (i_seq r_seq b_seq Q_ext : ℕ → ℕ) (varrho : ℕ → ArcFun κ),
      StrictMono i_seq ∧
      (∀ n : ℕ, 0 < i_seq n) ∧
      StrictMono b_seq ∧
      (∀ n : ℕ, 0 < b_seq n) ∧
      (∀ n : ℕ, {b_seq k | k ∈ r_seq ⁻¹' {n}} ∈ p n) ∧
      Q_ext 0 = 1 ∧
      (∀ n : ℕ, 0 < Q_ext n) ∧
      (∀ n : ℕ, Nat.factorial n ∣ Q_ext (n + 1)) ∧
      (∀ n : ℕ, Q_ext n ∣ Q_ext (n + 1)) ∧
      (0 : UnitAddCircle) ∉ closure ((varrho 0).eval (ratClearDenom d)) ∧
      d.support ⊆ (varrho 0).support ∧
      C ⊆ (⋃ n : ℕ, ((varrho n).support : Set κ)) ∧
      (∀ n : ℕ,
        (by classical exact (varrho n).support ∪ C_exh (i_seq (n + 1))) ⊆
          (varrho (n + 1)).support) ∧
      (∀ n : ℕ, ∀ f ∈ F_exh (i_seq n) (r_seq n),
        ξ_target (r_seq n) f ∈ (varrho n).support ∧
        (f (b_seq n)).support ⊆ (varrho (n + 1)).support) ∧
      (∀ {m' m : ℕ}, m' ≤ m → ∀ ξ ∈ (varrho (m + 1)).support,
        ∃ len : ℝ, len ≤ 1 / (2 : ℝ) ^ (i_seq m) ∧
          IsOpenArcOfLen len ((Q_ext (m + 1) / Q_ext m') • varrho (m + 1) ξ) ∧
          closure ((Q_ext (m + 1) / Q_ext m') • varrho (m + 1) ξ) ⊆ varrho m' ξ) ∧
      (∀ (m : ℕ), ∀ f ∈ F_exh (i_seq m) (r_seq m),
        ∃ g : κ →₀ ℤ,
          intToRatFinsupp g = ((Q_ext (m + 1) / Q_ext m : ℕ) : ℚ) • f (b_seq m) ∧
          (varrho (m + 1)).eval g ⊆ varrho m (ξ_target (r_seq m) f)) ∧
      (∀ {m' m : ℕ}, m' ≤ m → ∀ f ∈ F_exh (i_seq m) (r_seq m),
        ∃ g' : κ →₀ ℤ,
          intToRatFinsupp g' = ((Q_ext (m + 1) / Q_ext m' : ℕ) : ℚ) • f (b_seq m) ∧
          (varrho (m + 1)).eval g' ⊆ varrho m' (ξ_target (r_seq m) f)) := by
  classical
  obtain ⟨ξ_d, _⟩ := Finsupp.support_nonempty_iff.mpr hd
  have : Nonempty κ := ⟨ξ_d⟩
  let d_int : κ →₀ ℤ := ratClearDenom d
  have hd_int_ne : d_int ≠ 0 := ratClearDenom_ne_zero_of_ne_zero hd
  have hd_int_supp : d_int.support = d.support := ratClearDenom_support d
  have hF_sub : ∀ k n : ℕ, (F_exh k n : Set (ℕ → (κ →₀ ℚ))) ⊆ F_seq n := fun k n ↦ by
    rw [← hF_union n]; intro x hx; exact Set.mem_iUnion.mpr ⟨k, hx⟩
  let stageFn : ∀ s : ℕ, ArcStage κ p F_exh s :=
    Nat.lt_wfRel.wf.fix fun s prev ↦
      (buildArcStage hp_sel hF_LI d_int ξ_target hF_sub C_exh s prev).1
  have hstage_eq : ∀ s : ℕ, stageFn s =
      (buildArcStage hp_sel hF_LI d_int ξ_target hF_sub C_exh s
        (fun r _ ↦ stageFn r)).1 := fun s ↦
    Nat.lt_wfRel.wf.fix_eq _ s
  have hstage_props := fun s : ℕ ↦
    (buildArcStage hp_sel hF_LI d_int ξ_target hF_sub C_exh s (fun r _ ↦ stageFn r)).2
  -- Extract diagonal sequences `a j` and disjoint intervals `I j`.
  let B_diag : ℕ → ℕ → Set ℕ := fun j n ↦
    if hj : j < n then (stageFn (n - 1)).B ⟨j, by omega⟩ else Set.univ
  have hB_diag_mem : ∀ j n : ℕ, B_diag j n ∈ p j := fun j n ↦ by
    dsimp only [B_diag]; split_ifs with hj
    · exact (stageFn (n - 1)).hB_mem ⟨j, by omega⟩
    · exact Filter.univ_mem
  choose a_seq ha_mono ha_range ha_spec using fun j : ℕ ↦
    (hp_sel j).exists_strictMono_gt_mem (hB_diag_mem j)
  obtain ⟨I_raw, hI_disj_raw, hI_mem_raw, hIcc_disj⟩ :=
    Ultrafilter.exists_disjoint_Icc_of_pairwiseRKIncomparable_isSelective
      hp_sel hp_inc ha_mono ha_range (fun j k ↦ (ha_spec j k).1)
  let I_fam : ℕ → Set ℕ := fun j ↦ I_raw j \ Set.Iic j
  have hI_disj : Pairwise (Function.onFun Disjoint I_fam) := fun j₁ j₂ hne ↦
    (hI_disj_raw hne).mono Set.sdiff_subset Set.sdiff_subset
  have hI_img_mem : ∀ j : ℕ, (a_seq j) '' (I_fam j) ∈ p j := fun j ↦ by
    have hfin : ((a_seq j) '' (Set.Iic j)).Finite := (Set.finite_Iic j).image (a_seq j)
    have hnot : (a_seq j) '' (Set.Iic j) ∉ p j :=
      (Ultrafilter.isFree_iff_notMem_of_finite (p j)).mp (hp_sel j).isFree _ hfin
    have hc : ((a_seq j) '' (Set.Iic j))ᶜ ∈ p j := Ultrafilter.compl_mem_iff_notMem.mpr hnot
    refine Filter.mem_of_superset (Filter.inter_mem (hI_mem_raw j) hc) ?_
    rintro _ ⟨⟨k, hkI, rfl⟩, hnot_le⟩
    refine ⟨k, ⟨hkI, fun hkj ↦ hnot_le ⟨k, hkj, rfl⟩⟩, rfl⟩
  let U_I : Set ℕ := ⋃ j : ℕ, I_fam j
  have hU_I_inf : U_I.Infinite := by
    have hI0_inf : (I_fam 0).Infinite := fun hfin ↦
      (Ultrafilter.isFree_iff_notMem_of_finite (p 0)).mp (hp_sel 0).isFree
        ((a_seq 0) '' (I_fam 0)) (hfin.image (a_seq 0)) (hI_img_mem 0)
    exact hI0_inf.mono (Set.subset_iUnion I_fam 0)
  let i_seq : ℕ → ℕ := Nat.nth (· ∈ U_I)
  have hi_mono : StrictMono i_seq := Nat.nth_strictMono hU_I_inf
  have hi_mem : ∀ m : ℕ, i_seq m ∈ U_I := fun m ↦ Nat.nth_mem_of_infinite hU_I_inf m
  have hi_range : Set.range i_seq = U_I := Nat.range_nth_of_infinite hU_I_inf
  let r_seq : ℕ → ℕ := fun m ↦ (Set.mem_iUnion.mp (hi_mem m)).choose
  have hr_mem : ∀ m : ℕ, i_seq m ∈ I_fam (r_seq m) :=
    fun m ↦ (Set.mem_iUnion.mp (hi_mem m)).choose_spec
  have hr_lt_i : ∀ m : ℕ, r_seq m < i_seq m := fun m ↦
    Nat.lt_of_not_ge (hr_mem m).2
  have hi_pos : ∀ m : ℕ, 0 < i_seq m := fun m ↦ lt_of_le_of_lt (Nat.zero_le _) (hr_lt_i m)
  let b_seq : ℕ → ℕ := fun m ↦ a_seq (r_seq m) (i_seq m)
  have hi_lt_b : ∀ m : ℕ, i_seq m < b_seq m := fun m ↦ (ha_spec (r_seq m) (i_seq m)).1
  have hb_pos : ∀ m : ℕ, 0 < b_seq m := fun m ↦ lt_trans (hi_pos m) (hi_lt_b m)
  have hb_lt_next_i : ∀ m : ℕ, b_seq m < i_seq (m + 1) := fun m ↦ by
    by_contra! hle
    have hilt : i_seq m < i_seq (m + 1) := hi_mono (Nat.lt_succ_self m)
    have hne : (r_seq m, i_seq m) ≠ (r_seq (m + 1), i_seq (m + 1)) :=
      fun hEq ↦ hilt.ne (congrArg Prod.snd hEq)
    have hdisj := hIcc_disj (r_seq m) (r_seq (m + 1)) (i_seq m) (i_seq (m + 1))
      (hr_mem m).1 (hr_mem (m + 1)).1 hne
    exact Set.disjoint_left.mp hdisj ⟨hilt.le, hle⟩ ⟨le_rfl, (hi_lt_b (m + 1)).le⟩
  have hb_mono : StrictMono b_seq :=
    strictMono_nat_of_lt_succ fun m ↦ lt_trans (hb_lt_next_i m) (hi_lt_b (m + 1))
  have hb_preimage_mem : ∀ j : ℕ, {b_seq k | k ∈ r_seq ⁻¹' {j}} ∈ p j := fun j ↦ by
    refine Filter.mem_of_superset (hI_img_mem j) ?_
    rintro _ ⟨n, hnI, rfl⟩
    have hnU : n ∈ Set.range i_seq := hi_range.symm ▸ Set.mem_iUnion.mpr ⟨j, hnI⟩
    rcases hnU with ⟨k, hk_eq⟩
    have hrk : r_seq k = j := by
      by_contra hne
      exact Set.disjoint_left.mp (hI_disj hne) (hr_mem k) (hk_eq ▸ hnI)
    exact ⟨k, hrk, by dsimp only [b_seq]; rw [hrk, hk_eq]⟩
  -- Stage aliases along `(i_seq m - 1, r_seq m)`.
  let s_idx : ℕ → ℕ := fun m ↦ i_seq m - 1
  have hs_succ : ∀ m : ℕ, s_idx m + 1 = i_seq m := fun m ↦ Nat.sub_add_cancel (hi_pos m)
  have hs_mono : StrictMono s_idx := fun m₁ m₂ hlt ↦ by
    dsimp only [s_idx]
    have h := hi_mono hlt; have h1 := hi_pos m₁; have h2 := hi_pos m₂; omega
  let rk : ∀ m : ℕ, Fin (s_idx m + 1) := fun m ↦ ⟨r_seq m, (hs_succ m).symm ▸ hr_lt_i m⟩
  let S_step : ∀ m : ℕ, RationalStack κ := fun m ↦ (stageFn (s_idx m)).S (rk m)
  let K_step : ℕ → ℕ := fun m ↦ (S_step m).K (b_seq m)
  have hK_step_ge2 : ∀ m : ℕ, 2 ≤ K_step m := fun m ↦ (S_step m).hK_ge (b_seq m)
  have hK_step_pos : ∀ m : ℕ, 0 < K_step m := fun m ↦ lt_of_lt_of_le Nat.zero_lt_two (hK_step_ge2 m)
  have hb_in_B : ∀ m : ℕ, b_seq m ∈ (stageFn (s_idx m)).B (rk m) := fun m ↦ by
    have hmem := (ha_spec (r_seq m) (i_seq m)).2
    dsimp only [B_diag] at hmem
    rwa [dite_eq_left (hr_lt_i m)] at hmem
  have hF_distinct_nu : ∀ (m : ℕ), ∀ f ∈ F_exh (i_seq m) (r_seq m),
      ∀ i : Fin (S_step m).k0, f ≠ constSeq (chi ((S_step m).nu i)) := by
    intro m f hf i hEq
    have hf_seq : f ∈ F_seq (r_seq m) := hF_sub (i_seq m) (r_seq m) hf
    have hinj := (hF_LI (r_seq m)).injective
    have h1 : Sum.elim
        (fun g : F_seq (r_seq m) ↦ (g.1 : Filter.Germ (p (r_seq m) : Filter ℕ) (κ →₀ ℚ)))
        (fun μ : κ ↦ (constSeq (chi μ) : Filter.Germ (p (r_seq m) : Filter ℕ) (κ →₀ ℚ)))
        (Sum.inl ⟨f, hf_seq⟩) =
      Sum.elim
        (fun g : F_seq (r_seq m) ↦ (g.1 : Filter.Germ (p (r_seq m) : Filter ℕ) (κ →₀ ℚ)))
        (fun μ : κ ↦ (constSeq (chi μ) : Filter.Germ (p (r_seq m) : Filter ℕ) (κ →₀ ℚ)))
        (Sum.inr ((S_step m).nu i)) :=
      congrArg (Filter.Germ.ofFun (l := (p (r_seq m) : Filter ℕ))) hEq
    exact Sum.inl_ne_inr (hinj h1)
  -- Helper unpacking `hstage_props s` through `hstage_eq s`.
  have hD_d : ∀ s : ℕ, d_int.support ⊆ (stageFn s).D := fun s ↦ by
    rw [hstage_eq s]; exact (hstage_props s).1
  have hD_C : ∀ s : ℕ, C_exh (s + 1) ⊆ (stageFn s).D := fun s ↦ by
    rw [hstage_eq s]; exact (hstage_props s).2.1
  have hD_nu : ∀ (s : ℕ) (k : Fin (s + 1)),
      Finset.univ.image ((stageFn s).S k).nu ⊆ (stageFn s).D := fun s k ↦ by
    rw [hstage_eq s]; exact (hstage_props s).2.2.1 k
  have hD_xi : ∀ (s : ℕ) (k : Fin (s + 1)),
      (F_exh (s + 1) k.1).image (ξ_target k.1) ⊆ (stageFn s).D := fun s k ↦ by
    rw [hstage_eq s]; exact (hstage_props s).2.2.2.1 k
  have hD_prev : ∀ {r s : ℕ} (hrs : r < s), (stageFn r).D ⊆ (stageFn s).D :=
    fun {r s} hrs ↦ by
      rw [hstage_eq s]; exact ((hstage_props s).2.2.2.2.1 ⟨r, hrs⟩ (stageFn r) rfl).1
  have hD_layer : ∀ {r s : ℕ} (hrs : r < s) (l : Fin (r + 1)) {t : ℕ} (ht : t < s + 1),
      ∀ g ∈ stackLayerUnion ((stageFn r).S l), (g t).support ⊆ (stageFn s).D :=
    fun {r s} hrs l {t} ht g hg ↦ by
      rw [hstage_eq s]
      exact ((hstage_props s).2.2.2.2.1 ⟨r, hrs⟩ (stageFn r) rfl).2.1 l t ht g hg
  have hdelta_lt_gamma : ∀ {r s : ℕ} (hrs : r < s) (l : Fin (r + 1)) {t : ℕ}
      (ht : t < s + 1) (htB : t ∈ (stageFn r).B l),
      (stageFn s).delta < (stageFn r).gamma l t :=
    fun {r s} hrs l {t} ht htB ↦ by
      rw [hstage_eq s]
      exact ((hstage_props s).2.2.2.2.1 ⟨r, hrs⟩ (stageFn r) rfl).2.2 l t ht htB
  have hd_norm_s0 : (∑ ξ ∈ d_int.support, (|d_int ξ| : ℝ)) * (stageFn (s_idx 0)).delta < 1 := by
    rw [hstage_eq (s_idx 0)]; exact (hstage_props (s_idx 0)).2.2.2.2.2.1
  have hPK_eq : ∀ s : ℕ, (stageFn s).P_K =
      ∏ r : Fin s, ∏ l : Fin (r.1 + 1), ∏ t ∈ Finset.range (s + 1),
        ((stageFn r.1).S l).K t := fun s ↦ by
    rw [hstage_eq s]; exact (hstage_props s).2.2.2.2.2.2
  -- Construct `(ϱ_m, φ_m)` recursively over `m : ℕ`.
  let StepState : ℕ → Type _ := fun m ↦
    { p_st : ArcFun κ × ArcFun κ //
      p_st.1.IsDelta (stageFn (s_idx m)).delta ∧
      p_st.1.support ⊆ (stageFn (s_idx m)).D ∧
      C_exh (i_seq m) ⊆ p_st.1.support ∧
      (F_exh (i_seq m) (r_seq m)).image (ξ_target (r_seq m)) ⊆ p_st.1.support ∧
      p_st.2.IsDelta ((stageFn (s_idx m)).gamma (rk m) (b_seq m)) ∧
      p_st.2.support ⊆ p_st.1.support ∪
        (stackLayerUnion (S_step m)).biUnion (fun g ↦ (g (b_seq m)).support) ∧
      (p_st.2.scale (K_step m) (hK_step_pos m)).Le p_st.1 ∧
      ∀ f ∈ F_exh (i_seq m) (r_seq m),
        p_st.2.eval (arcSolverIntScale (S_step m).K f (b_seq m)) ⊆
          p_st.1 (ξ_target (r_seq m) f) }
  have hsolve_step : ∀ (m : ℕ) (ϱ : ArcFun κ),
      ϱ.IsDelta (stageFn (s_idx m)).delta →
      ϱ.support ⊆ (stageFn (s_idx m)).D →
      Finset.univ.image (S_step m).nu ⊆ ϱ.support →
      (F_exh (i_seq m) (r_seq m)).image (ξ_target (r_seq m)) ⊆ ϱ.support →
      ∃ φ : ArcFun κ,
        φ.IsDelta ((stageFn (s_idx m)).gamma (rk m) (b_seq m)) ∧
        φ.support ⊆ ϱ.support ∪
          (stackLayerUnion (S_step m)).biUnion (fun g ↦ (g (b_seq m)).support) ∧
        (φ.scale (K_step m) (hK_step_pos m)).Le ϱ ∧
        ∀ f ∈ F_exh (i_seq m) (r_seq m),
          φ.eval (arcSolverIntScale (S_step m).K f (b_seq m)) ⊆
            ϱ (ξ_target (r_seq m) f) := by
    intro m ϱ hϱ_del hϱ_D hϱ_nu hϱ_xi
    let U_m : (ℕ → (κ →₀ ℚ)) → Set UnitAddCircle := fun f ↦
      if hnu : ∃ i : Fin (S_step m).k0, f = constSeq (chi ((S_step m).nu i))
      then ϱ ((S_step m).nu hnu.choose)
      else ϱ (ξ_target (r_seq m) f)
    have hU_m_F : ∀ f ∈ F_exh (s_idx m + 1) (rk m).1,
        IsOpenArcOfLen (stageFn (s_idx m)).delta (U_m f) := by
      intro f hf
      have hf' : f ∈ F_exh (i_seq m) (r_seq m) := by
        change f ∈ F_exh (s_idx m + 1) (r_seq m) at hf
        rwa [hs_succ m] at hf
      have hnot_nu : ¬ ∃ i : Fin (S_step m).k0, f = constSeq (chi ((S_step m).nu i)) :=
        fun ⟨i, hi⟩ ↦ hF_distinct_nu m f hf' i hi
      simp only [U_m, dite_eq_right hnot_nu]
      exact hϱ_del.2.2 _ (hϱ_xi (Finset.mem_image_of_mem _ hf'))
    have hϱ_nu_eq : ∀ i : Fin (S_step m).k0,
        ϱ ((S_step m).nu i) = U_m (constSeq (chi ((S_step m).nu i))) := by
      intro i
      have hex : ∃ j : Fin (S_step m).k0,
          constSeq (chi ((S_step m).nu i)) = constSeq (chi ((S_step m).nu j)) := ⟨i, rfl⟩
      dsimp only [U_m]; rw [dite_eq_left hex]
      have hij : hex.choose = i := by
        have hval := DFunLike.congr_fun (congrFun hex.choose_spec 0) ((S_step m).nu i)
        simp only [constSeq_apply] at hval
        by_contra hne
        have h0 : chi ((S_step m).nu hex.choose) ((S_step m).nu i) = 0 := by
          have hne_nu : (S_step m).nu hex.choose ≠ (S_step m).nu i :=
            fun hEq ↦ hne ((S_step m).prop_ii_nu hEq)
          change Finsupp.single ((S_step m).nu hex.choose) (1 : ℚ) ((S_step m).nu i) = 0
          simp [hne_nu]
        have h1 : chi ((S_step m).nu i) ((S_step m).nu i) = 1 := Finsupp.single_eq_same
        rw [h1, h0] at hval; exact one_ne_zero hval
      rw [hij]
    have hU_m_nu : ∀ i : Fin (S_step m).k0,
        IsOpenArcOfLen (stageFn (s_idx m)).delta (U_m (constSeq (chi ((S_step m).nu i)))) := by
      intro i
      rw [← hϱ_nu_eq i]
      exact hϱ_del.2.2 _ (hϱ_nu (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
    obtain ⟨φ, hφ_del, hφ_supp, hφ_le, hφ_eval⟩ :=
      (stageFn (s_idx m)).hsolve (rk m) (b_seq m) (hb_in_B m)
        U_m hU_m_F hU_m_nu ϱ hϱ_del hϱ_D hϱ_nu_eq
    refine ⟨φ, hφ_del, hφ_supp, hφ_le, fun f hf ↦ ?_⟩
    have hf' : f ∈ F_exh (s_idx m + 1) (rk m).1 := by
      change f ∈ F_exh (s_idx m + 1) (r_seq m); rwa [hs_succ m]
    have hnot_nu : ¬ ∃ i : Fin (S_step m).k0, f = constSeq (chi ((S_step m).nu i)) :=
      fun ⟨i, hi⟩ ↦ hF_distinct_nu m f hf i hi
    have hUf : U_m f = ϱ (ξ_target (r_seq m) f) := dite_eq_right hnot_nu
    exact hUf ▸ hφ_eval f hf'
  -- Base step `m = 0`:
  let F_init : Finset κ :=
    d_int.support ∪ C_exh (i_seq 0) ∪ Finset.univ.image (S_step 0).nu ∪
      (F_exh (i_seq 0) (r_seq 0)).image (ξ_target (r_seq 0))
  have hF_init_D : F_init ⊆ (stageFn (s_idx 0)).D := by
    refine Finset.union_subset (Finset.union_subset (Finset.union_subset (hD_d _) ?_)
      (hD_nu (s_idx 0) (rk 0))) ?_
    · rw [← hs_succ 0]; exact hD_C (s_idx 0)
    · have h := hD_xi (s_idx 0) (rk 0)
      change (F_exh (s_idx 0 + 1) (r_seq 0)).image (ξ_target (r_seq 0)) ⊆
        (stageFn (s_idx 0)).D at h
      rwa [hs_succ 0] at h
  obtain ⟨ϱ₀, hϱ₀_del, hϱ₀_supp, hϱ₀_zero⟩ :=
    exists_deltaArcFun_zero_notMem_closure hd_int_ne F_init
      (((Finset.subset_union_left.trans Finset.subset_union_left).trans Finset.subset_union_left))
      (stageFn (s_idx 0)).hdelta_pos (stageFn (s_idx 0)).hdelta_lt_half hd_norm_s0
  obtain ⟨φ₀, hφ₀_del, hφ₀_supp, hφ₀_le, hφ₀_eval⟩ :=
    hsolve_step 0 ϱ₀ hϱ₀_del (hϱ₀_supp ▸ hF_init_D)
      (hϱ₀_supp ▸ (Finset.subset_union_right.trans Finset.subset_union_left))
      (hϱ₀_supp ▸ Finset.subset_union_right)
  let baseState : StepState 0 :=
    ⟨(ϱ₀, φ₀), hϱ₀_del, hϱ₀_supp ▸ hF_init_D,
      hϱ₀_supp ▸ ((Finset.subset_union_right.trans Finset.subset_union_left).trans
        Finset.subset_union_left),
      hϱ₀_supp ▸ Finset.subset_union_right, hφ₀_del, hφ₀_supp, hφ₀_le, hφ₀_eval⟩
  -- Inductive step `m ↦ m + 1`:
  have hnextState : ∀ m : ℕ,
      ∀ st_m : StepState m,
      { st_next : StepState (m + 1) //
        st_next.1.1.Le st_m.1.2 ∧
        st_m.1.1.support ∪ C_exh (i_seq (m + 1)) ⊆ st_next.1.1.support ∧
        ∀ α ∈ st_next.1.1.support, closure (st_next.1.1 α) ⊆ st_m.1.2 α } :=
    fun m st_m ↦ by
      have hs_lt : s_idx m < s_idx (m + 1) := hs_mono (Nat.lt_succ_self m)
      have hb_lt_s1 : b_seq m < s_idx (m + 1) + 1 := by
        rw [hs_succ (m + 1)]; exact hb_lt_next_i m
      obtain ⟨-, hst_D, -, -, hst_φ_del, hst_φ_supp, -, -⟩ := st_m.2
      have hφm_D : st_m.1.2.support ⊆ (stageFn (s_idx (m + 1))).D := by
        refine hst_φ_supp.trans (Finset.union_subset (hst_D.trans (hD_prev hs_lt)) ?_)
        intro α hα
        rcases Finset.mem_biUnion.mp hα with ⟨g, hg, hαg⟩
        exact hD_layer hs_lt (rk m) hb_lt_s1 g hg hαg
      let F_next : Finset κ :=
        st_m.1.2.support ∪ st_m.1.1.support ∪ C_exh (i_seq (m + 1)) ∪
          Finset.univ.image (S_step (m + 1)).nu ∪
          (F_exh (i_seq (m + 1)) (r_seq (m + 1))).image (ξ_target (r_seq (m + 1)))
      have hF_next_D : F_next ⊆ (stageFn (s_idx (m + 1))).D := by
        refine Finset.union_subset (Finset.union_subset (Finset.union_subset
          (Finset.union_subset hφm_D (hst_D.trans (hD_prev hs_lt))) ?_)
          (hD_nu (s_idx (m + 1)) (rk (m + 1)))) ?_
        · rw [← hs_succ (m + 1)]; exact hD_C (s_idx (m + 1))
        · have h := hD_xi (s_idx (m + 1)) (rk (m + 1))
          change (F_exh (s_idx (m + 1) + 1) (r_seq (m + 1))).image
            (ξ_target (r_seq (m + 1))) ⊆ (stageFn (s_idx (m + 1))).D at h
          rwa [hs_succ (m + 1)] at h
      have hdel_lt : (stageFn (s_idx (m + 1))).delta <
          (stageFn (s_idx m)).gamma (rk m) (b_seq m) :=
        hdelta_lt_gamma hs_lt (rk m) hb_lt_s1 (hb_in_B m)
      have hext := exists_extended_nested_arcFun hst_φ_del
        (stageFn (s_idx (m + 1))).hdelta_pos hdel_lt F_next
        ((((Finset.subset_union_left.trans Finset.subset_union_left).trans
          Finset.subset_union_left).trans Finset.subset_union_left))
      let ϱ_next := hext.choose
      obtain ⟨hϱ_del, hϱ_supp, hϱ_le, hϱ_cl⟩ := hext.choose_spec
      have hsol := hsolve_step (m + 1) ϱ_next hϱ_del (hϱ_supp ▸ hF_next_D)
        (hϱ_supp ▸ (Finset.subset_union_right.trans Finset.subset_union_left))
        (hϱ_supp ▸ Finset.subset_union_right)
      let φ_next := hsol.choose
      obtain ⟨hφ_del, hφ_supp, hφ_le, hφ_eval⟩ := hsol.choose_spec
      refine ⟨⟨(ϱ_next, φ_next), hϱ_del, hϱ_supp ▸ hF_next_D,
        hϱ_supp ▸ ((Finset.subset_union_right.trans Finset.subset_union_left).trans
          Finset.subset_union_left),
        hϱ_supp ▸ Finset.subset_union_right, hφ_del, hφ_supp, hφ_le, hφ_eval⟩, hϱ_le, ?_, ?_⟩
      · rw [hϱ_supp]
        exact Finset.union_subset
          (((Finset.subset_union_right.trans Finset.subset_union_left).trans
            Finset.subset_union_left).trans Finset.subset_union_left)
          ((Finset.subset_union_right.trans Finset.subset_union_left).trans
            Finset.subset_union_left)
      · intro α hα; rw [hϱ_supp] at hα; exact hϱ_cl α hα
  let seqState : ∀ m : ℕ, StepState m :=
    Nat.rec baseState fun m prev_m ↦ (hnextState m prev_m).1
  let varrho : ℕ → ArcFun κ := fun m ↦ (seqState m).1.1
  let phi_sol : ℕ → ArcFun κ := fun m ↦ (seqState m).1.2
  have hvarrho_le_phi : ∀ m : ℕ, (varrho (m + 1)).Le (phi_sol m) :=
    fun m ↦ (hnextState m (seqState m)).2.1
  have hvarrho_supp_step : ∀ m : ℕ,
      (varrho m).support ∪ C_exh (i_seq (m + 1)) ⊆ (varrho (m + 1)).support :=
    fun m ↦ (hnextState m (seqState m)).2.2.1
  have hvarrho_cl_step : ∀ m : ℕ, ∀ α ∈ (varrho (m + 1)).support,
      closure (varrho (m + 1) α) ⊆ phi_sol m α :=
    fun m ↦ (hnextState m (seqState m)).2.2.2
  -- Define `Q_ext` with `Q_ext 0 = 1` and `Q_ext (m + 1) = ∏ k ∈ range (m + 1), K_step k`.
  let Q_ext : ℕ → ℕ := fun n ↦ ∏ k ∈ Finset.range n, K_step k
  have hQ0 : Q_ext 0 = 1 := rfl
  have hQ_succ : ∀ m : ℕ, Q_ext (m + 1) = Q_ext m * K_step m := fun m ↦
    Finset.prod_range_succ K_step m
  have hQ_pos : ∀ n : ℕ, 0 < Q_ext n := fun n ↦ Finset.prod_pos fun k _ ↦ hK_step_pos k
  have hQ_dvd : ∀ n : ℕ, Q_ext n ∣ Q_ext (n + 1) := fun n ↦
    ⟨K_step n, hQ_succ n⟩
  have hQ_div_step : ∀ m : ℕ, Q_ext (m + 1) / Q_ext m = K_step m := fun m ↦ by
    rw [hQ_succ m, Nat.mul_div_cancel_left _ (hQ_pos m)]
  have hQ_fac_dvd : ∀ n : ℕ, Nat.factorial n ∣ Q_ext (n + 1) := fun n ↦ by
    have hbn_ge : n ≤ b_seq n := hb_mono.id_le n
    have hfac1 : Nat.factorial n ∣ Nat.factorial (b_seq n) := Nat.factorial_dvd_factorial hbn_ge
    have hnA : b_seq n ∈ (S_step n).A := (stageFn (s_idx n)).hB_sub_A (rk n) (hb_in_B n)
    have hfac2 : Nat.factorial (b_seq n) ∣ K_step n :=
      dvd_of_mul_right_dvd ((S_step n).hK_dvd (b_seq n) hnA)
    exact dvd_trans (dvd_trans hfac1 hfac2) ⟨Q_ext n, by rw [hQ_succ n, mul_comm]⟩
  have hQ_dvd_le : ∀ {m' m : ℕ}, m' ≤ m → Q_ext m' ∣ Q_ext m := fun {m' m} hle ↦ by
    obtain ⟨d_gap, rfl⟩ := Nat.exists_eq_add_of_le hle
    induction d_gap with
    | zero => exact dvd_rfl
    | succ k ih =>
      rw [← Nat.add_assoc]
      exact dvd_trans (ih (Nat.le_add_right m' k)) (hQ_dvd (m' + k))
  have hQ_div_Ico : ∀ {m' m : ℕ}, m' ≤ m →
      Q_ext (m + 1) / Q_ext m' = ∏ k ∈ Finset.Ico m' (m + 1), K_step k := by
    intro m' m hle
    have hprod_split : Q_ext m' * (∏ k ∈ Finset.Ico m' (m + 1), K_step k) = Q_ext (m + 1) :=
      Finset.prod_range_mul_prod_Ico K_step (Nat.le_succ_of_le hle)
    rw [← hprod_split, Nat.mul_div_cancel_left _ (hQ_pos m')]
  -- One-step scaled closure containment: `closure (K_step m • varrho (m + 1) ξ) ⊆ varrho m ξ`.
  have hstep_cl_sub : ∀ (m : ℕ), ∀ ξ ∈ (varrho (m + 1)).support,
      closure (K_step m • varrho (m + 1) ξ) ⊆ varrho m ξ := fun m ξ hξ ↦ by
    have h1 := closure_nsmul_subset_unitAddCircle (K_step m) (varrho (m + 1) ξ)
    have h2 := nsmul_set_mono_unitAddCircle (K_step m) (hvarrho_cl_step m ξ hξ)
    have hle_m : ((seqState m).1.2.scale (K_step m) (hK_step_pos m)).Le (seqState m).1.1 :=
      (seqState m).2.2.2.2.2.2.2.1
    have h3 : K_step m • phi_sol m ξ ⊆ varrho m ξ := hle_m.subset ξ
    exact h1.trans (h2.trans h3)
  -- Multi-step closure containment for `0 ≤ m' ≤ m`:
  have hmulti_cl_sub : ∀ {m' m : ℕ}, m' ≤ m → ∀ ξ ∈ (varrho (m + 1)).support,
      closure ((Q_ext (m + 1) / Q_ext m') • varrho (m + 1) ξ) ⊆ varrho m' ξ := by
    intro m' m hle
    obtain ⟨gap, hgap⟩ : ∃ gap : ℕ, m = m' + gap := ⟨m - m', (Nat.add_sub_of_le hle).symm⟩
    induction gap generalizing m' m with
    | zero =>
      rw [hgap, Nat.add_zero]
      intro ξ hξ; rw [hQ_div_step m']; exact hstep_cl_sub m' ξ hξ
    | succ g ih =>
      intro ξ hξ
      have hm_gt : m' + 1 ≤ m := by omega
      have hih := ih hm_gt (by omega) ξ hξ
      have hquot_mul : Q_ext (m + 1) / Q_ext m' =
          K_step m' * (Q_ext (m + 1) / Q_ext (m' + 1)) := by
        rw [hQ_div_Ico hle, hQ_div_Ico hm_gt,
          ← Finset.mul_prod_erase (Finset.Ico m' (m + 1)) K_step
            (Finset.left_mem_Ico.mpr (by omega))]
        congr 1; refine Finset.prod_congr ?_ fun _ _ ↦ rfl
        ext x; simp only [Finset.mem_erase, Finset.mem_Ico]; omega
      rw [hquot_mul, mul_nsmul']
      have hcl1 := closure_nsmul_subset_unitAddCircle (K_step m')
        ((Q_ext (m + 1) / Q_ext (m' + 1)) • varrho (m + 1) ξ)
      have hcl2 := nsmul_set_mono_unitAddCircle (K_step m') hih
      by_cases hξ_m'1 : ξ ∈ (varrho (m' + 1)).support
      · exact hcl1.trans (hcl2.trans
          (subset_closure.trans (hstep_cl_sub m' ξ hξ_m'1)))
      · have hnot_m' : ξ ∉ (varrho m').support :=
          fun hm ↦ hξ_m'1 (hvarrho_supp_step m' (Finset.mem_union_left _ hm))
        rw [(varrho m').apply_eq_univ_of_notMem_support hnot_m']
        exact Set.subset_univ _
  -- Product upper bound: `∏_{k = m'}^m K_step k ≤ (stageFn (s_idx (m + 1))).P_K`.
  have hprod_le_PK : ∀ {m' m : ℕ}, m' ≤ m →
      (Q_ext (m + 1) / Q_ext m') ≤ (stageFn (s_idx (m + 1))).P_K := by
    intro m' m hle
    rw [hQ_div_Ico hle, hPK_eq (s_idx (m + 1))]
    let emb : ℕ → Fin (s_idx (m + 1)) := fun k ↦
      if hk : k ≤ m then ⟨s_idx k, hs_mono (Nat.lt_succ_of_le hk)⟩
      else ⟨0, lt_of_le_of_lt (Nat.zero_le _) (hs_mono (Nat.zero_lt_succ m))⟩
    have hemb_inj : Set.InjOn emb (Finset.Ico m' (m + 1) : Set ℕ) := by
      intro k₁ hk₁ k₂ hk₂ hEq
      have h1 : k₁ ≤ m := Nat.lt_succ_iff.mp (Finset.mem_Ico.mp hk₁).2
      have h2 : k₂ ≤ m := Nat.lt_succ_iff.mp (Finset.mem_Ico.mp hk₂).2
      dsimp only [emb] at hEq
      rw [dite_eq_left h1, dite_eq_left h2] at hEq
      exact hs_mono.injective (congrArg Fin.val hEq)
    have hterm_le : ∀ k ∈ Finset.Ico m' (m + 1),
        K_step k ≤ ∏ l : Fin ((emb k).1 + 1),
          ∏ t ∈ Finset.range (s_idx (m + 1) + 1), ((stageFn (emb k).1).S l).K t := by
      intro k hk
      have hk_le : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_Ico.mp hk).2
      have hemb_k : (emb k).1 = s_idx k := by
        dsimp only [emb]; rw [dite_eq_left hk_le]
      let l_k : Fin ((emb k).1 + 1) := ⟨r_seq k, by rw [hemb_k, hs_succ k]; exact hr_lt_i k⟩
      have hbk_lt : b_seq k < s_idx (m + 1) + 1 := by
        rw [hs_succ (m + 1)]
        exact lt_of_le_of_lt (hb_mono.monotone hk_le) (hb_lt_next_i m)
      have h1 : ((stageFn (emb k).1).S l_k).K (b_seq k) ≤
          ∏ t ∈ Finset.range (s_idx (m + 1) + 1), ((stageFn (emb k).1).S l_k).K t :=
        Finset.single_le_prod (fun t _ ↦ le_trans (by decide : 1 ≤ 2)
          (((stageFn (emb k).1).S l_k).hK_ge t)) (Finset.mem_range.mpr hbk_lt)
      have h2 : (∏ t ∈ Finset.range (s_idx (m + 1) + 1), ((stageFn (emb k).1).S l_k).K t) ≤
          ∏ l : Fin ((emb k).1 + 1),
            ∏ t ∈ Finset.range (s_idx (m + 1) + 1), ((stageFn (emb k).1).S l).K t :=
        Finset.single_le_prod (fun l _ ↦ Finset.one_le_prod fun t _ ↦
          le_trans (by decide : 1 ≤ 2) (((stageFn (emb k).1).S l).hK_ge t)) (Finset.mem_univ l_k)
      have hK_eq_aux : ∀ (n : ℕ), n = s_idx k → ∀ (l : Fin (n + 1)), l.1 = r_seq k →
          K_step k = ((stageFn n).S l).K (b_seq k) := by
        rintro n rfl l hl
        have : l = rk k := Fin.ext hl
        rw [this]
      have hK_eq : K_step k = ((stageFn (emb k).1).S l_k).K (b_seq k) :=
        hK_eq_aux (emb k).1 hemb_k l_k rfl
      exact (hK_eq ▸ h1).trans h2
    calc (∏ k ∈ Finset.Ico m' (m + 1), K_step k)
        ≤ ∏ k ∈ Finset.Ico m' (m + 1),
            ∏ l : Fin ((emb k).1 + 1),
              ∏ t ∈ Finset.range (s_idx (m + 1) + 1), ((stageFn (emb k).1).S l).K t :=
          Finset.prod_le_prod hterm_le
      _ = ∏ r ∈ (Finset.Ico m' (m + 1)).image emb,
            ∏ l : Fin (r.1 + 1),
              ∏ t ∈ Finset.range (s_idx (m + 1) + 1), ((stageFn r.1).S l).K t :=
          (Finset.prod_image (f := fun r : Fin (s_idx (m + 1)) ↦
            ∏ l : Fin (r.1 + 1),
              ∏ t ∈ Finset.range (s_idx (m + 1) + 1), ((stageFn r.1).S l).K t)
            (fun _ h₁ _ h₂ h ↦ hemb_inj h₁ h₂ h)).symm
      _ ≤ ∏ r : Fin (s_idx (m + 1)),
            ∏ l : Fin (r.1 + 1),
              ∏ t ∈ Finset.range (s_idx (m + 1) + 1), ((stageFn r.1).S l).K t :=
          Finset.prod_le_prod_of_subset_of_one_le (Finset.subset_univ _)
            (fun r _ _ ↦ Finset.one_le_prod fun l _ ↦ Finset.one_le_prod fun t _ ↦
              le_trans (by decide : 1 ≤ 2) (((stageFn r.1).S l).hK_ge t))
  -- Assemble all conclusions of `lemma_stack_sequences`.
  refine ⟨i_seq, r_seq, b_seq, Q_ext, varrho, hi_mono, hi_pos, hb_mono, hb_pos,
    hb_preimage_mem, hQ0, hQ_pos, hQ_fac_dvd, hQ_dvd, hϱ₀_zero, ?_, ?_,
    hvarrho_supp_step, ?_, ?_, ?_, ?_⟩
  · rw [← hd_int_supp]
    change d_int.support ⊆ ϱ₀.support
    rw [hϱ₀_supp]
    exact (Finset.subset_union_left.trans Finset.subset_union_left).trans
      Finset.subset_union_left
  · rw [← hC_union]
    refine Set.iUnion_subset fun n x hx ↦ Set.mem_iUnion.mpr ⟨n + 1, ?_⟩
    have hn_le : n ≤ i_seq (n + 1) := le_trans (Nat.le_succ n) (hi_mono.id_le (n + 1))
    exact hvarrho_supp_step n (Finset.mem_union_right _ (hC_mono hn_le (Finset.mem_coe.mp hx)))
  · intro n f hf
    refine ⟨(seqState n).2.2.2.2.1 (Finset.mem_image_of_mem (ξ_target (r_seq n)) hf), ?_⟩
    have hi_le : i_seq n ≤ i_seq (n + 1) := (hi_mono (Nat.lt_succ_self n)).le
    have hf_up : f ∈ F_exh (i_seq (n + 1)) (r_seq n) := hF_mono (r_seq n) hi_le hf
    have h1 : i_seq (n + 1) = (i_seq (n + 1) - 1) + 1 := (hs_succ (n + 1)).symm
    have hr_le : r_seq n ≤ (i_seq (n + 1) - 1) + 1 := by
      have := hr_lt_i n; omega
    have hb_le : b_seq n ≤ (i_seq (n + 1) - 1) + 1 := by
      have := hb_lt_next_i n; omega
    have hf_up' : f ∈ F_exh ((i_seq (n + 1) - 1) + 1) (r_seq n) := by rwa [← h1]
    have hsupp_C1 : (f (b_seq n)).support ⊆ C_exh (i_seq (n + 1) - 1) :=
      hC_exh_supp (i_seq (n + 1) - 1) (r_seq n) (b_seq n) hr_le hb_le f hf_up'
    have hsupp_C2 : C_exh (i_seq (n + 1) - 1) ⊆ C_exh (i_seq (n + 1)) :=
      hC_mono (Nat.sub_le _ _)
    exact (hsupp_C1.trans hsupp_C2).trans
      ((Finset.subset_union_right).trans (hvarrho_supp_step n))
  · intro m' m hle ξ hξ
    let q := Q_ext (m + 1) / Q_ext m'
    have hq_pos : 0 < q := Nat.div_pos (Nat.le_of_dvd (hQ_pos (m + 1))
      (hQ_dvd_le (Nat.le_succ_of_le hle))) (hQ_pos m')
    have hdel_next := (seqState (m + 1)).2.1
    have hlen_arc : IsOpenArcOfLen ((q : ℝ) * (stageFn (s_idx (m + 1))).delta)
        (q • varrho (m + 1) ξ) := (hdel_next.2.2 ξ hξ).nsmul hq_pos
    have hlen_le : (q : ℝ) * (stageFn (s_idx (m + 1))).delta ≤ 1 / (2 : ℝ) ^ (i_seq m) := by
      have hq_le : (q : ℝ) ≤ ((stageFn (s_idx (m + 1))).P_K : ℝ) := by
        exact_mod_cast hprod_le_PK hle
      have hpow_le : 1 / (2 : ℝ) ^ (s_idx (m + 1) + 1) ≤ 1 / (2 : ℝ) ^ (i_seq m) := by
        rw [hs_succ (m + 1)]
        exact one_div_le_one_div_of_le (by positivity)
          (pow_le_pow_right₀ (by norm_num) (hi_mono (Nat.lt_succ_self m)).le)
      calc (q : ℝ) * (stageFn (s_idx (m + 1))).delta
          ≤ ((stageFn (s_idx (m + 1))).P_K : ℝ) * (stageFn (s_idx (m + 1))).delta :=
            mul_le_mul_of_nonneg_right hq_le (stageFn (s_idx (m + 1))).hdelta_pos.le
        _ ≤ 1 / (2 : ℝ) ^ (s_idx (m + 1) + 1) := (stageFn (s_idx (m + 1))).hdelta_PK
        _ ≤ 1 / (2 : ℝ) ^ (i_seq m) := hpow_le
    exact ⟨(q : ℝ) * (stageFn (s_idx (m + 1))).delta, hlen_le, hlen_arc, hmulti_cl_sub hle ξ hξ⟩
  · intro m f hf
    have hf' : f ∈ F_exh (s_idx m + 1) (rk m).1 := by
      change f ∈ F_exh (s_idx m + 1) (r_seq m); rwa [hs_succ m]
    obtain ⟨g, hg⟩ := (stageFn (s_idx m)).hA_int (rk m) (b_seq m) (hb_in_B m) f hf'
    have hsc : arcSolverIntScale (S_step m).K f (b_seq m) = g :=
      arcSolverIntScale_eq_of_intToRatFinsupp hg
    refine ⟨g, ?_, ?_⟩
    · rw [hQ_div_step m]; exact hg
    · exact ((varrho (m + 1)).eval_mono (hvarrho_le_phi m) g).trans
        (hsc ▸ (seqState m).2.2.2.2.2.2.2.2 f hf)
  · intro m' m hle f hf
    have hf' : f ∈ F_exh (s_idx m + 1) (rk m).1 := by
      change f ∈ F_exh (s_idx m + 1) (r_seq m); rwa [hs_succ m]
    obtain ⟨g, hg⟩ := (stageFn (s_idx m)).hA_int (rk m) (b_seq m) (hb_in_B m) f hf'
    have hsc : arcSolverIntScale (S_step m).K f (b_seq m) = g :=
      arcSolverIntScale_eq_of_intToRatFinsupp hg
    have hsub_m : (varrho (m + 1)).eval g ⊆ varrho m (ξ_target (r_seq m) f) :=
      ((varrho (m + 1)).eval_mono (hvarrho_le_phi m) g).trans
        (hsc ▸ (seqState m).2.2.2.2.2.2.2.2 f hf)
    have hξ_supp_m : ξ_target (r_seq m) f ∈ (varrho m).support :=
      (seqState m).2.2.2.2.1 (Finset.mem_image_of_mem (ξ_target (r_seq m)) hf)
    let q_low : ℕ := Q_ext m / Q_ext m'
    have hq_low_pos : 0 < q_low :=
      Nat.div_pos (Nat.le_of_dvd (hQ_pos m) (hQ_dvd_le hle)) (hQ_pos m')
    refine ⟨(q_low : ℤ) • g, ?_, ?_⟩
    · ext α
      have hval := DFunLike.congr_fun hg α
      simp only [intToRatFinsupp_apply, Finsupp.smul_apply, smul_eq_mul, Int.cast_mul] at hval ⊢
      have hmul_q : q_low * K_step m = Q_ext (m + 1) / Q_ext m' := by
        have hdvd1 : Q_ext m' ∣ Q_ext m := hQ_dvd_le hle
        rw [hQ_succ m]
        rcases hdvd1 with ⟨c, hc_eq⟩
        rw [hc_eq, Nat.mul_assoc, Nat.mul_div_cancel_left _ (hQ_pos m')]
        have hql : q_low = c := by
          dsimp only [q_low]; rw [hc_eq, Nat.mul_div_cancel_left _ (hQ_pos m')]
        rw [hql]
      calc ((q_low : ℤ) * g α : ℚ)
          = (q_low : ℚ) * ((K_step m : ℚ) * f (b_seq m) α) := by push_cast; rw [hval]
        _ = ((q_low * K_step m : ℕ) : ℚ) * f (b_seq m) α := by push_cast; ring
        _ = ((Q_ext (m + 1) / Q_ext m' : ℕ) : ℚ) * f (b_seq m) α := by rw [hmul_q]
    · rw [(varrho (m + 1)).eval_zsmul_eq q_low hq_low_pos g]
      change q_low • (varrho (m + 1)).eval g ⊆ varrho m' (ξ_target (r_seq m) f)
      refine (nsmul_set_mono_unitAddCircle q_low hsub_m).trans ?_
      by_cases hm_eq : m' = m
      · subst hm_eq
        have hq1 : q_low = 1 := Nat.div_self (hQ_pos m')
        rw [hq1, one_smul]
      · have hm_pos : 0 < m := lt_of_le_of_lt (Nat.zero_le m') (Nat.lt_of_le_of_ne hle hm_eq)
        obtain ⟨m₁, rfl⟩ : ∃ m₁ : ℕ, m = m₁ + 1 := ⟨m - 1, (Nat.sub_add_cancel hm_pos).symm⟩
        have hm'1 : m' ≤ m₁ := Nat.lt_succ_iff.mp (Nat.lt_of_le_of_ne hle hm_eq)
        exact subset_closure.trans (hmulti_cl_sub hm'1 (ξ_target (r_seq (m₁ + 1)) f) hξ_supp_m)

end MainStackSequences

end Papers.arxiv_2210_08688
