module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
J. L. J. Fuentes-Maguiña and A. H. Tomita, "Comfort's question on powers in Q^(2^c) and a Wallace
semigroup whose cube is countably compact", arXiv:2210.08688 (v2),
https://arxiv.org/abs/2210.08688. Original paper copyright (c) 2022 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.SetTheory.Cardinal.Continuum
public import Papers.arxiv_2210_08688.ArchimedeanLayers
public import Papers.arxiv_2210_08688.ArcReduction

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finsupp.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Rat.Lemmas
import Mathlib.Data.Set.Countable
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.SetTheory.Cardinal.Arithmetic
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring

/-!
# Existence of Rational Stacks from Selective Ultrafilters

This module completes the construction of rational stacks (`RationalStack`) from selective
ultrafilters and finite $\mathbb{Q}$-linearly independent families in
$\mathrm{Ult}_p(\mathbb{Q}^{(\kappa)})$, proving `prop_exists_rationalStack`, together with
genuine-carrier counterexamples (`counterexample_lema3_1_strictConstCoord_of_infinite`,
`counterexample_lema3_1_strictConstCoord_real`, and `counterexample_lema3_1_strictConstCoord`)
refuting literal unconditional constancy on all of $A$ (`RationalStack.HasStrictConstCoord`) in
favor of eventual constancy (`RationalStack.prop_xi`), including under $\kappa^{\omega} = \kappa$.

## Main declarations

- `Papers.arxiv_2210_08688.prop_exists_rationalStack`: existence of a rational stack $S$ with
  $S.A \subseteq B$, $S.A \in p$, scaled rational layer family $\mathcal{C}$, and integer transition
  matrices $\mathcal{M}, \mathcal{N}$ satisfying properties `(a)`–`(d)`.
- `Papers.arxiv_2210_08688.counterexample_lema3_1_strictConstCoord_of_infinite`: polymorphic
  counterexample for every `[Infinite κ]` (hence every $\kappa$ with $\kappa^{\omega} = \kappa$),
  using $f(n) = \sum_{k \le n} \chi_{e(k)}$.
- `Papers.arxiv_2210_08688.counterexample_lema3_1_strictConstCoord_real`: explicit instantiation at
  $\kappa = \mathbb{R}$ verifying $\#\mathbb{R}^{\aleph_0} = \#\mathbb{R}$ together with the
  refutation of `RationalStack.HasStrictConstCoord`.
- `Papers.arxiv_2210_08688.counterexample_lema3_1_strictConstCoord`: specialization to
  $\kappa = \mathbb{N}$.

## Source correspondence

- `main.tex` (`arXiv:2210.08688v2`), Section 3:
  - Proposition 3.5 -> `Papers.arxiv_2210_08688.prop_exists_rationalStack`

## Formalization Notes

- In Definition 3.4(xi) (`main.tex` line 217) as invoked by Proposition 3.5 under the standing
  hypothesis $\kappa^{\omega} = \kappa$ (`main.tex` line 115), when
  $\{n \in A : \mu \in \mathrm{supp}\,g(n)\}$ is infinite for $k_0 \le i < k_1$, the sequence
  $(g(n)(\mu) / K_n)_{n \in A}$ is eventually constant on $A$ (`RationalStack.prop_xi`), rather than
  constant on all of $A$ (`RationalStack.HasStrictConstCoord`): for any infinite $\kappa$ (in
  particular $\kappa = \mathbb{R}$ with $\#\mathbb{R}^{\aleph_0} = \#\mathbb{R}$) and embedding
  $e : \mathbb{N} \hookrightarrow \kappa$, $f(n) = \sum_{k \le n} \chi_{e(k)}$ refutes
  `HasStrictConstCoord` (`counterexample_lema3_1_strictConstCoord_of_infinite`,
  `counterexample_lema3_1_strictConstCoord_real`, `counterexample_lema3_1_strictConstCoord`). Also
  in Proposition 3.5(d) (`main.tex` line 229), $\sum_{h \in \mathcal{C}} \mathcal{N}_{h, f} f_n$ is
  a typographical slip for $\sum_{f \in \mathcal{A}} \mathcal{N}_{h, f} f_n$.
-/

public section

namespace Papers.arxiv_2210_08688

section EmptyFamilyStack

variable {κ : Type*}

private lemma chi_self_eq (a : κ) : chi a a = 1 := by
  classical exact Finsupp.single_eq_same

private lemma chi_ne_eq {a b : κ} (h : a ≠ b) : chi a b = 0 := by
  classical
  change Finsupp.single a (1 : ℚ) b = 0
  simp [h]

private lemma chiInt_self_eq (a : κ) : chiInt a a = 1 := by
  classical exact Finsupp.single_eq_same

private lemma chiInt_ne_eq {a b : κ} (h : a ≠ b) : chiInt a b = 0 := by
  classical
  change Finsupp.single a (1 : ℤ) b = 0
  simp [h]

private lemma exists_rationalStack_empty [Nonempty κ]
    {p : Ultrafilter ℕ} (hp : p.IsSelective) {B : Set ℕ} (hBp : B ∈ p) :
    ∃ (S : RationalStack κ) (C_fam : Finset (ℕ → (κ →₀ ℚ)))
      (M N : (ℕ → (κ →₀ ℚ)) → (ℕ → (κ →₀ ℚ)) → ℤ),
      let A_fam : Finset (ℕ → (κ →₀ ℚ)) := by
        classical
        exact ∅ ∪ Finset.univ.image (fun i : Fin S.k0 ↦ constSeq (chi (S.nu i)))
      S.A ⊆ B ∧
      S.A ∈ p ∧
      (∀ n ∈ S.A, ∀ f ∈ A_fam, ∃ g : κ →₀ ℤ, intToRatFinsupp g = (S.K n : ℚ) • f n) ∧
      (∀ n ∈ S.A, ∀ h ∈ C_fam, ∃ g : κ →₀ ℤ, intToRatFinsupp g = (S.K n : ℚ) • h n) ∧
      (∀ h ∈ C_fam, ∃ g ∈ stackLayerUnion S, ∀ n ∈ S.A, arcSolverIntScale S.K h n = g n) ∧
      (∀ g ∈ stackLayerUnion S, ∃ h ∈ C_fam, ∀ n ∈ S.A, arcSolverIntScale S.K h n = g n) ∧
      Submodule.span ℚ (Set.range (fun f : A_fam ↦ (f.1 : Filter.Germ (p : Filter ℕ) (κ →₀ ℚ)))) =
        Submodule.span ℚ (Set.range (fun h : C_fam ↦ (h.1 : Filter.Germ (p : Filter ℕ) (κ →₀ ℚ)))) ∧
      (∀ c : A_fam → ℚ, (∀ n ∈ S.A, ∑ f : A_fam, c f • f.1 n = 0) → c = 0) ∧
      (∀ c : C_fam → ℚ, (∀ n ∈ S.A, ∑ h : C_fam, c h • h.1 n = 0) → c = 0) ∧
      (∀ n ∈ S.A, ∀ f ∈ A_fam, f n = ∑ h ∈ C_fam, (M f h : ℚ) • h n) ∧
      (∀ n ∈ S.A, ∀ h ∈ C_fam,
        h n = (1 / (S.T : ℚ) ^ 2) • ∑ f ∈ A_fam, (N h f : ℚ) • f n) := by
  classical
  let ν₀ : κ := Classical.arbitrary κ
  let K : ℕ → ℕ := fun n ↦ Nat.factorial (n + 2)
  have hK_ge : ∀ n : ℕ, 2 ≤ K n := fun n ↦ by
    change 2 ≤ Nat.factorial (n + 2)
    have hle : 2 ≤ n + 2 := by omega
    exact (show 2 = Nat.factorial 2 by decide) ▸ Nat.factorial_le hle
  have hK_pos : ∀ n : ℕ, 0 < K n := fun n ↦ lt_of_lt_of_le Nat.zero_lt_two (hK_ge n)
  let g₀ : ℕ → (κ →₀ ℤ) := fun n ↦ ((K n / 1 : ℕ) : ℤ) • chiInt ν₀
  have hg₀_at : ∀ n : ℕ, g₀ n ν₀ = (K n : ℤ) := fun n ↦ by
    simp [g₀, chiInt_self_eq]
  have hB_inf : B.Infinite := fun hfin ↦
    (Ultrafilter.isFree_iff_notMem_of_finite p).mp hp.isFree B hfin hBp
  let S : RationalStack κ :=
    { T := 1, hT := Nat.one_pos, A := B, hA := hB_inf, k0 := 1, k1 := 1, hk01 := le_rfl
      hk1 := Nat.one_pos, l := fun _ ↦ 1, nu := fun _ ↦ ν₀, zeta := fun _ _ ↦ ν₀
      K := K, hK_ge := hK_ge
      hK_dvd := fun n _ ↦ by rw [mul_one]; exact Nat.factorial_dvd_factorial (by omega)
      B := fun _ _ ↦ {g₀}, prop_i := fun _ _ _ ↦ rfl
      prop_ii_nu := Function.injective_of_subsingleton _
      prop_ii_disj := fun _ j hj ↦ absurd hj (by omega)
      prop_ii_zeta := fun j₁ _ hj₁ ↦ absurd hj₁ (by omega)
      prop_iii := fun _ _ h hh n _ ↦ by
        rw [Finset.mem_singleton.mp hh, Finsupp.mem_support_iff, hg₀_at]
        exact Int.natCast_ne_zero.mpr (hK_pos n).ne'
      prop_iv := fun _ _ hlt ↦ absurd hlt (by omega)
      prop_v := fun _ _ h hh ↦ by
        rw [Finset.mem_singleton.mp hh]
        have hdiv : ∀ n : ℕ, (g₀ n ν₀ : ℝ) / (K n : ℝ) = 1 := fun n ↦ by
          rw [hg₀_at]; push_cast; exact div_self (Nat.cast_ne_zero.mpr (hK_pos n).ne')
        refine ⟨Or.inl fun _ _ _ _ _ ↦ by simp [hdiv], Or.inr (Or.inr ⟨1, ?_⟩)⟩
        exact tendsto_const_nhds.congr fun n ↦ (hdiv n).symm
      prop_vi := fun _ _ ↦ by
        refine ⟨g₀, Finset.mem_singleton_self g₀, fun _ ↦ 1, fun h ↦ ?_, ?_⟩
        · have hh := Finset.mem_singleton.mp h.2
          refine tendsto_const_nhds.congr fun n ↦ ?_
          rw [hh, hg₀_at]; push_cast
          exact (div_self (Nat.cast_ne_zero.mpr (hK_pos n).ne')).symm
        · rw [Fintype.linearIndependent_iff]; intro c hc x
          have hsum : ∑ y : ({g₀} : Finset (ℕ → (κ →₀ ℤ))), c y • (1 : ℝ) = 0 := hc
          rw [Finset.univ_unique, Finset.sum_singleton, Rat.smul_def, mul_one] at hsum
          have hc0 : c default = 0 := Rat.cast_eq_zero.mp hsum
          exact Subsingleton.elim x default ▸ hc0
      prop_vii := fun _ _ _ hlt ↦ absurd hlt (by omega)
      prop_viii := fun _ ↦ ⟨⟨0, Nat.one_pos⟩, Finset.mem_singleton_self g₀⟩
      prop_ix := fun _ _ h hh m _ n _ hmn ↦ by
        rw [Finset.mem_singleton.mp hh]; dsimp only
        rw [hg₀_at, hg₀_at, abs_of_nonneg (Int.natCast_nonneg _),
          abs_of_nonneg (Int.natCast_nonneg _)]
        exact Int.ofNat_lt.mpr ((Nat.factorial_lt (Nat.succ_pos _)).mpr (by omega))
      prop_x := fun _ _ _ _ hh hh_star hne ↦
        absurd ((Finset.mem_singleton.mp hh).trans (Finset.mem_singleton.mp hh_star).symm) hne
      prop_xi := fun _ _ hi ↦ absurd hi (by omega) }
  let f₀ : ℕ → (κ →₀ ℚ) := constSeq (chi ν₀)
  have hAfam_eq : (∅ ∪ Finset.univ.image (fun i : Fin S.k0 ↦ constSeq (chi (S.nu i))) :
      Finset (ℕ → (κ →₀ ℚ))) = {f₀} := by
    ext x; simp [S, f₀]
  have hint : ∀ n : ℕ, intToRatFinsupp (g₀ n) = (S.K n : ℚ) • f₀ n := fun n ↦ by
    ext ξ
    rw [intToRatFinsupp_apply, Finsupp.smul_apply, smul_eq_mul]
    dsimp only [S, g₀, f₀]
    rw [Finsupp.smul_apply, smul_eq_mul, Nat.div_one, Int.cast_mul, Int.cast_natCast,
      ← intToRatFinsupp_apply (chiInt ν₀) ξ, intToRatFinsupp_chiInt, constSeq_apply]
  have hscale : ∀ n : ℕ, arcSolverIntScale S.K f₀ n = g₀ n := fun n ↦
    arcSolverIntScale_eq_of_intToRatFinsupp (hint n)
  have hunion : stackLayerUnion S = {g₀} := by
    ext g; rw [mem_stackLayerUnion_iff]; simp [S]
  have hli_f₀ : ∀ c : ({f₀} : Finset (ℕ → (κ →₀ ℚ))) → ℚ,
      (∀ n ∈ S.A, ∑ h : ({f₀} : Finset (ℕ → (κ →₀ ℚ))), c h • h.1 n = 0) → c = 0 := by
    intro c hc
    obtain ⟨n₀, hn₀⟩ := Filter.nonempty_of_mem hBp
    have h0 := DFunLike.congr_fun (hc n₀ hn₀) ν₀
    rw [Finset.univ_unique, Finset.sum_singleton] at h0
    have hd : (default : ({f₀} : Finset (ℕ → (κ →₀ ℚ)))).1 n₀ ν₀ = 1 := by
      have heq : (default : ({f₀} : Finset (ℕ → (κ →₀ ℚ)))).1 = f₀ :=
        Finset.mem_singleton.mp (default : ({f₀} : Finset (ℕ → (κ →₀ ℚ)))).2
      simp [heq, f₀, chi_self_eq]
    simp only [Finsupp.smul_apply, hd, smul_eq_mul, mul_one, Finsupp.coe_zero, Pi.zero_apply] at h0
    ext x; exact Subsingleton.elim x default ▸ h0
  refine ⟨S, {f₀}, fun _ _ ↦ 1, fun _ _ ↦ 1, ?_⟩
  dsimp only
  rw [hAfam_eq]
  refine ⟨Set.Subset.rfl, hBp, ?_, ?_, ?_, ?_, rfl, hli_f₀, hli_f₀, ?_, ?_⟩
  · intro n _ f hf; rw [Finset.mem_singleton.mp hf]; exact ⟨g₀ n, hint n⟩
  · intro n _ h hh; rw [Finset.mem_singleton.mp hh]; exact ⟨g₀ n, hint n⟩
  · intro h hh; rw [Finset.mem_singleton.mp hh, hunion]
    exact ⟨g₀, Finset.mem_singleton_self g₀, fun n _ ↦ hscale n⟩
  · intro g hg; rw [hunion] at hg; rw [Finset.mem_singleton.mp hg]
    exact ⟨f₀, Finset.mem_singleton_self f₀, fun n _ ↦ hscale n⟩
  · intro n _ f hf; rw [Finset.mem_singleton.mp hf]; simp
  · intro n _ h hh; rw [Finset.mem_singleton.mp hh]; simp [S]

end EmptyFamilyStack

section RationalStackAssembly

variable {κ : Type*}

private lemma intToRatFinsupp_of_ratCommonDenom_dvd {d : κ →₀ ℚ} {K : ℕ}
    (hdvd : ratCommonDenom d ∣ K) :
    ∃ g : κ →₀ ℤ, intToRatFinsupp g = (K : ℚ) • d := by
  rcases hdvd with ⟨q, rfl⟩
  refine ⟨(q : ℤ) • ratClearDenom d, ?_⟩
  ext ξ
  have h1 := DFunLike.congr_fun (intToRatFinsupp_ratClearDenom d) ξ
  simp only [intToRatFinsupp_apply, Finsupp.smul_apply, smul_eq_mul] at h1 ⊢
  push_cast
  calc (q : ℚ) * (ratClearDenom d ξ : ℚ)
      = (q : ℚ) * ((ratCommonDenom d : ℚ) * d ξ) := by rw [h1]
    _ = (ratCommonDenom d : ℚ) * (q : ℚ) * d ξ := by ring

private lemma exists_transition_matrices_scaled {A_fam C_raw : Finset (ℕ → (κ →₀ ℚ))}
    (hspan : Submodule.span ℚ (A_fam : Set (ℕ → (κ →₀ ℚ))) =
      Submodule.span ℚ (C_raw : Set (ℕ → (κ →₀ ℚ)))) :
    ∃ (T : ℕ) (M N : (ℕ → (κ →₀ ℚ)) → (ℕ → (κ →₀ ℚ)) → ℤ),
      0 < T ∧
      let C_fam : Finset (ℕ → (κ →₀ ℚ)) := by
        classical exact C_raw.image fun u ↦ (1 / (T : ℚ)) • u
      (∀ f ∈ A_fam, f = ∑ h ∈ C_fam, (M f h : ℚ) • h) ∧
      (∀ h ∈ C_fam, h = (1 / (T : ℚ) ^ 2) • ∑ f ∈ A_fam, (N h f : ℚ) • f) := by
  classical
  have hA_in_C : ∀ f ∈ A_fam, ∃ q : (ℕ → (κ →₀ ℚ)) → ℚ, f = ∑ u ∈ C_raw, q u • u := by
    intro f hf
    have hmem : f ∈ Submodule.span ℚ (C_raw : Set _) := hspan ▸ Submodule.subset_span hf
    rcases Submodule.mem_span_finset.mp hmem with ⟨q, -, hq⟩
    exact ⟨q, hq.symm⟩
  have hC_in_A : ∀ u ∈ C_raw, ∃ r : (ℕ → (κ →₀ ℚ)) → ℚ, u = ∑ f ∈ A_fam, r f • f := by
    intro u hu
    have hmem : u ∈ Submodule.span ℚ (A_fam : Set _) := hspan.symm ▸ Submodule.subset_span hu
    rcases Submodule.mem_span_finset.mp hmem with ⟨r, -, hr⟩
    exact ⟨r, hr.symm⟩
  choose qM_mem hqM_mem using fun f : A_fam ↦ hA_in_C f.1 f.2
  choose qN_mem hqN_mem using fun u : C_raw ↦ hC_in_A u.1 u.2
  let qM : (ℕ → (κ →₀ ℚ)) → (ℕ → (κ →₀ ℚ)) → ℚ := fun f u ↦
    if hf : f ∈ A_fam then qM_mem ⟨f, hf⟩ u else 0
  let qN : (ℕ → (κ →₀ ℚ)) → (ℕ → (κ →₀ ℚ)) → ℚ := fun u f ↦
    if hu : u ∈ C_raw then qN_mem ⟨u, hu⟩ f else 0
  let T₁ : ℕ := ∏ f ∈ A_fam, ∏ u ∈ C_raw, (qM f u).den
  let T₂ : ℕ := ∏ u ∈ C_raw, ∏ f ∈ A_fam, (qN u f).den
  have hT₁_pos : 0 < T₁ := Finset.prod_pos fun _ _ ↦ Finset.prod_pos fun _ _ ↦ Rat.pos _
  have hT₂_pos : 0 < T₂ := Finset.prod_pos fun _ _ ↦ Finset.prod_pos fun _ _ ↦ Rat.pos _
  let T : ℕ := T₁ * T₂
  have hT_pos : 0 < T := Nat.mul_pos hT₁_pos hT₂_pos
  have hT_ne : (T : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hT_pos.ne'
  have hscale_inj : Function.Injective (fun u : ℕ → (κ →₀ ℚ) ↦ (1 / (T : ℚ)) • u) :=
    smul_right_injective _ (one_div_ne_zero hT_ne)
  have hmul_den : ∀ (q : ℚ) (D : ℕ), q.den ∣ D →
      ((q.num * ((D / q.den : ℕ) : ℤ) : ℤ) : ℚ) = (D : ℚ) * q := fun q D hdvd ↦ by
    have hdiv : ((D / q.den : ℕ) : ℚ) = (D : ℚ) / (q.den : ℚ) :=
      (eq_div_iff (Nat.cast_ne_zero.mpr q.den_nz)).mpr (by exact_mod_cast Nat.div_mul_cancel hdvd)
    rw [Int.cast_mul, Int.cast_natCast, hdiv]
    conv_rhs => rw [← Rat.num_div_den q]
    ring
  let M₀ : (ℕ → (κ →₀ ℚ)) → (ℕ → (κ →₀ ℚ)) → ℤ := fun f u ↦
    (qM f u).num * ((T₁ / (qM f u).den : ℕ) : ℤ)
  have hM₀_eq : ∀ f ∈ A_fam, ∀ u ∈ C_raw, (M₀ f u : ℚ) = (T₁ : ℚ) * qM f u := fun f hf u hu ↦
    hmul_den (qM f u) T₁ <| dvd_trans (Finset.dvd_prod_of_mem (fun v ↦ (qM f v).den) hu)
      (Finset.dvd_prod_of_mem (fun g ↦ ∏ v ∈ C_raw, (qM g v).den) hf)
  let N₀ : (ℕ → (κ →₀ ℚ)) → (ℕ → (κ →₀ ℚ)) → ℤ := fun u f ↦
    (qN u f).num * ((T₂ / (qN u f).den : ℕ) : ℤ)
  have hN₀_eq : ∀ u ∈ C_raw, ∀ f ∈ A_fam, (N₀ u f : ℚ) = (T₂ : ℚ) * qN u f := fun u hu f hf ↦
    hmul_den (qN u f) T₂ <| dvd_trans (Finset.dvd_prod_of_mem (fun g ↦ (qN u g).den) hf)
      (Finset.dvd_prod_of_mem (fun v ↦ ∏ g ∈ A_fam, (qN v g).den) hu)
  let M : (ℕ → (κ →₀ ℚ)) → (ℕ → (κ →₀ ℚ)) → ℤ := fun f h ↦ (T₂ : ℤ) * M₀ f ((T : ℚ) • h)
  let N : (ℕ → (κ →₀ ℚ)) → (ℕ → (κ →₀ ℚ)) → ℤ := fun h f ↦ (T₁ : ℤ) * N₀ ((T : ℚ) • h) f
  have hT_cast : (T : ℚ) = (T₁ : ℚ) * (T₂ : ℚ) := by push_cast [T]; rfl
  have hinv_T : ∀ u : ℕ → (κ →₀ ℚ), (T : ℚ) • ((1 / (T : ℚ)) • u) = u := fun u ↦ by
    rw [smul_smul, mul_one_div_cancel hT_ne, one_smul]
  refine ⟨T, M, N, hT_pos, ?_, ?_⟩
  · intro f hf
    rw [Finset.sum_image fun u₁ _ u₂ _ hEq ↦ hscale_inj hEq]
    conv_lhs => rw [show f = (⟨f, hf⟩ : A_fam).1 from rfl, hqM_mem ⟨f, hf⟩]
    refine Finset.sum_congr rfl fun u hu ↦ ?_
    have hM_val : (M f ((1 / (T : ℚ)) • u) : ℚ) = (T₂ : ℚ) * ((T₁ : ℚ) * qM f u) := by
      dsimp only [M]; rw [hinv_T]; push_cast; rw [hM₀_eq f hf u hu]
    rw [hM_val, smul_smul,
      show qM_mem ⟨f, hf⟩ u = qM f u from by dsimp only [qM]; rw [dite_eq_left hf]]
    congr 1; rw [hT_cast]
    field_simp [Nat.cast_ne_zero.mpr hT₁_pos.ne', Nat.cast_ne_zero.mpr hT₂_pos.ne']
  · intro h hh
    rcases Finset.mem_image.mp hh with ⟨u, hu, rfl⟩
    conv_lhs => rw [show u = (⟨u, hu⟩ : C_raw).1 from rfl, hqN_mem ⟨u, hu⟩]
    rw [Finset.smul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun f hf ↦ ?_
    have hN_val : (N ((1 / (T : ℚ)) • u) f : ℚ) = (T₁ : ℚ) * ((T₂ : ℚ) * qN u f) := by
      dsimp only [N]; rw [hinv_T]; push_cast; rw [hN₀_eq u hu f hf]
    rw [smul_smul, smul_smul, hN_val,
      show qN_mem ⟨u, hu⟩ f = qN u f from by dsimp only [qN]; rw [dite_eq_left hu]]
    congr 1; rw [hT_cast]
    field_simp [Nat.cast_ne_zero.mpr hT₁_pos.ne', Nat.cast_ne_zero.mpr hT₂_pos.ne']

private lemma exists_scaling_seq {k1 : ℕ} (T : ℕ) (hT : 0 < T)
    (A_fam C_fam : Finset (ℕ → (κ →₀ ℚ))) (ζ_all : Fin k1 → ℕ → κ) (A : Set ℕ) :
    ∃ K : ℕ → ℕ,
      (∀ n : ℕ, 2 ≤ K n) ∧
      (∀ n : ℕ, Nat.factorial n * T ∣ K n) ∧
      (∀ n : ℕ, ∀ f ∈ A_fam, ratCommonDenom (f n) ∣ K n) ∧
      (∀ n : ℕ, ∀ h ∈ C_fam, ratCommonDenom (h n) ∣ K n) ∧
      (∀ (i : Fin k1) (h : ℕ → (κ →₀ ℚ)), h ∈ C_fam →
        (∀ n ∈ A, h n (ζ_all i n) ≠ 0) →
        StrictMonoOn (fun n : ℕ ↦ |arcSolverIntScale K h n (ζ_all i n)|) A) := by
  classical
  let baseK : ℕ → ℕ := fun n ↦
    2 * (Nat.factorial n * T) *
      (∏ f ∈ A_fam, ratCommonDenom (f n)) * (∏ h ∈ C_fam, ratCommonDenom (h n))
  have hbase_pos : ∀ n : ℕ, 0 < baseK n := fun n ↦
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos Nat.zero_lt_two (Nat.mul_pos (Nat.factorial_pos n) hT))
      (Finset.prod_pos fun f _ ↦ ratCommonDenom_pos (f n)))
      (Finset.prod_pos fun h _ ↦ ratCommonDenom_pos (h n))
  let numBound : ℕ → ℕ := fun m ↦
    C_fam.sup fun h ↦ Finset.univ.sup fun i : Fin k1 ↦ (h m (ζ_all i m)).num.natAbs
  let pairK : ℕ → ℕ × ℕ := Nat.rec (baseK 0, baseK 0 * numBound 0) fun n prev ↦
    let k_next := (prev.2 + 1) * baseK (n + 1)
    (k_next, max prev.2 (k_next * numBound (n + 1)))
  let K : ℕ → ℕ := fun n ↦ (pairK n).1
  have hmult : ∀ n : ℕ, ∃ mult : ℕ, 0 < mult ∧ K n = mult * baseK n := fun n ↦ by
    cases n with
    | zero => exact ⟨1, Nat.one_pos, (one_mul _).symm⟩
    | succ m => exact ⟨(pairK m).2 + 1, Nat.succ_pos _, rfl⟩
  have hprev_bound : ∀ m n : ℕ, m < n → K m * numBound m ≤ (pairK (n - 1)).2 := fun m n hmn ↦ by
    have hstep : ∀ r : ℕ, m ≤ r → K m * numBound m ≤ (pairK r).2 := fun r hmr ↦ by
      induction r with
      | zero =>
        obtain rfl : m = 0 := by omega
        exact le_rfl
      | succ s ih =>
        rcases eq_or_lt_of_le hmr with rfl | hlt
        · exact le_max_right _ _
        · exact (ih (Nat.lt_succ_iff.mp hlt)).trans (le_max_left _ _)
    exact hstep (n - 1) (by omega)
  have hK_ge : ∀ n : ℕ, 2 ≤ K n := fun n ↦ by
    obtain ⟨mult, hmult_pos, hEq⟩ := hmult n
    have hb2 : 2 ≤ baseK n := Nat.le_of_dvd (hbase_pos n)
      ⟨(Nat.factorial n * T) * (∏ f ∈ A_fam, ratCommonDenom (f n)) *
        (∏ h ∈ C_fam, ratCommonDenom (h n)), by dsimp only [baseK]; ring⟩
    rw [hEq]; exact le_trans hb2 (Nat.le_mul_of_pos_left _ hmult_pos)
  have hK_dvd_fac : ∀ n : ℕ, Nat.factorial n * T ∣ K n := fun n ↦ by
    obtain ⟨mult, _, hEq⟩ := hmult n; rw [hEq]
    exact ⟨2 * (∏ f ∈ A_fam, ratCommonDenom (f n)) * (∏ h ∈ C_fam, ratCommonDenom (h n)) * mult,
      by dsimp only [baseK]; ring⟩
  have hK_dvd_A : ∀ n : ℕ, ∀ f ∈ A_fam, ratCommonDenom (f n) ∣ K n := fun n f hf ↦ by
    obtain ⟨mult, _, hEq⟩ := hmult n; rw [hEq]
    exact dvd_trans (Finset.dvd_prod_of_mem (fun g ↦ ratCommonDenom (g n)) hf)
      ⟨2 * (Nat.factorial n * T) * (∏ h ∈ C_fam, ratCommonDenom (h n)) * mult,
        by dsimp only [baseK]; ring⟩
  have hK_dvd_C : ∀ n : ℕ, ∀ h ∈ C_fam, ratCommonDenom (h n) ∣ K n := fun n h hh ↦ by
    obtain ⟨mult, _, hEq⟩ := hmult n; rw [hEq]
    exact dvd_trans (Finset.dvd_prod_of_mem (fun g ↦ ratCommonDenom (g n)) hh)
      ⟨2 * (Nat.factorial n * T) * (∏ f ∈ A_fam, ratCommonDenom (f n)) * mult,
        by dsimp only [baseK]; ring⟩
  refine ⟨K, hK_ge, hK_dvd_fac, hK_dvd_A, hK_dvd_C, ?_⟩
  intro i h hh h_nz_i m hmA n hnA hmn; dsimp only
  obtain ⟨gm, hgm⟩ := intToRatFinsupp_of_ratCommonDenom_dvd (hK_dvd_C m h hh)
  obtain ⟨gn, hgn⟩ := intToRatFinsupp_of_ratCommonDenom_dvd (hK_dvd_C n h hh)
  rw [arcSolverIntScale_eq_of_intToRatFinsupp hgm, arcSolverIntScale_eq_of_intToRatFinsupp hgn]
  have hgm_q : (gm (ζ_all i m) : ℚ) = (K m : ℚ) * h m (ζ_all i m) := by
    simpa [Finsupp.smul_apply, smul_eq_mul] using DFunLike.congr_fun hgm (ζ_all i m)
  have hgn_q : (gn (ζ_all i n) : ℚ) = (K n : ℚ) * h n (ζ_all i n) := by
    simpa [Finsupp.smul_apply, smul_eq_mul] using DFunLike.congr_fun hgn (ζ_all i n)
  have hup_m : |gm (ζ_all i m)| ≤ ((K m * numBound m : ℕ) : ℤ) := by
    let q := h m (ζ_all i m)
    have hmul_z : gm (ζ_all i m) * (q.den : ℤ) = (K m : ℤ) * q.num :=
      Int.cast_injective (α := ℚ) <| by
        push_cast; rw [hgm_q, mul_assoc]
        have hqd : q * (q.den : ℚ) = (q.num : ℚ) := by
          conv_lhs => arg 1; rw [← Rat.num_div_den q]
          exact div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr q.den_nz)
        rw [hqd]
    have hnat_eq : (gm (ζ_all i m)).natAbs * q.den = K m * q.num.natAbs := by
      simpa only [Int.natAbs_mul, Int.natAbs_natCast] using congrArg Int.natAbs hmul_z
    have hnb : q.num.natAbs ≤ numBound m :=
      (Finset.le_sup (f := fun i' : Fin k1 ↦ (h m (ζ_all i' m)).num.natAbs)
        (Finset.mem_univ i)).trans (Finset.le_sup
          (f := fun h' ↦ Finset.univ.sup fun i' : Fin k1 ↦ (h' m (ζ_all i' m)).num.natAbs) hh)
    rw [Int.abs_eq_natAbs]
    exact Int.ofNat_le.mpr <| le_trans (Nat.le_mul_of_pos_right _ q.pos)
      (hnat_eq ▸ Nat.mul_le_mul_left _ hnb)
  have hn_succ : n = (n - 1) + 1 := by omega
  have hbase_dvd_n : ratCommonDenom (h n) ∣ baseK n :=
    dvd_trans (Finset.dvd_prod_of_mem (fun g ↦ ratCommonDenom (g n)) hh)
      ⟨2 * (Nat.factorial n * T) * (∏ f ∈ A_fam, ratCommonDenom (f n)), by
        dsimp only [baseK]; ring⟩
  obtain ⟨gb_n, hgb_n⟩ := intToRatFinsupp_of_ratCommonDenom_dvd hbase_dvd_n
  have hgb_q : (gb_n (ζ_all i n) : ℚ) = (baseK n : ℚ) * h n (ζ_all i n) := by
    simpa [Finsupp.smul_apply, smul_eq_mul] using DFunLike.congr_fun hgb_n (ζ_all i n)
  have hgb_nz : gb_n (ζ_all i n) ≠ 0 := fun h0 ↦ by
    rw [h0, Int.cast_zero] at hgb_q
    rcases mul_eq_zero.mp hgb_q.symm with hb0 | hh0
    · exact (Nat.cast_ne_zero.mpr (hbase_pos n).ne') hb0
    · exact h_nz_i n hnA hh0
  have hKn_eq : K n = ((pairK (n - 1)).2 + 1) * baseK n := by
    conv_lhs => rw [hn_succ]
    change ((pairK (n - 1)).2 + 1) * baseK ((n - 1) + 1) = _; rw [← hn_succ]
  have hgn_mul : gn (ζ_all i n) = (((pairK (n - 1)).2 + 1 : ℕ) : ℤ) * gb_n (ζ_all i n) := by
    have hcast : (gn (ζ_all i n) : ℚ) =
        ((((pairK (n - 1)).2 + 1 : ℕ) : ℤ) * gb_n (ζ_all i n) : ℤ) := by
      push_cast; rw [hgn_q, hgb_q, hKn_eq]; push_cast; ring
    exact_mod_cast hcast
  have hlow_n : (((pairK (n - 1)).2 + 1 : ℕ) : ℤ) ≤ |gn (ζ_all i n)| := by
    rw [hgn_mul, abs_mul, abs_of_nonneg (Int.natCast_nonneg _)]
    exact le_mul_of_one_le_right (Int.natCast_nonneg _) (Int.one_le_abs hgb_nz)
  exact lt_of_le_of_lt hup_m <| lt_of_lt_of_le
    (by exact_mod_cast Nat.lt_succ_of_le (hprev_bound m n hmn)) hlow_n

private lemma linearIndependent_sigma_layers {k1 : ℕ}
    {U_all : Fin k1 → Submodule ℚ (ℕ → (κ →₀ ℚ))}
    (hU_disj_gt : ∀ i : Fin k1,
      Disjoint (U_all i) (⨆ i' ∈ {i' : Fin k1 | i.1 < i'.1}, U_all i'))
    {l : Fin k1 → ℕ} {L_raw : ∀ i : Fin k1, Fin (l i) → Finset (ℕ → (κ →₀ ℚ))}
    (hL_sub : ∀ (i : Fin k1) (j : Fin (l i)), ∀ u ∈ L_raw i j, u ∈ U_all i)
    (hL_li : ∀ i : Fin k1, LinearIndependent ℚ (fun r : (Σ j : Fin (l i), L_raw i j) ↦ r.2.1)) :
    LinearIndependent ℚ (fun t : (Σ i : Fin k1, Σ j : Fin (l i), L_raw i j) ↦ t.2.2.1) := by
  classical
  rw [Fintype.linearIndependent_iff]; intro c hc
  let v : Fin k1 → (ℕ → (κ →₀ ℚ)) := fun i ↦
    ∑ r : (Σ j : Fin (l i), L_raw i j), c ⟨i, r⟩ • r.2.1
  have hsum_v : ∑ i : Fin k1, v i = 0 := by
    simpa only [v, Fintype.sum_sigma] using hc
  have hv_mem : ∀ i : Fin k1, v i ∈ U_all i := fun i ↦
    Submodule.sum_mem _ fun r _ ↦ Submodule.smul_mem _ _ (hL_sub i r.1 r.2.1 r.2.2)
  have hv_zero : ∀ d : ℕ, ∀ i : Fin k1, i.1 = d → v i = 0 := by
    intro d
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro i hi_eq
      have hsplit : v i + ∑ i' ∈ Finset.univ.erase i, v i' = 0 := by
        rw [Finset.add_sum_erase _ _ (Finset.mem_univ i)]; exact hsum_v
      have hrest_mem : ∑ i' ∈ Finset.univ.erase i, v i' ∈
          ⨆ i' ∈ {i' : Fin k1 | i.1 < i'.1}, U_all i' := by
        refine Submodule.sum_mem _ fun i' hi' ↦ ?_
        have hne : i'.1 ≠ i.1 := Fin.val_ne_of_ne (Finset.mem_erase.mp hi').1
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · rw [ih i'.1 (hi_eq ▸ hlt) i' rfl]; exact Submodule.zero_mem _
        · exact (le_biSup U_all hgt) (hv_mem i')
      have hvi_neg : v i = -(∑ i' ∈ Finset.univ.erase i, v i') :=
        eq_neg_of_add_eq_zero_left hsplit
      exact (hU_disj_gt i).le_bot ⟨hv_mem i, hvi_neg ▸ Submodule.neg_mem _ hrest_mem⟩
  rintro ⟨i, r⟩
  exact Fintype.linearIndependent_iff.mp (hL_li i) (fun r' ↦ c ⟨i, r'⟩) (hv_zero i.1 i rfl) r

private lemma exists_mem_atTop_tendsto_of_tendsto {p : Ultrafilter ℕ} (hp : p.IsSelective)
    {f : ℕ → ℝ} {L : ℝ} (hf : Filter.Tendsto f (p : Filter ℕ) (nhds L)) :
    ∃ Y ∈ p, ∀ A : Set ℕ, A ⊆ Y →
      Filter.Tendsto f (Filter.atTop ⊓ Filter.principal A) (nhds L) := by
  classical
  let E : ℕ → Set ℕ := fun m ↦ {n : ℕ | dist (f n) L < 1 / ((m : ℝ) + 1)}
  have hE : ∀ m : ℕ, E m ∈ p := fun m ↦
    Metric.tendsto_nhds.mp hf (1 / ((m : ℝ) + 1)) (by positivity)
  obtain ⟨Y, hYp, hYfin⟩ :=
    (Ultrafilter.isPPoint_iff_pseudointersection.mp hp.isPPoint).2 E hE
  refine ⟨Y, hYp, fun A hAY ↦ Metric.tendsto_nhds.mpr fun ε hε ↦ ?_⟩
  obtain ⟨m, hm_gt⟩ := exists_nat_gt (1 / ε)
  have hm_lt : 1 / ((m : ℝ) + 1) < ε := by
    have h1 : 1 / ε < (m : ℝ) + 1 := lt_trans hm_gt (lt_add_one _)
    have hm_pos : (0 : ℝ) < (m : ℝ) + 1 := lt_trans (div_pos one_pos hε) h1
    exact (div_lt_iff₀ hm_pos).mpr (by have := (div_lt_iff₀ hε).mp h1; linarith)
  let N : ℕ := (hYfin m).toFinset.sup id + 1
  refine Filter.mem_inf_principal.mpr (Filter.eventually_atTop.mpr ⟨N, fun n hnN hnA ↦ ?_⟩)
  have hnE : n ∈ E m := by
    by_contra hnot
    have hle : n ≤ (hYfin m).toFinset.sup id :=
      Finset.le_sup (f := id) ((Set.Finite.mem_toFinset (hYfin m)).mpr ⟨hAY hnA, hnot⟩)
    omega
  exact lt_trans hnE hm_lt

private lemma exists_mem_magnitude_trichotomy (p : Ultrafilter ℕ) (a b : ℕ → ℚ) :
    ∃ Y ∈ p, (∀ n ∈ Y, |a n| > |b n|) ∨ (∀ n ∈ Y, |a n| = |b n|) ∨
      (∀ n ∈ Y, |a n| < |b n|) := by
  let S₁ : Set ℕ := {n : ℕ | |a n| > |b n|}
  let S₂ : Set ℕ := {n : ℕ | |a n| = |b n|}
  let S₃ : Set ℕ := {n : ℕ | |a n| < |b n|}
  have hcov : S₁ ∪ (S₂ ∪ S₃) = Set.univ := by
    ext n; simp only [Set.mem_union, Set.mem_univ, iff_true]
    rcases lt_trichotomy |a n| |b n| with h | h | h
    · exact Or.inr (Or.inr h)
    · exact Or.inr (Or.inl h)
    · exact Or.inl h
  rcases Ultrafilter.union_mem_iff.mp (hcov.symm ▸ Filter.univ_mem : S₁ ∪ (S₂ ∪ S₃) ∈ p) with
    h1 | h23
  · exact ⟨S₁, h1, Or.inl fun _ hn ↦ hn⟩
  · rcases Ultrafilter.union_mem_iff.mp h23 with h2 | h3
    · exact ⟨S₂, h2, Or.inr (Or.inl fun _ hn ↦ hn)⟩
    · exact ⟨S₃, h3, Or.inr (Or.inr fun _ hn ↦ hn)⟩

private lemma exists_stack_refined_set {p : Ultrafilter ℕ} (hp : p.IsSelective)
    {A_init : Set ℕ} (hA_init : A_init ∈ p) {k0 k1 : ℕ} {ν : Fin k0 → κ}
    {ζ_all : Fin k1 → ℕ → κ} {U_all : Fin k1 → Submodule ℚ (ℕ → (κ →₀ ℚ))}
    (hU_ker : ∀ i : Fin k1, U_all i ⊓ LinearMap.ker (evalCoordUltrapowerLM p (ζ_all i)) = ⊥)
    (hU_upper_c : ∀ (i : Fin k0) (i_star : Fin k1), i.1 < i_star.1 →
      U_all i_star ≤ LinearMap.ker (evalCoordUltrapowerLM p (constSeq (ν i))))
    {l : Fin k1 → ℕ} {L_raw : ∀ i : Fin k1, Fin (l i) → Finset (ℕ → (κ →₀ ℚ))}
    {u_star : ∀ i : Fin k1, Fin (l i) → ℕ → (κ →₀ ℚ)}
    {θ_raw : ∀ (i : Fin k1) (j : Fin (l i)), L_raw i j → ℝ}
    (hL_sub : ∀ (i : Fin k1) (j : Fin (l i)), ∀ u ∈ L_raw i j, u ∈ U_all i)
    (hL_li : ∀ i : Fin k1, LinearIndependent ℚ (fun r : (Σ j : Fin (l i), L_raw i j) ↦ r.2.1))
    (hL_tendsto : ∀ (i : Fin k1) (j : Fin (l i)) (u : L_raw i j),
      Filter.Tendsto (fun n : ℕ ↦ (u.1 n (ζ_all i n) : ℝ) / (u_star i j n (ζ_all i n) : ℝ))
        (p : Filter ℕ) (nhds (θ_raw i j u)))
    (hL_ratio : ∀ (i : Fin k1) (j' j : Fin (l i)), j'.1 < j.1 →
      ∀ u ∈ L_raw i j, ∀ u' ∈ L_raw i j',
        Filter.Tendsto (fun n : ℕ ↦ (u n (ζ_all i n) : ℝ) / (u' n (ζ_all i n) : ℝ))
          (p : Filter ℕ) (nhds 0))
    (T : ℕ) :
    ∃ A_set ∈ p,
      A_set ⊆ A_init ∧
      (∀ (i : Fin k0) (i_star : Fin k1), i.1 < i_star.1 →
        ∀ (j : Fin (l i_star)), ∀ u ∈ L_raw i_star j, ∀ n ∈ A_set, u n (ν i) = 0) ∧
      (∀ (i : Fin k1) (j : Fin (l i)), ∀ u ∈ L_raw i j, ∀ n ∈ A_set, u n (ζ_all i n) ≠ 0) ∧
      (∀ (i : Fin k1) (j : Fin (l i)), ∀ u ∈ L_raw i j,
        (MonotoneOn (fun n : ℕ ↦ (u n (ζ_all i n) : ℝ) / (T : ℝ)) A_set ∨
          AntitoneOn (fun n : ℕ ↦ (u n (ζ_all i n) : ℝ) / (T : ℝ)) A_set) ∧
        (Filter.Tendsto (fun n : ℕ ↦ (u n (ζ_all i n) : ℝ) / (T : ℝ))
            (Filter.atTop ⊓ Filter.principal A_set) Filter.atTop ∨
          Filter.Tendsto (fun n : ℕ ↦ (u n (ζ_all i n) : ℝ) / (T : ℝ))
            (Filter.atTop ⊓ Filter.principal A_set) Filter.atBot ∨
          ∃ L : ℝ, Filter.Tendsto (fun n : ℕ ↦ (u n (ζ_all i n) : ℝ) / (T : ℝ))
            (Filter.atTop ⊓ Filter.principal A_set) (nhds L))) ∧
      (∀ (i : Fin k1) (j : Fin (l i)) (u : L_raw i j),
        Filter.Tendsto (fun n : ℕ ↦ (u.1 n (ζ_all i n) : ℝ) / (u_star i j n (ζ_all i n) : ℝ))
          (Filter.atTop ⊓ Filter.principal A_set) (nhds (θ_raw i j u))) ∧
      (∀ (i : Fin k1) (j' j : Fin (l i)), j'.1 < j.1 →
        ∀ u ∈ L_raw i j, ∀ u' ∈ L_raw i j',
          (MonotoneOn (fun n : ℕ ↦ (u n (ζ_all i n) : ℝ) / (u' n (ζ_all i n) : ℝ)) A_set ∨
            AntitoneOn (fun n : ℕ ↦ (u n (ζ_all i n) : ℝ) / (u' n (ζ_all i n) : ℝ)) A_set) ∧
          Filter.Tendsto (fun n : ℕ ↦ (u n (ζ_all i n) : ℝ) / (u' n (ζ_all i n) : ℝ))
            (Filter.atTop ⊓ Filter.principal A_set) (nhds 0)) ∧
      (∀ (i : Fin k1) (j : Fin (l i)), ∀ u ∈ L_raw i j, ∀ u_s ∈ L_raw i j,
        (∀ n ∈ A_set, |u n (ζ_all i n)| > |u_s n (ζ_all i n)|) ∨
        (∀ n ∈ A_set, |u n (ζ_all i n)| = |u_s n (ζ_all i n)|) ∨
        (∀ n ∈ A_set, |u n (ζ_all i n)| < |u_s n (ζ_all i n)|)) := by
  classical
  let Idx := Σ i : Fin k1, Σ j : Fin (l i), L_raw i j
  have h1_mem : (⋂ (i : Fin k0) (t : Idx),
      {n : ℕ | i.1 < t.1.1 → t.2.2.1 n (ν i) = 0}) ∈ p := by
    refine Filter.iInter_mem.mpr fun i ↦ Filter.iInter_mem.mpr fun t ↦ ?_
    by_cases hlt : i.1 < t.1.1
    · refine Filter.mem_of_superset (mem_ker_evalCoordUltrapowerLM_iff.mp
        (hU_upper_c i t.1 hlt (hL_sub t.1 t.2.1 t.2.2.1 t.2.2.2))) fun _ hn _ ↦ hn
    · exact Filter.mem_of_superset Filter.univ_mem fun _ _ h ↦ absurd h hlt
  have h2_mem : (⋂ t : Idx, {n : ℕ | t.2.2.1 n (ζ_all t.1 n) ≠ 0}) ∈ p := by
    refine Filter.iInter_mem.mpr fun t ↦ ?_
    have hc : {n : ℕ | t.2.2.1 n (ζ_all t.1 n) = 0}ᶜ ∈ p :=
      Ultrafilter.compl_mem_iff_notMem.mpr fun h0 ↦ by
        have hne : t.2.2.1 ≠ 0 := (hL_li t.1).ne_zero t.2
        have hker : t.2.2.1 ∈ LinearMap.ker (evalCoordUltrapowerLM p (ζ_all t.1)) :=
          mem_ker_evalCoordUltrapowerLM_iff.mpr h0
        exact hne ((Submodule.mem_bot ℚ).mp
          (hU_ker t.1 ▸ (⟨hL_sub t.1 t.2.1 t.2.2.1 t.2.2.2, hker⟩ : t.2.2.1 ∈ U_all t.1 ⊓ _)))
    exact Filter.mem_of_superset hc fun _ hn ↦ hn
  choose Yv hYv_rest using fun t : Idx ↦
    exists_mem_monotone_or_antitone_tendsto hp
      (fun n : ℕ ↦ (t.2.2.1 n (ζ_all t.1 n) : ℝ) / (T : ℝ))
  choose Yvi hYvi_p hYvi_lim using fun t : Idx ↦
    exists_mem_atTop_tendsto_of_tendsto hp (hL_tendsto t.1 t.2.1 t.2.2)
  let PairCross := Σ i : Fin k1, Σ j' : Fin (l i), Σ j : Fin (l i), L_raw i j × L_raw i j'
  choose Yvii_m hYvii_rest using fun q : PairCross ↦
    exists_mem_monotone_or_antitone_tendsto hp
      (fun n : ℕ ↦ (q.2.2.2.1.1 n (ζ_all q.1 n) : ℝ) / (q.2.2.2.2.1 n (ζ_all q.1 n) : ℝ))
  have hvii_lim_ex : ∀ q : PairCross, q.2.1.1 < q.2.2.1.1 →
      ∃ Y ∈ p, ∀ A : Set ℕ, A ⊆ Y →
        Filter.Tendsto
          (fun n : ℕ ↦ (q.2.2.2.1.1 n (ζ_all q.1 n) : ℝ) / (q.2.2.2.2.1 n (ζ_all q.1 n) : ℝ))
          (Filter.atTop ⊓ Filter.principal A) (nhds 0) := fun q hlt ↦
    exists_mem_atTop_tendsto_of_tendsto hp
      (hL_ratio q.1 q.2.1 q.2.2.1 hlt q.2.2.2.1.1 q.2.2.2.1.2 q.2.2.2.2.1 q.2.2.2.2.2)
  let Yvii_l : PairCross → Set ℕ := fun q ↦
    if hlt : q.2.1.1 < q.2.2.1.1 then (hvii_lim_ex q hlt).choose else Set.univ
  have hYvii_lp : ∀ q : PairCross, Yvii_l q ∈ p := fun q ↦ by
    dsimp only [Yvii_l]; split_ifs with hlt
    · exact (hvii_lim_ex q hlt).choose_spec.1
    · exact Filter.univ_mem
  let PairIntra := Σ i : Fin k1, Σ j : Fin (l i), L_raw i j × L_raw i j
  choose Yx hYx_p hYx_tri using fun r : PairIntra ↦
    exists_mem_magnitude_trichotomy p
      (fun n ↦ r.2.2.1.1 n (ζ_all r.1 n)) (fun n ↦ r.2.2.2.1 n (ζ_all r.1 n))
  let A_set : Set ℕ :=
    A_init ∩ (⋂ (i : Fin k0) (t : Idx), {n : ℕ | i.1 < t.1.1 → t.2.2.1 n (ν i) = 0}) ∩
      (⋂ t : Idx, {n : ℕ | t.2.2.1 n (ζ_all t.1 n) ≠ 0} ∩ Yv t ∩ Yvi t) ∩
      (⋂ q : PairCross, Yvii_m q ∩ Yvii_l q) ∩ (⋂ r : PairIntra, Yx r)
  have hA_p : A_set ∈ p := by
    refine Filter.inter_mem (Filter.inter_mem (Filter.inter_mem
      (Filter.inter_mem hA_init h1_mem) ?_) ?_) (Filter.iInter_mem.mpr hYx_p)
    · have h_sub : (⋂ t : Idx, {n : ℕ | t.2.2.1 n (ζ_all t.1 n) ≠ 0}) ∩
          (⋂ t : Idx, Yv t ∩ Yvi t) ⊆
          ⋂ t : Idx, {n : ℕ | t.2.2.1 n (ζ_all t.1 n) ≠ 0} ∩ Yv t ∩ Yvi t := fun _ ⟨h_a, h_b⟩ ↦
        Set.mem_iInter.mpr fun t ↦
          ⟨⟨Set.mem_iInter.mp h_a t, (Set.mem_iInter.mp h_b t).1⟩, (Set.mem_iInter.mp h_b t).2⟩
      exact Filter.mem_of_superset
        (Filter.inter_mem h2_mem
          (Filter.iInter_mem.mpr fun t ↦ Filter.inter_mem (hYv_rest t).1 (hYvi_p t))) h_sub
    · exact Filter.iInter_mem.mpr fun q ↦ Filter.inter_mem (hYvii_rest q).1 (hYvii_lp q)
  refine ⟨A_set, hA_p, fun _ hn ↦ hn.1.1.1.1, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i i_star hlt j u hu n hn
    exact Set.mem_iInter.mp (Set.mem_iInter.mp hn.1.1.1.2 i) ⟨i_star, j, ⟨u, hu⟩⟩ hlt
  · intro i j u hu n hn
    exact (Set.mem_iInter.mp hn.1.1.2 ⟨i, j, ⟨u, hu⟩⟩).1.1
  · intro i j u hu
    let t : Idx := ⟨i, j, ⟨u, hu⟩⟩
    have hsub : A_set ⊆ Yv t := fun _ hn ↦ (Set.mem_iInter.mp hn.1.1.2 t).1.2
    have hflt : Filter.atTop ⊓ Filter.principal A_set ≤ Filter.atTop ⊓ Filter.principal (Yv t) :=
      inf_le_inf_left _ (Filter.principal_mono.mpr hsub)
    refine ⟨(hYv_rest t).2.1.imp (fun h ↦ h.mono hsub) (fun h ↦ h.mono hsub), ?_⟩
    rcases (hYv_rest t).2.2 with ⟨_, h1⟩ | ⟨_, h2⟩ | ⟨L, _, h3⟩
    · exact Or.inl (h1.mono_left hflt)
    · exact Or.inr (Or.inl (h2.mono_left hflt))
    · exact Or.inr (Or.inr ⟨L, h3.mono_left hflt⟩)
  · intro i j u
    let t : Idx := ⟨i, j, u⟩
    exact hYvi_lim t A_set fun _ hn ↦ (Set.mem_iInter.mp hn.1.1.2 t).2
  · intro i j' j hlt u hu u' hu'
    let q : PairCross := ⟨i, j', j, ⟨u, hu⟩, ⟨u', hu'⟩⟩
    have hsub_m : A_set ⊆ Yvii_m q := fun _ hn ↦ (Set.mem_iInter.mp hn.1.2 q).1
    have hsub_l : A_set ⊆ (hvii_lim_ex q hlt).choose := fun n hn ↦ by
      have hmem : n ∈ Yvii_l q := (Set.mem_iInter.mp hn.1.2 q).2
      dsimp only [Yvii_l] at hmem; rwa [dite_eq_left hlt] at hmem
    exact ⟨(hYvii_rest q).2.1.imp (fun h ↦ h.mono hsub_m) (fun h ↦ h.mono hsub_m),
      (hvii_lim_ex q hlt).choose_spec.2 A_set hsub_l⟩
  · intro i j u hu u_s hu_s
    let r : PairIntra := ⟨i, j, ⟨u, hu⟩, ⟨u_s, hu_s⟩⟩
    have hsub : A_set ⊆ Yx r := fun _ hn ↦ Set.mem_iInter.mp hn.2 r
    exact (hYx_tri r).imp (fun h n hn ↦ h n (hsub hn))
      (Or.imp (fun h n hn ↦ h n (hsub hn)) (fun h n hn ↦ h n (hsub hn)))

/-- Given a selective ultrafilter `p` on `ℕ`, a member `B ∈ p`, and a finite family `F_fin` in
`ℕ → (κ →₀ ℚ)` whose image in `Filter.Germ (p : Filter ℕ) (κ →₀ ℚ)` is $\mathbb{Q}$-linearly
independent together with all constant coordinate sequences `{[χ_α]_p | α ∈ κ}`, there exist a
rational stack `S` with `S.A ⊆ B` and `S.A ∈ p`, a finite rational sequence family `C_fam`, and
integer transition matrices `M` and `N` satisfying properties `(a)`–`(d)`. -/
theorem prop_exists_rationalStack [Nonempty κ]
    {p : Ultrafilter ℕ} (hp : p.IsSelective)
    {B : Set ℕ} (hBp : B ∈ p)
    (F_fin : Finset (ℕ → (κ →₀ ℚ)))
    (hLI : LinearIndependent ℚ
      (Sum.elim (fun f : F_fin ↦ (f.1 : Filter.Germ (p : Filter ℕ) (κ →₀ ℚ)))
        (fun α : κ ↦ (constSeq (chi α) : Filter.Germ (p : Filter ℕ) (κ →₀ ℚ))))) :
    ∃ (S : RationalStack κ) (C_fam : Finset (ℕ → (κ →₀ ℚ)))
      (M N : (ℕ → (κ →₀ ℚ)) → (ℕ → (κ →₀ ℚ)) → ℤ),
      let A_fam : Finset (ℕ → (κ →₀ ℚ)) := by
        classical
        exact F_fin ∪ Finset.univ.image (fun i : Fin S.k0 ↦ constSeq (chi (S.nu i)))
      S.A ⊆ B ∧
      S.A ∈ p ∧
      (∀ n ∈ S.A, ∀ f ∈ A_fam, ∃ g : κ →₀ ℤ, intToRatFinsupp g = (S.K n : ℚ) • f n) ∧
      (∀ n ∈ S.A, ∀ h ∈ C_fam, ∃ g : κ →₀ ℤ, intToRatFinsupp g = (S.K n : ℚ) • h n) ∧
      (∀ h ∈ C_fam, ∃ g ∈ stackLayerUnion S, ∀ n ∈ S.A, arcSolverIntScale S.K h n = g n) ∧
      (∀ g ∈ stackLayerUnion S, ∃ h ∈ C_fam, ∀ n ∈ S.A, arcSolverIntScale S.K h n = g n) ∧
      Submodule.span ℚ (Set.range (fun f : A_fam ↦ (f.1 : Filter.Germ (p : Filter ℕ) (κ →₀ ℚ)))) =
        Submodule.span ℚ (Set.range (fun h : C_fam ↦ (h.1 : Filter.Germ (p : Filter ℕ) (κ →₀ ℚ)))) ∧
      (∀ c : A_fam → ℚ, (∀ n ∈ S.A, ∑ f : A_fam, c f • f.1 n = 0) → c = 0) ∧
      (∀ c : C_fam → ℚ, (∀ n ∈ S.A, ∑ h : C_fam, c h • h.1 n = 0) → c = 0) ∧
      (∀ n ∈ S.A, ∀ f ∈ A_fam, f n = ∑ h ∈ C_fam, (M f h : ℚ) • h n) ∧
      (∀ n ∈ S.A, ∀ h ∈ C_fam,
        h n = (1 / (S.T : ℚ) ^ 2) • ∑ f ∈ A_fam, (N h f : ℚ) • f n) := by
  classical
  by_cases hF_empty : F_fin = ∅
  · subst hF_empty; exact exists_rationalStack_empty hp hBp
  · have hF_ne : F_fin.Nonempty := Finset.nonempty_iff_ne_empty.mpr hF_empty
    let W_F : Submodule ℚ (ℕ → (κ →₀ ℚ)) := Submodule.span ℚ (F_fin : Set (ℕ → (κ →₀ ℚ)))
    have _ : FiniteDimensional ℚ W_F := FiniteDimensional.span_of_finite ℚ F_fin.finite_toSet
    have hLI_F : LinearIndependent ℚ
        (fun f : F_fin ↦ (f.1 : Filter.Germ (p : Filter ℕ) (κ →₀ ℚ))) :=
      (linearIndependent_sum.mp hLI).1
    have hW_F_inj := germ_injOn_span_of_linearIndependent hLI_F
    have hW_F_ind : IndepFromConstChi p W_F := by
      intro w hw c hc_eq
      have hmemL : (w : Filter.Germ (p : Filter ℕ) (κ →₀ ℚ)) ∈ Submodule.span ℚ
          (Set.range ((Sum.elim (fun f : F_fin ↦ (f.1 : Filter.Germ (p : Filter ℕ) (κ →₀ ℚ)))
            (fun α : κ ↦
              (constSeq (chi α) : Filter.Germ (p : Filter ℕ) (κ →₀ ℚ)))) ∘ Sum.inl)) := by
        rcases Submodule.mem_span_finset.mp hw with ⟨q, -, hq⟩
        rw [← hq, ← Filter.Germ.coe_coeAddHom (l := (p : Filter ℕ)), map_sum]
        refine Submodule.sum_mem _ fun f hf ↦ ?_
        rw [Filter.Germ.coe_coeAddHom, Filter.Germ.coe_smul]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨f, hf⟩, rfl⟩)
      have hmemR : (w : Filter.Germ (p : Filter ℕ) (κ →₀ ℚ)) ∈ Submodule.span ℚ
          (Set.range ((Sum.elim (fun f : F_fin ↦ (f.1 : Filter.Germ (p : Filter ℕ) (κ →₀ ℚ)))
            (fun α : κ ↦
              (constSeq (chi α) : Filter.Germ (p : Filter ℕ) (κ →₀ ℚ)))) ∘ Sum.inr)) := by
        rw [hc_eq]
        exact Submodule.sum_mem _ fun α _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨α, rfl⟩)
      have h0 : (w : Filter.Germ (p : Filter ℕ) (κ →₀ ℚ)) = 0 :=
        (linearIndependent_sum.mp hLI).2.2.le_bot ⟨hmemL, hmemR⟩
      have hw0 : w = 0 := hW_F_inj hw W_F.zero_mem h0
      have hc0 : c = 0 := by
        rw [h0] at hc_eq; have hli_chi := (linearIndependent_sum.mp hLI).2.1; ext α
        by_cases hα : α ∈ c.support
        · exact linearIndependent_iff'.mp hli_chi c.support c hc_eq.symm α hα
        · exact Finsupp.notMem_support_iff.mp hα
      exact ⟨hw0, hc0⟩
    obtain ⟨k0, ν, U_c, W_rem, hν_inj, hWrem_fin, hWrem_ind, hU_c_mem, hU_c_le, hWrem_le,
        hU_c_sup, hU_c_disj, hU_c_ker, hU_c_upper, hWrem_ker, hWrem_const⟩ :=
      exists_nonconstPivot_decomposition W_F hW_F_ind
    let E_nu : Finset κ := Finset.univ.image ν
    obtain ⟨A_xi, hA_xi_p, hA_xi_const⟩ :=
      @exists_eventually_const_coord_set κ p hp W_rem hWrem_fin hWrem_const
    obtain ⟨m, A_mov, ζ_mov, U_mov, hA_mov_p, hU_mov_le, hU_mov_sup, hU_mov_disj, hU_mov_ne,
        hU_mov_ker, hU_mov_not_supp, hζ_mov_notE, hζ_mov_inj⟩ :=
      @exists_movingPivot_decomposition κ _ p hp W_rem hWrem_fin hWrem_ind hWrem_const E_nu
    let A_fam : Finset (ℕ → (κ →₀ ℚ)) :=
      F_fin ∪ Finset.univ.image (fun i : Fin k0 ↦ constSeq (chi (ν i)))
    let W_ext : Submodule ℚ (ℕ → (κ →₀ ℚ)) :=
      W_F ⊔ Submodule.span ℚ (Set.range fun i : Fin k0 ↦ constSeq (chi (ν i)))
    have hW_ext_eq : Submodule.span ℚ (A_fam : Set (ℕ → (κ →₀ ℚ))) = W_ext := by
      dsimp only [A_fam, W_ext, W_F]
      rw [Finset.coe_union, Submodule.span_union]; congr 2; ext x; simp
    have hLI_A : LinearIndependent ℚ
        (fun f : A_fam ↦ (f.1 : Filter.Germ (p : Filter ℕ) (κ →₀ ℚ))) := by
      let sumFn : F_fin ⊕ Fin k0 → (ℕ → (κ →₀ ℚ)) :=
        Sum.elim (fun f : F_fin ↦ f.1) (fun i : Fin k0 ↦ constSeq (chi (ν i)))
      have hsum_ult_li : LinearIndependent ℚ
          (fun s : F_fin ⊕ Fin k0 ↦ (sumFn s : Filter.Germ (p : Filter ℕ) (κ →₀ ℚ))) := by
        have hcomp_li := hLI.comp (Sum.map id ν)
          (Sum.map_injective.mpr ⟨Function.injective_id, hν_inj⟩)
        exact (show (Sum.elim (fun f : F_fin ↦ (f.1 : Filter.Germ (p : Filter ℕ) (κ →₀ ℚ)))
          (fun α : κ ↦ (constSeq (chi α) : Filter.Germ (p : Filter ℕ) (κ →₀ ℚ)))) ∘ Sum.map id ν =
          fun s ↦ (sumFn s : Filter.Germ (p : Filter ℕ) (κ →₀ ℚ)) from
          funext fun s ↦ by cases s <;> rfl) ▸ hcomp_li
      have hsum_inj : Function.Injective sumFn := fun s₁ s₂ hEq ↦
        hsum_ult_li.injective (congrArg (Filter.Germ.ofFun (l := (p : Filter ℕ))) hEq)
      let mapA : F_fin ⊕ Fin k0 → A_fam := fun s ↦ ⟨sumFn s, by
        cases s with
        | inl f => exact Finset.mem_union_left _ f.2
        | inr i => exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))⟩
      let eqv : F_fin ⊕ Fin k0 ≃ A_fam := Equiv.ofBijective mapA
        ⟨fun s₁ s₂ h ↦ hsum_inj (congrArg Subtype.val h), fun f ↦ by
          rcases Finset.mem_union.mp f.2 with hf | hi
          · exact ⟨Sum.inl ⟨f.1, hf⟩, rfl⟩
          · rcases Finset.mem_image.mp hi with ⟨i, _, hi_eq⟩
            exact ⟨Sum.inr i, Subtype.ext hi_eq⟩⟩
      have hcomp : (fun f : A_fam ↦ (f.1 : Filter.Germ (p : Filter ℕ) (κ →₀ ℚ))) =
          (fun s ↦ (sumFn s : Filter.Germ (p : Filter ℕ) (κ →₀ ℚ))) ∘ eqv.symm := by
        funext f
        have hf : sumFn (eqv.symm f) = f.1 := congrArg Subtype.val (eqv.apply_symm_apply f)
        simp [Function.comp_apply, hf]
      exact hcomp ▸ hsum_ult_li.comp eqv.symm eqv.symm.injective
    have hW_ext_inj :
        Set.InjOn (Filter.Germ.ofFun (l := (p : Filter ℕ))) (W_ext : Set (ℕ → (κ →₀ ℚ))) :=
      hW_ext_eq ▸ germ_injOn_span_of_linearIndependent hLI_A
    let k1 : ℕ := k0 + m
    have hk01 : k0 ≤ k1 := Nat.le_add_right k0 m
    have hk1_pos : 0 < k1 := by
      by_contra hk1_0
      have hk0_0 : k0 = 0 := by omega
      have hm_0 : m = 0 := by omega
      rcases hF_ne with ⟨f₀, hf₀⟩
      have hf₀_ne : f₀ ≠ 0 := fun h0 ↦
        hLI_A.ne_zero ⟨f₀, Finset.mem_union_left _ hf₀⟩ (by simp [h0])
      have hf₀_mem : f₀ ∈ W_ext := hW_ext_eq ▸ Submodule.subset_span (Finset.mem_union_left _ hf₀)
      dsimp only [W_ext] at hf₀_mem
      rw [← hU_c_sup, ← hU_mov_sup] at hf₀_mem
      have hsup0 : (⨆ i : Fin k0, U_c i) = ⊥ := by subst hk0_0; simp
      have hmov0 : (⨆ j : Fin m, U_mov j) = ⊥ := by subst hm_0; simp
      rw [hsup0, hmov0, bot_sup_eq] at hf₀_mem
      exact hf₀_ne hf₀_mem
    let ζ_all : Fin k1 → ℕ → κ := fun i ↦
      if hi : i.1 < k0 then constSeq (ν ⟨i.1, hi⟩) else ζ_mov ⟨i.1 - k0, by omega⟩
    let U_all : Fin k1 → Submodule ℚ (ℕ → (κ →₀ ℚ)) := fun i ↦
      if hi : i.1 < k0 then U_c ⟨i.1, hi⟩ else U_mov ⟨i.1 - k0, by omega⟩
    let pref_all : Fin k1 → Option (ℕ → (κ →₀ ℚ)) := fun i ↦
      if hi : i.1 < k0 then some (constSeq (chi (ν ⟨i.1, hi⟩))) else none
    have _ : FiniteDimensional ℚ W_ext :=
      hW_ext_eq ▸ FiniteDimensional.span_of_finite ℚ A_fam.finite_toSet
    have hU_all_le : ∀ i : Fin k1, U_all i ≤ W_ext := fun i ↦ by
      dsimp only [U_all]; split_ifs with hi
      · exact hU_c_le ⟨i.1, hi⟩
      · exact (hU_mov_le ⟨i.1 - k0, by omega⟩).trans hWrem_le
    have hU_all_fin : ∀ i : Fin k1, FiniteDimensional ℚ (U_all i) := fun i ↦
      Submodule.finiteDimensional_of_le (hU_all_le i)
    have hU_all_ne : ∀ i : Fin k1, U_all i ≠ ⊥ := fun i ↦ by
      dsimp only [U_all]; split_ifs with hi
      · exact (hU_c_mem ⟨i.1, hi⟩).2
      · exact hU_mov_ne ⟨i.1 - k0, by omega⟩
    have hU_all_ker : ∀ i : Fin k1,
        U_all i ⊓ LinearMap.ker (evalCoordUltrapowerLM p (ζ_all i)) = ⊥ := fun i ↦ by
      dsimp only [U_all, ζ_all]; split_ifs with hi
      · exact hU_c_ker ⟨i.1, hi⟩
      · exact hU_mov_ker ⟨i.1 - k0, by omega⟩
    have hpref_valid : ∀ (i : Fin k1) (x : ℕ → (κ →₀ ℚ)),
        pref_all i = some x → x ∈ U_all i ∧ x ≠ 0 := fun i x hx ↦ by
      dsimp only [pref_all, U_all] at hx ⊢
      split_ifs at hx ⊢ with hi
      cases hx
      refine ⟨(hU_c_mem ⟨i.1, hi⟩).1, fun h0 ↦ ?_⟩
      have h1 := DFunLike.congr_fun (congrFun h0 0) (ν ⟨i.1, hi⟩)
      simp [chi_self_eq] at h1
    have hlayers := fun i : Fin k1 ↦
      @exists_archimedean_layers κ p (U_all i) (hU_all_fin i) (hU_all_ne i) (ζ_all i)
        (hU_all_ker i) (pref_all i) (hpref_valid i)
    choose l L_raw u_star θ_raw _ _ hL_star hL_pref hL_sub _ hL_li hL_span
      hL_tendsto hL_θ_li hL_ratio using hlayers
    have hU_all_sup : iSup U_all = W_ext := by
      apply le_antisymm (iSup_le hU_all_le)
      dsimp only [W_ext]; rw [← hU_c_sup, ← hU_mov_sup]
      refine sup_le (iSup_le fun i ↦ ?_) (iSup_le fun r ↦ ?_)
      · have hEq : U_all ⟨i.1, lt_of_lt_of_le i.2 hk01⟩ = U_c i := dite_eq_left i.2
        exact hEq ▸ le_iSup U_all ⟨i.1, lt_of_lt_of_le i.2 hk01⟩
      · have hi : ¬(k0 + r.1 < k0) := by omega
        have hEq : U_all ⟨k0 + r.1, by omega⟩ = U_mov r := by
          dsimp only [U_all]; rw [dite_eq_right hi]
          exact congrArg U_mov (Fin.ext (by dsimp only; omega))
        exact hEq ▸ le_iSup U_all ⟨k0 + r.1, by omega⟩
    have hU_all_disj_gt : ∀ i : Fin k1,
        Disjoint (U_all i) (⨆ i' ∈ {i' : Fin k1 | i.1 < i'.1}, U_all i') := fun i ↦ by
      dsimp only [U_all]; split_ifs with hi
      · refine (hU_c_disj ⟨i.1, hi⟩).mono_right (iSup₂_le fun i' hi' ↦ ?_)
        split_ifs with hi'0
        · exact le_sup_of_le_left (le_biSup U_c hi')
        · exact le_sup_of_le_right (hU_mov_le _)
      · refine (hU_mov_disj ⟨i.1 - k0, by omega⟩).mono_right (iSup₂_le fun i' hi' ↦ ?_)
        have hi'_lt : i.1 < i'.1 := hi'
        have hi'0 : ¬(i'.1 < k0) := by omega
        rw [dite_eq_right hi'0]
        exact le_biSup U_mov (show i.1 - k0 < i'.1 - k0 by omega)
    have hU_upper_c : ∀ (i : Fin k0) (i_star : Fin k1), i.1 < i_star.1 →
        U_all i_star ≤ LinearMap.ker (evalCoordUltrapowerLM p (constSeq (ν i))) :=
      fun i i_star hlt ↦ by
        dsimp only [U_all]; split_ifs with hi_s
        · exact hU_c_upper i ⟨i_star.1, hi_s⟩ hlt
        · exact (hU_mov_le _).trans (hWrem_ker i)
    let C_raw : Finset (ℕ → (κ →₀ ℚ)) :=
      Finset.univ.biUnion fun i : Fin k1 ↦ Finset.univ.biUnion (L_raw i)
    have hmem_Craw : ∀ {i : Fin k1} {j : Fin (l i)} {u : ℕ → (κ →₀ ℚ)},
        u ∈ L_raw i j → u ∈ C_raw := fun {i j u} hu ↦
      Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i,
        Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, hu⟩⟩
    have hC_raw_span : Submodule.span ℚ (C_raw : Set (ℕ → (κ →₀ ℚ))) = W_ext := by
      have hset : (C_raw : Set (ℕ → (κ →₀ ℚ))) =
          ⋃ i : Fin k1, ⋃ j : Fin (l i), (L_raw i j : Set _) := by
        ext u; simp [C_raw]
      rw [hset, Submodule.span_iUnion, iSup_congr hL_span, hU_all_sup]
    obtain ⟨T, M, N, hT_pos, hM_eq, hN_eq⟩ :=
      exists_transition_matrices_scaled (hW_ext_eq.trans hC_raw_span.symm)
    have hT_ne : (T : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hT_pos.ne'
    have hscale_inj : Function.Injective (fun u : ℕ → (κ →₀ ℚ) ↦ (1 / (T : ℚ)) • u) :=
      smul_right_injective _ (one_div_ne_zero hT_ne)
    let C_fam : Finset (ℕ → (κ →₀ ℚ)) := C_raw.image fun u ↦ (1 / (T : ℚ)) • u
    have hC_fam_span : Submodule.span ℚ (C_fam : Set (ℕ → (κ →₀ ℚ))) = W_ext := by
      rw [← hC_raw_span]; apply le_antisymm
      · rw [Submodule.span_le]; rintro _ hh
        rcases Finset.mem_image.mp hh with ⟨u, hu, rfl⟩
        exact Submodule.smul_mem _ _ (Submodule.subset_span hu)
      · rw [Submodule.span_le]; intro u hu
        have hu' : u = (T : ℚ) • ((1 / (T : ℚ)) • u) := by
          rw [smul_smul, mul_one_div_cancel hT_ne, one_smul]
        exact hu' ▸ Submodule.smul_mem _ _ (Submodule.subset_span (Finset.mem_image_of_mem _ hu))
    obtain ⟨A_set, hA_p, hA_sub, hA_up_c, hA_nz, hA_v, hA_vi, hA_vii, hA_x⟩ :=
      exists_stack_refined_set hp (Filter.inter_mem (Filter.inter_mem hBp hA_mov_p) hA_xi_p)
        hU_all_ker hU_upper_c hL_sub hL_li hL_tendsto hL_ratio T
    obtain ⟨K, hK_ge, hK_fac, hK_A, hK_C, hK_mono⟩ :=
      exists_scaling_seq T hT_pos A_fam C_fam ζ_all A_set
    have hK_pos : ∀ n : ℕ, 0 < K n := fun n ↦ lt_of_lt_of_le Nat.zero_lt_two (hK_ge n)
    let φ_scale : (ℕ → (κ →₀ ℚ)) → (ℕ → (κ →₀ ℤ)) :=
      fun u ↦ arcSolverIntScale K ((1 / (T : ℚ)) • u)
    have hφ_q : ∀ u ∈ C_raw, ∀ (n : ℕ) (α : κ),
        (φ_scale u n α : ℚ) = ((K n : ℚ) / (T : ℚ)) * u n α := fun u hu n α ↦ by
      have hh : (1 / (T : ℚ)) • u ∈ C_fam := Finset.mem_image_of_mem _ hu
      obtain ⟨g, hg⟩ := intToRatFinsupp_of_ratCommonDenom_dvd (hK_C n _ hh)
      have hsc : φ_scale u n = g := arcSolverIntScale_eq_of_intToRatFinsupp hg
      have hval := DFunLike.congr_fun hg α
      rw [hsc]; simp only [intToRatFinsupp_apply, Pi.smul_apply, Finsupp.smul_apply,
        smul_eq_mul] at hval
      calc (g α : ℚ) = (K n : ℚ) * (1 / (T : ℚ) * u n α) := hval
        _ = ((K n : ℚ) / (T : ℚ)) * u n α := by ring
    have hKT_q_pos : ∀ n : ℕ, 0 < (K n : ℚ) / (T : ℚ) := fun n ↦
      div_pos (Nat.cast_pos.mpr (hK_pos n)) (Nat.cast_pos.mpr hT_pos)
    have hφ_r : ∀ u ∈ C_raw, ∀ (n : ℕ) (α : κ),
        (φ_scale u n α : ℝ) = ((K n : ℝ) / (T : ℝ)) * (u n α : ℝ) := fun u hu n α ↦ by
      have h := congrArg (Rat.cast (K := ℝ)) (hφ_q u hu n α)
      simpa only [Rat.cast_intCast, Rat.cast_mul, Rat.cast_div, Rat.cast_natCast] using h
    have hφ_divK : ∀ u ∈ C_raw, ∀ (n : ℕ) (α : κ),
        (φ_scale u n α : ℝ) / (K n : ℝ) = (u n α : ℝ) / (T : ℝ) := fun u hu n α ↦ by
      have hKn_ne : (K n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hK_pos n).ne'
      have hTr_ne : (T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hT_pos.ne'
      rw [hφ_r u hu n α]; field_simp [hKn_ne, hTr_ne]
    have hφ_ratio : ∀ u ∈ C_raw, ∀ u' ∈ C_raw, ∀ (n : ℕ) (α : κ),
        (φ_scale u n α : ℝ) / (φ_scale u' n α : ℝ) = (u n α : ℝ) / (u' n α : ℝ) :=
      fun u hu u' hu' n α ↦ by
        have hKT_ne : ((K n : ℝ) / (T : ℝ)) ≠ 0 :=
          div_ne_zero (Nat.cast_ne_zero.mpr (hK_pos n).ne') (Nat.cast_ne_zero.mpr hT_pos.ne')
        rw [hφ_r u hu n α, hφ_r u' hu' n α, mul_div_mul_left _ _ hKT_ne]
    have hφ_supp : ∀ u ∈ C_raw, ∀ n : ℕ, (φ_scale u n).support = (u n).support := fun u hu n ↦ by
      ext α; simp only [Finsupp.mem_support_iff]
      refine ⟨fun hnz h0 ↦ hnz ?_, fun hnz h0 ↦ hnz ?_⟩
      · have hq := hφ_q u hu n α; rw [h0, mul_zero] at hq; exact_mod_cast hq
      · have hq := hφ_q u hu n α; rw [h0, Int.cast_zero] at hq
        exact (mul_eq_zero.mp hq.symm).resolve_left (hKT_q_pos n).ne'
    have hφ_inj : Set.InjOn φ_scale (C_raw : Set _) := fun u₁ hu₁ u₂ hu₂ hEq ↦ by
      ext n α
      have h1 := hφ_q u₁ hu₁ n α; have h2 := hφ_q u₂ hu₂ n α
      rw [hEq] at h1
      exact mul_left_cancel₀ (hKT_q_pos n).ne' (h1.symm.trans h2)
    have hA_inf : A_set.Infinite := fun hfin ↦
      (Ultrafilter.isFree_iff_notMem_of_finite p).mp hp.isFree A_set hfin hA_p
    let S : RationalStack κ :=
      { T := T, hT := hT_pos, A := A_set, hA := hA_inf, k0 := k0, k1 := k1, hk01 := hk01
        hk1 := hk1_pos, l := l, nu := ν, zeta := ζ_all, K := K, hK_ge := hK_ge
        hK_dvd := fun n _ ↦ hK_fac n, B := fun i j ↦ (L_raw i j).image φ_scale
        prop_i := fun i n _ ↦ by dsimp only [ζ_all]; rw [dite_eq_left i.2]; rfl
        prop_ii_nu := hν_inj
        prop_ii_disj := fun i j hj n hn hEq ↦ by
          have hj0 : ¬(j.1 < k0) := by omega
          have hmemE : ν i ∈ E_nu := Finset.mem_image_of_mem ν (Finset.mem_univ i)
          dsimp only [ζ_all] at hEq; rw [dite_eq_right hj0] at hEq
          exact hζ_mov_notE ⟨j.1 - k0, by omega⟩ n (hA_sub hn).1.2 (hEq ▸ hmemE)
        prop_ii_zeta := fun j₁ j₂ hj₁ hj₂ n₁ hn₁ n₂ hn₂ hEq ↦ by
          have h1 : ¬(j₁.1 < k0) := by omega
          have h2 : ¬(j₂.1 < k0) := by omega
          dsimp only [ζ_all] at hEq; rw [dite_eq_right h1, dite_eq_right h2] at hEq
          obtain ⟨hidx, hn_eq⟩ := hζ_mov_inj ⟨j₁.1 - k0, by omega⟩ ⟨j₂.1 - k0, by omega⟩
            n₁ (hA_sub hn₁).1.2 n₂ (hA_sub hn₂).1.2 hEq
          have hv : j₁.1 - k0 = j₂.1 - k0 := congrArg Fin.val hidx
          exact ⟨Fin.ext (by omega), hn_eq⟩
        prop_iii := fun i j g hg n hn ↦ by
          rcases Finset.mem_image.mp hg with ⟨u, hu, rfl⟩
          rw [hφ_supp u (hmem_Craw hu) n, Finsupp.mem_support_iff]
          exact hA_nz i j u hu n hn
        prop_iv := fun i i_star hlt j g hg n hn ↦ by
          rcases Finset.mem_image.mp hg with ⟨u, hu, rfl⟩
          rw [hφ_supp u (hmem_Craw hu) n]
          by_cases hi : i.1 < k0
          · have hEq : ζ_all i n = ν ⟨i.1, hi⟩ := by
              dsimp only [ζ_all]; rw [dite_eq_left hi]; rfl
            rw [hEq, Finsupp.mem_support_iff, not_not]
            exact hA_up_c ⟨i.1, hi⟩ i_star hlt j u hu n hn
          · have his0 : ¬(i_star.1 < k0) := by omega
            dsimp only [ζ_all]; rw [dite_eq_right hi]
            have hu_mov : u ∈ U_mov ⟨i_star.1 - k0, by omega⟩ := by
              have hmemU := hL_sub i_star j u hu
              dsimp only [U_all] at hmemU; rwa [dite_eq_right his0] at hmemU
            exact hU_mov_not_supp ⟨i.1 - k0, by omega⟩ ⟨i_star.1 - k0, by omega⟩
              (show i.1 - k0 < i_star.1 - k0 by omega) u hu_mov n (hA_sub hn).1.2
        prop_v := fun i j g hg ↦ by
          rcases Finset.mem_image.mp hg with ⟨u, hu, rfl⟩
          have hEq : (fun n : ℕ ↦ (φ_scale u n (ζ_all i n) : ℝ) / (K n : ℝ)) =
              fun n : ℕ ↦ (u n (ζ_all i n) : ℝ) / (T : ℝ) :=
            funext fun n ↦ hφ_divK u (hmem_Craw hu) n (ζ_all i n)
          rw [hEq]; exact hA_v i j u hu
        prop_vi := fun i j ↦ by
          let B_ij := (L_raw i j).image φ_scale
          let eqv_ij : L_raw i j ≃ B_ij := Equiv.ofBijective
            (fun u ↦ ⟨φ_scale u.1, Finset.mem_image_of_mem _ u.2⟩)
            ⟨fun u₁ u₂ h ↦ Subtype.ext
              (hφ_inj (hmem_Craw u₁.2) (hmem_Craw u₂.2) (congrArg Subtype.val h)),
              fun g ↦ by
                rcases Finset.mem_image.mp g.2 with ⟨u, hu, hgu⟩
                exact ⟨⟨u, hu⟩, Subtype.ext hgu⟩⟩
          refine ⟨φ_scale (u_star i j), Finset.mem_image_of_mem _ (hL_star i j),
            θ_raw i j ∘ eqv_ij.symm, fun g ↦ ?_,
            (hL_θ_li i j).comp eqv_ij.symm eqv_ij.symm.injective⟩
          let u := eqv_ij.symm g
          have hg_eq : g.1 = φ_scale u.1 := (congrArg Subtype.val (eqv_ij.apply_symm_apply g)).symm
          rw [hg_eq]
          exact (hA_vi i j u).congr fun n ↦
            (hφ_ratio u.1 (hmem_Craw u.2) (u_star i j) (hmem_Craw (hL_star i j)) n (ζ_all i n)).symm
        prop_vii := fun i j' j hlt g hg g' hg' ↦ by
          rcases Finset.mem_image.mp hg with ⟨u, hu, rfl⟩
          rcases Finset.mem_image.mp hg' with ⟨u', hu', rfl⟩
          have hEq : (fun n : ℕ ↦ (φ_scale u n (ζ_all i n) : ℝ) / (φ_scale u' n (ζ_all i n) : ℝ)) =
              fun n : ℕ ↦ (u n (ζ_all i n) : ℝ) / (u' n (ζ_all i n) : ℝ) :=
            funext fun n ↦ hφ_ratio u (hmem_Craw hu) u' (hmem_Craw hu') n (ζ_all i n)
          rw [hEq]; exact hA_vii i j' j hlt u hu u' hu'
        prop_viii := fun i ↦ by
          let i' : Fin k1 := ⟨i.1, Nat.lt_add_right m i.2⟩
          obtain ⟨j, hj⟩ := hL_pref i' _ (dite_eq_left i.2)
          have hu₀_mem : constSeq (chi (ν i)) ∈ L_raw i' j := hj ▸ hL_star i' j
          refine ⟨j, ?_⟩
          have hfn_eq : (fun n : ℕ ↦ ((K n / T : ℕ) : ℤ) • chiInt (ν i)) =
              φ_scale (constSeq (chi (ν i))) := by
            ext n α; apply Int.cast_injective (α := ℚ)
            rw [hφ_q _ (hmem_Craw hu₀_mem) n α, constSeq_apply, Finsupp.smul_apply, smul_eq_mul,
              Int.cast_mul, Int.cast_natCast, ← intToRatFinsupp_apply (chiInt (ν i)) α,
              intToRatFinsupp_chiInt]
            have hdvd : T ∣ K n := dvd_of_mul_left_dvd (hK_fac n)
            have hdiv : ((K n / T : ℕ) : ℚ) = (K n : ℚ) / (T : ℚ) :=
              (eq_div_iff hT_ne).mpr (by exact_mod_cast Nat.div_mul_cancel hdvd)
            rw [hdiv]
          exact hfn_eq ▸ Finset.mem_image_of_mem φ_scale hu₀_mem
        prop_ix := fun i j g hg ↦ by
          rcases Finset.mem_image.mp hg with ⟨u, hu, rfl⟩
          have hh : (1 / (T : ℚ)) • u ∈ C_fam := Finset.mem_image_of_mem _ (hmem_Craw hu)
          refine hK_mono i ((1 / (T : ℚ)) • u) hh fun n hn h0 ↦ ?_
          simp only [Pi.smul_apply, Finsupp.smul_apply, smul_eq_mul] at h0
          exact hA_nz i j u hu n hn ((mul_eq_zero.mp h0).resolve_left (one_div_ne_zero hT_ne))
        prop_x := fun i j g g_s hg hg_s _ ↦ by
          rcases Finset.mem_image.mp hg with ⟨u, hu, rfl⟩
          rcases Finset.mem_image.mp hg_s with ⟨u_s, hu_s, rfl⟩
          have habs_q : ∀ v ∈ C_raw, ∀ n : ℕ,
              |(φ_scale v n (ζ_all i n) : ℚ)| = ((K n : ℚ) / (T : ℚ)) * |v n (ζ_all i n)| :=
            fun v hv n ↦ by rw [hφ_q v hv n (ζ_all i n), abs_mul, abs_of_pos (hKT_q_pos n)]
          rcases hA_x i j u hu u_s hu_s with hgt | heq | hlt
          · refine Or.inl fun n hn ↦ ?_
            have hq : |(φ_scale u_s n (ζ_all i n) : ℚ)| < |(φ_scale u n (ζ_all i n) : ℚ)| := by
              rw [habs_q u_s (hmem_Craw hu_s) n, habs_q u (hmem_Craw hu) n]
              exact mul_lt_mul_of_pos_left (hgt n hn) (hKT_q_pos n)
            exact_mod_cast hq
          · refine Or.inr (Or.inl fun n hn ↦ ?_)
            have hq : |(φ_scale u n (ζ_all i n) : ℚ)| = |(φ_scale u_s n (ζ_all i n) : ℚ)| := by
              rw [habs_q u (hmem_Craw hu) n, habs_q u_s (hmem_Craw hu_s) n, heq n hn]
            exact_mod_cast hq
          · refine Or.inr (Or.inr fun n hn ↦ ?_)
            have hq : |(φ_scale u n (ζ_all i n) : ℚ)| < |(φ_scale u_s n (ζ_all i n) : ℚ)| := by
              rw [habs_q u (hmem_Craw hu) n, habs_q u_s (hmem_Craw hu_s) n]
              exact mul_lt_mul_of_pos_left (hlt n hn) (hKT_q_pos n)
            exact_mod_cast hq
        prop_xi := fun μ i hi j g hg _ ↦ by
          rcases Finset.mem_image.mp hg with ⟨u, hu, rfl⟩
          have hi0 : ¬(i.1 < k0) := by omega
          have hu_mov : u ∈ U_mov ⟨i.1 - k0, by omega⟩ := by
            have hmemU := hL_sub i j u hu
            dsimp only [U_all] at hmemU; rwa [dite_eq_right hi0] at hmemU
          obtain ⟨c, N₀, hc⟩ := hA_xi_const μ u (hU_mov_le _ hu_mov)
          refine ⟨c / (T : ℚ), N₀, fun n hn hnN ↦ ?_⟩
          have hKn_ne : (K n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (hK_pos n).ne'
          rw [hφ_q u (hmem_Craw hu) n μ, hc n (hA_sub hn).2 hnN]
          field_simp [hKn_ne, hT_ne] }
    have hLI_C_ult : LinearIndependent ℚ
        (fun h : C_fam ↦ (h.1 : Filter.Germ (p : Filter ℕ) (κ →₀ ℚ))) := by
      let Sig := Σ i : Fin k1, Σ j : Fin (l i), L_raw i j
      have hsig_li := linearIndependent_sigma_layers hU_all_disj_gt hL_sub hL_li
      let fn_C : Sig → (ℕ → (κ →₀ ℚ)) := fun t ↦ (1 / (T : ℚ)) • t.2.2.1
      have hfn_inj : Function.Injective fn_C := fun t₁ t₂ hEq ↦
        hsig_li.injective (hscale_inj hEq)
      let eqv_C : Sig ≃ C_fam := Equiv.ofBijective
        (fun t ↦ ⟨fn_C t, Finset.mem_image_of_mem _ (hmem_Craw t.2.2.2)⟩)
        ⟨fun t₁ t₂ h ↦ hfn_inj (congrArg Subtype.val h), fun h ↦ by
          rcases Finset.mem_image.mp h.2 with ⟨u, hu, hhu⟩
          rcases Finset.mem_biUnion.mp hu with ⟨i, _, hui⟩
          rcases Finset.mem_biUnion.mp hui with ⟨j, _, huj⟩
          exact ⟨⟨i, j, ⟨u, huj⟩⟩, Subtype.ext hhu⟩⟩
      rw [Fintype.linearIndependent_iff]; intro c hc
      have hsum_in_W : (∑ h : C_fam, c h • h.1) ∈ W_ext :=
        hC_fam_span ▸ Submodule.sum_mem _ fun h _ ↦
          Submodule.smul_mem _ _ (Submodule.subset_span h.2)
      have hmk_sum : (((∑ h : C_fam, c h • h.1 : ℕ → (κ →₀ ℚ)) :
          Filter.Germ (p : Filter ℕ) (κ →₀ ℚ))) = 0 := by
        rw [← Filter.Germ.coe_coeAddHom (l := (p : Filter ℕ)), map_sum]
        exact (Finset.sum_congr rfl fun h _ ↦ by
          rw [Filter.Germ.coe_coeAddHom, Filter.Germ.coe_smul]).trans hc
      have hsum_zero : ∑ h : C_fam, c h • h.1 = 0 := hW_ext_inj hsum_in_W W_ext.zero_mem hmk_sum
      have hsig_sum : ∑ t : Sig, (c (eqv_C t) * (1 / (T : ℚ))) • t.2.2.1 = 0 := by
        have h1 : (∑ t : Sig, (c (eqv_C t) * (1 / (T : ℚ))) • t.2.2.1) =
            ∑ t : Sig, c (eqv_C t) • (eqv_C t).1 := by
          refine Finset.sum_congr rfl fun t _ ↦ ?_
          have ht : (eqv_C t).1 = fn_C t := rfl
          rw [ht, mul_smul]
        rw [h1, eqv_C.sum_comp (fun h : C_fam ↦ c h • h.1), hsum_zero]
      intro h
      have hmul0 := Fintype.linearIndependent_iff.mp hsig_li _ hsig_sum (eqv_C.symm h)
      rw [eqv_C.apply_symm_apply] at hmul0
      exact (mul_eq_zero.mp hmul0).resolve_right (one_div_ne_zero hT_ne)
    have hsum0 : ∀ (s : Finset (ℕ → (κ →₀ ℚ))) (c : s → ℚ),
        (∀ n ∈ S.A, ∑ i : s, c i • i.1 n = 0) →
        ∑ i : s, c i • (i.1 : Filter.Germ (p : Filter ℕ) (κ →₀ ℚ)) = 0 := by
      intro s c hc
      have hev : (∑ i : s, c i • i.1) =ᶠ[(p : Filter ℕ)] (0 : ℕ → (κ →₀ ℚ)) :=
        Filter.mem_of_superset hA_p fun n hn ↦ by
          change (∑ i : s, c i • i.1) n = 0
          simpa only [Finset.sum_apply, Pi.smul_apply] using hc n hn
      have h1 : (((∑ i : s, c i • i.1 : ℕ → (κ →₀ ℚ)) :
          Filter.Germ (p : Filter ℕ) (κ →₀ ℚ))) = 0 :=
        (Filter.Germ.coe_eq.mpr hev).trans (Filter.Germ.coe_zero (l := (p : Filter ℕ)))
      rw [← Filter.Germ.coe_coeAddHom (l := (p : Filter ℕ)), map_sum] at h1
      exact (Finset.sum_congr rfl fun _ _ ↦ by
        rw [Filter.Germ.coe_coeAddHom, Filter.Germ.coe_smul]).symm.trans h1
    refine ⟨S, C_fam, M, N, ?_⟩
    change S.A ⊆ B ∧ S.A ∈ p ∧
      (∀ n ∈ S.A, ∀ f ∈ A_fam, ∃ g : κ →₀ ℤ, intToRatFinsupp g = (S.K n : ℚ) • f n) ∧
      (∀ n ∈ S.A, ∀ h ∈ C_fam, ∃ g : κ →₀ ℤ, intToRatFinsupp g = (S.K n : ℚ) • h n) ∧
      (∀ h ∈ C_fam, ∃ g ∈ stackLayerUnion S, ∀ n ∈ S.A, arcSolverIntScale S.K h n = g n) ∧
      (∀ g ∈ stackLayerUnion S, ∃ h ∈ C_fam, ∀ n ∈ S.A, arcSolverIntScale S.K h n = g n) ∧
      Submodule.span ℚ
          (Set.range (fun f : A_fam ↦ (f.1 : Filter.Germ (p : Filter ℕ) (κ →₀ ℚ)))) =
        Submodule.span ℚ
          (Set.range (fun h : C_fam ↦ (h.1 : Filter.Germ (p : Filter ℕ) (κ →₀ ℚ)))) ∧
      (∀ c : A_fam → ℚ, (∀ n ∈ S.A, ∑ f : A_fam, c f • f.1 n = 0) → c = 0) ∧
      (∀ c : C_fam → ℚ, (∀ n ∈ S.A, ∑ h : C_fam, c h • h.1 n = 0) → c = 0) ∧
      (∀ n ∈ S.A, ∀ f ∈ A_fam, f n = ∑ h ∈ C_fam, (M f h : ℚ) • h n) ∧
      (∀ n ∈ S.A, ∀ h ∈ C_fam, h n = (1 / (S.T : ℚ) ^ 2) • ∑ f ∈ A_fam, (N h f : ℚ) • f n)
    refine ⟨fun _ hn ↦ (hA_sub hn).1.1, hA_p,
      fun n _ f hf ↦ intToRatFinsupp_of_ratCommonDenom_dvd (hK_A n f hf),
      fun n _ h hh ↦ intToRatFinsupp_of_ratCommonDenom_dvd (hK_C n h hh), ?_, ?_, ?_,
      fun c hc ↦ funext (Fintype.linearIndependent_iff.mp hLI_A c (hsum0 A_fam c hc)),
      fun c hc ↦ funext (Fintype.linearIndependent_iff.mp hLI_C_ult c (hsum0 C_fam c hc)),
      fun n _ f hf ↦ by simpa only [Finset.sum_apply, Pi.smul_apply] using congrFun (hM_eq f hf) n,
      fun n _ h hh ↦ by
        simpa only [S, Finset.sum_apply, Pi.smul_apply] using congrFun (hN_eq h hh) n⟩
    · intro h hh
      rcases Finset.mem_image.mp hh with ⟨u, hu, rfl⟩
      rcases Finset.mem_biUnion.mp hu with ⟨i, _, hui⟩
      rcases Finset.mem_biUnion.mp hui with ⟨j, _, huj⟩
      exact ⟨φ_scale u, (mem_stackLayerUnion_iff S _).mpr ⟨i, j, Finset.mem_image_of_mem _ huj⟩,
        fun _ _ ↦ rfl⟩
    · intro g hg
      obtain ⟨i, j, hgij⟩ := (mem_stackLayerUnion_iff S g).mp hg
      rcases Finset.mem_image.mp hgij with ⟨u, hu, rfl⟩
      exact ⟨(1 / (T : ℚ)) • u, Finset.mem_image_of_mem _ (hmem_Craw hu), fun _ _ ↦ rfl⟩
    · let ulm : (ℕ → (κ →₀ ℚ)) →ₗ[ℚ] Filter.Germ (p : Filter ℕ) (κ →₀ ℚ) :=
        ⟨⟨Filter.Germ.ofFun, fun _ _ ↦ Filter.Germ.coe_add _ _⟩,
          fun q _ ↦ Filter.Germ.coe_smul q _⟩
      have hmap : (Submodule.span ℚ (A_fam : Set _)).map ulm =
          (Submodule.span ℚ (C_fam : Set _)).map ulm := by rw [hW_ext_eq, hC_fam_span]
      rw [LinearMap.map_span, LinearMap.map_span, Set.image_eq_range, Set.image_eq_range] at hmap
      exact hmap

end RationalStackAssembly

section StrictConstCoordCounterexample

private lemma f_ce_emb_apply {κ : Type*} (e : ℕ ↪ κ) (n m : ℕ) :
    (∑ k ∈ Finset.range (n + 1), chi (e k)) (e m) = if m ≤ n then 1 else 0 := by
  simp only [Finset.sum_apply']
  by_cases hm : m ≤ n
  · rw [ite_eq_left hm, Finset.sum_eq_single m]
    · exact chi_self_eq (e m)
    · intro k _ hk; exact chi_ne_eq (e.injective.ne hk)
    · exact fun habs ↦ absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hm)) habs
  · rw [ite_eq_right hm]
    refine Finset.sum_eq_zero fun k hk ↦ chi_ne_eq (e.injective.ne ?_)
    have hlt : k < n + 1 := Finset.mem_range.mp hk; omega

private lemma f_ce_emb_apply_notMem_range {κ : Type*} (e : ℕ ↪ κ) (n : ℕ) {μ : κ}
    (hμ : μ ∉ Set.range e) : (∑ k ∈ Finset.range (n + 1), chi (e k)) μ = 0 := by
  simp only [Finset.sum_apply']
  exact Finset.sum_eq_zero fun k _ ↦ chi_ne_eq fun hEq ↦ hμ ⟨k, hEq⟩

private lemma counterexample_lema3_1_strictConstCoord_of_emb {κ : Type*} (e : ℕ ↪ κ) :
    let f_ce : ℕ → (κ →₀ ℚ) := fun n ↦ ∑ k ∈ Finset.range (n + 1), chi (e k)
    (∀ (p : Ultrafilter ℕ), p.IsFree →
      LinearIndependent ℚ
        (Sum.elim (fun f : ({f_ce} : Finset (ℕ → (κ →₀ ℚ))) ↦
            (f.1 : Filter.Germ (p : Filter ℕ) (κ →₀ ℚ)))
          (fun α : κ ↦ (constSeq (chi α) : Filter.Germ (p : Filter ℕ) (κ →₀ ℚ))))) ∧
    ¬ ∃ (S : RationalStack κ) (A_fam C_fam : Finset (ℕ → (κ →₀ ℚ)))
        (M N : (ℕ → (κ →₀ ℚ)) → (ℕ → (κ →₀ ℚ)) → ℤ),
        (∀ f, f ∈ A_fam ↔ f = f_ce ∨ ∃ i : Fin S.k0, f = constSeq (chi (S.nu i))) ∧
        S.HasStrictConstCoord ∧
        (∀ n ∈ S.A, ∀ h ∈ C_fam, ∃ g : κ →₀ ℤ, intToRatFinsupp g = (S.K n : ℚ) • h n) ∧
        (∀ h ∈ C_fam, ∃ g ∈ stackLayerUnion S, ∀ n ∈ S.A, arcSolverIntScale S.K h n = g n) ∧
        (∀ g ∈ stackLayerUnion S, ∃ h ∈ C_fam, ∀ n ∈ S.A, arcSolverIntScale S.K h n = g n) ∧
        (∀ n ∈ S.A, ∀ f ∈ A_fam, f n = ∑ h ∈ C_fam, (M f h : ℚ) • h n) ∧
        (∀ n ∈ S.A, ∀ h ∈ C_fam,
          h n = (1 / (S.T : ℚ) ^ 2) • ∑ f ∈ A_fam, (N h f : ℚ) • f n) := by
  classical
  dsimp only
  let f_ce : ℕ → (κ →₀ ℚ) := fun n ↦ ∑ k ∈ Finset.range (n + 1), chi (e k)
  refine ⟨fun p hp ↦ ?_, ?_⟩
  · rw [linearIndependent_iff']; intro s c hc idx hidx
    let sR : Finset κ := s.biUnion fun x ↦ Sum.elim (fun _ ↦ ∅) (fun α ↦ {α}) x
    obtain ⟨_, ⟨k₀, rfl⟩, hk₀_not⟩ :=
      ((Set.infinite_range_of_injective e.injective).sdiff sR.finite_toSet).nonempty
    have h_ev_at : ∀ γ : κ, {n : ℕ | (∑ x ∈ s, c x • Sum.elim (fun f : ({f_ce} : Finset _) ↦ f.1)
        (fun α : κ ↦ constSeq (chi α)) x) n γ = 0} ∈ p := fun γ ↦ by
      have hmk : (((∑ x ∈ s, c x • Sum.elim (fun f : ({f_ce} : Finset _) ↦ f.1)
          (fun α : κ ↦ constSeq (chi α)) x : ℕ → (κ →₀ ℚ)) :
          Filter.Germ (p : Filter ℕ) (κ →₀ ℚ))) = 0 := by
        rw [← Filter.Germ.coe_coeAddHom (l := (p : Filter ℕ)), map_sum]
        exact (Finset.sum_congr rfl fun x _ ↦ by
          rw [Filter.Germ.coe_coeAddHom, Filter.Germ.coe_smul]; cases x <;> rfl).trans hc
      exact Filter.mem_of_superset
        (Filter.Germ.coe_eq.mp (hmk.trans (Filter.Germ.coe_zero (l := (p : Filter ℕ))).symm))
        fun n hn ↦ DFunLike.congr_fun hn γ
    have hc_inl : ∀ f : ({f_ce} : Finset _), Sum.inl f ∈ s → c (Sum.inl f) = 0 := fun f hf ↦ by
      have hf_eq : f = ⟨f_ce, Finset.mem_singleton_self f_ce⟩ := Subsingleton.elim _ _
      subst hf_eq
      obtain ⟨n, hn_ge, hn_z⟩ := Filter.nonempty_of_mem
        (Filter.inter_mem (hp.le_atTop (Filter.Ici_mem_atTop k₀)) (h_ev_at (e k₀)))
      change k₀ ≤ n at hn_ge
      change (∑ x ∈ s, c x • Sum.elim (fun f : ({f_ce} : Finset _) ↦ f.1)
        (fun α : κ ↦ constSeq (chi α)) x) n (e k₀) = 0 at hn_z
      simp only [Finset.sum_apply, Finset.sum_apply', Pi.smul_apply, Finsupp.smul_apply,
        smul_eq_mul] at hn_z
      rw [Finset.sum_eq_single (Sum.inl ⟨f_ce, Finset.mem_singleton_self f_ce⟩)] at hn_z
      · dsimp only [Sum.elim_inl, f_ce] at hn_z
        rw [f_ce_emb_apply, ite_eq_left hn_ge, mul_one] at hn_z; exact hn_z
      · rintro (g | α) hmem hne
        · exact absurd (congrArg Sum.inl (Subsingleton.elim g _)) hne
        · have hα_ne : α ≠ e k₀ := fun hEq ↦ hk₀_not
            (hEq ▸ Finset.mem_biUnion.mpr ⟨Sum.inr α, hmem, Finset.mem_singleton_self α⟩)
          dsimp only [Sum.elim_inr]; rw [constSeq_apply, chi_ne_eq hα_ne, mul_zero]
      · exact fun habs ↦ absurd hf habs
    cases idx with
    | inl f => exact hc_inl f hidx
    | inr β =>
      obtain ⟨n, hn_z⟩ := Filter.nonempty_of_mem (h_ev_at β)
      change (∑ x ∈ s, c x • Sum.elim (fun f : ({f_ce} : Finset _) ↦ f.1)
        (fun α : κ ↦ constSeq (chi α)) x) n β = 0 at hn_z
      simp only [Finset.sum_apply, Finset.sum_apply', Pi.smul_apply, Finsupp.smul_apply,
        smul_eq_mul] at hn_z
      rw [Finset.sum_eq_single (Sum.inr β)] at hn_z
      · dsimp only [Sum.elim_inr] at hn_z
        rw [constSeq_apply, chi_self_eq, mul_one] at hn_z; exact hn_z
      · rintro (g | α) hmem hne
        · rw [hc_inl g hmem, zero_mul]
        · dsimp only [Sum.elim_inr]
          rw [constSeq_apply, chi_ne_eq (fun hEq ↦ hne (congrArg Sum.inr hEq)), mul_zero]
      · exact fun habs ↦ absurd hidx habs
  · rintro ⟨S, A_fam, C_fam, M, N, hA_mem, hStrict, hC_int, hC_in_B, hB_in_C, hM, hN⟩
    have hK_pos : ∀ n : ℕ, 0 < S.K n := fun n ↦ lt_of_lt_of_le Nat.zero_lt_two (S.hK_ge n)
    have hg_div : ∀ h ∈ C_fam, ∀ n ∈ S.A, ∀ μ : κ,
        ((arcSolverIntScale S.K h n μ : ℚ) / (S.K n : ℚ)) = h n μ := fun h hh n hn μ ↦ by
      obtain ⟨g, hg⟩ := hC_int n hn h hh
      rw [arcSolverIntScale_eq_of_intToRatFinsupp hg]
      have hv := DFunLike.congr_fun hg μ
      simp only [intToRatFinsupp_apply, Finsupp.smul_apply, smul_eq_mul] at hv
      rw [hv, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (hK_pos n).ne')]
    have hh_ev_const : ∀ μ : κ, ∃ Nμ : ℕ, ∀ h ∈ C_fam, ∀ n₁ ∈ S.A, ∀ n₂ ∈ S.A,
        Nμ ≤ n₁ → Nμ ≤ n₂ → h n₁ μ = h n₂ μ := fun μ ↦ by
      have hf_ev : ∃ Nμ : ℕ, ∀ n₁ n₂ : ℕ, Nμ ≤ n₁ → Nμ ≤ n₂ → f_ce n₁ μ = f_ce n₂ μ := by
        by_cases hμ : μ ∈ Set.range e
        · rcases hμ with ⟨m, rfl⟩
          exact ⟨m, fun n₁ n₂ h1 h2 ↦ by
            simp only [f_ce, f_ce_emb_apply, ite_eq_left h1, ite_eq_left h2]⟩
        · exact ⟨0, fun n₁ n₂ _ _ ↦ by simp only [f_ce, f_ce_emb_apply_notMem_range e _ hμ]⟩
      obtain ⟨Nμ, hNμ⟩ := hf_ev
      refine ⟨Nμ, fun h hh n₁ hn₁ n₂ hn₂ h1 h2 ↦ ?_⟩
      have hf_eq : ∀ f ∈ A_fam, f n₁ μ = f n₂ μ := fun f hf ↦ by
        rcases (hA_mem f).mp hf with rfl | ⟨i, rfl⟩
        · exact hNμ n₁ n₂ h1 h2
        · rfl
      have hN1 := DFunLike.congr_fun (hN n₁ hn₁ h hh) μ
      have hN2 := DFunLike.congr_fun (hN n₂ hn₂ h hh) μ
      simp only [Finsupp.smul_apply, Finset.sum_apply', smul_eq_mul] at hN1 hN2
      rw [hN1, hN2]; congr 1; exact Finset.sum_congr rfl fun f hf ↦ by rw [hf_eq f hf]
    have hneBot_A : Filter.NeBot (Filter.atTop ⊓ Filter.principal S.A) := by
      rw [Filter.neBot_iff]; intro hbot
      have hemp : (∅ : Set ℕ) ∈ Filter.atTop ⊓ Filter.principal S.A := by rw [hbot]; trivial
      rcases Filter.eventually_atTop.mp (Filter.mem_inf_principal.mp hemp) with ⟨N₀, hN₀⟩
      obtain ⟨m, hmA, hm_gt⟩ := S.hA.exists_gt N₀; exact hN₀ m hm_gt.le hmA
    have hconst_layer_eq : ∀ (i : Fin S.k0) (j : Fin (S.l ⟨i.1, lt_of_lt_of_le i.2 S.hk01⟩))
        (g : ℕ → (κ →₀ ℤ)), g ∈ S.B ⟨i.1, lt_of_lt_of_le i.2 S.hk01⟩ j →
        g = fun n : ℕ ↦ ((S.K n / S.T : ℕ) : ℤ) • chiInt (S.nu i) := by
      intro i j g hg
      let i' : Fin S.k1 := ⟨i.1, lt_of_lt_of_le i.2 S.hk01⟩
      let g_nu : ℕ → (κ →₀ ℤ) := fun n ↦ ((S.K n / S.T : ℕ) : ℤ) • chiInt (S.nu i)
      obtain ⟨j_s, hj_s⟩ := S.prop_viii i
      obtain ⟨h, hhC, hh_eq⟩ := hB_in_C g ((mem_stackLayerUnion_iff S g).mpr ⟨i', j, hg⟩)
      obtain ⟨N_nu, hN_nu⟩ := hh_ev_const (S.nu i)
      obtain ⟨n_ref, hn_refA, hn_ref_gt⟩ := S.hA.exists_gt N_nu
      let q : ℚ := h n_ref (S.nu i)
      have hq_ne : q ≠ 0 := fun hq0 ↦ by
        have hsupp := S.prop_iii i' j g hg n_ref hn_refA
        rw [S.prop_i i n_ref hn_refA, ← hh_eq n_ref hn_refA, Finsupp.mem_support_iff] at hsupp
        have hv := hg_div h hhC n_ref hn_refA (S.nu i)
        rw [show h n_ref (S.nu i) = 0 from hq0] at hv
        have hz0 : (arcSolverIntScale S.K h n_ref (S.nu i) : ℚ) = 0 :=
          (div_eq_zero_iff.mp hv).resolve_right (Nat.cast_ne_zero.mpr (hK_pos n_ref).ne')
        exact hsupp (by exact_mod_cast hz0)
      let r : ℚ := q * (S.T : ℚ)
      have hr_ne : r ≠ 0 := mul_ne_zero hq_ne (Nat.cast_ne_zero.mpr S.hT.ne')
      have hrat_ev : (fun n ↦ (g n (S.zeta i' n) : ℝ) / (g_nu n (S.zeta i' n) : ℝ))
          =ᶠ[Filter.atTop ⊓ Filter.principal S.A] fun _ ↦ (r : ℝ) := by
        refine Filter.mem_inf_principal.mpr
          (Filter.eventually_atTop.mpr ⟨n_ref, fun n hn_ge hnA ↦ ?_⟩)
        change (g n (S.zeta i' n) : ℝ) / (g_nu n (S.zeta i' n) : ℝ) = (r : ℝ)
        rw [S.prop_i i n hnA, ← hh_eq n hnA]
        have hg_q : (arcSolverIntScale S.K h n (S.nu i) : ℚ) = (S.K n : ℚ) * q := by
          have hv := hg_div h hhC n hnA (S.nu i)
          rw [hN_nu h hhC n hnA n_ref hn_refA (le_trans hn_ref_gt.le hn_ge) hn_ref_gt.le] at hv
          rw [mul_comm]; exact (div_eq_iff (Nat.cast_ne_zero.mpr (hK_pos n).ne')).mp hv
        have hg_r : (arcSolverIntScale S.K h n (S.nu i) : ℝ) = (S.K n : ℝ) * (q : ℝ) := by
          exact_mod_cast hg_q
        have hgnu_r : (g_nu n (S.nu i) : ℝ) = (S.K n : ℝ) / (S.T : ℝ) := by
          dsimp only [g_nu]; rw [Finsupp.smul_apply, chiInt_self_eq, smul_eq_mul, mul_one,
            Int.cast_natCast]
          exact (eq_div_iff (Nat.cast_ne_zero.mpr S.hT.ne')).mpr
            (by exact_mod_cast Nat.div_mul_cancel (dvd_of_mul_left_dvd (S.hK_dvd n hnA)))
        have hKn_ne : (S.K n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hK_pos n).ne'
        have hST_ne : (S.T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr S.hT.ne'
        rw [hg_r, hgnu_r]; dsimp only [r]; push_cast; field_simp [hKn_ne, hST_ne]
      have hlim_r : Filter.Tendsto
          (fun n ↦ (g n (S.zeta i' n) : ℝ) / (g_nu n (S.zeta i' n) : ℝ))
          (Filter.atTop ⊓ Filter.principal S.A) (nhds (r : ℝ)) :=
        tendsto_const_nhds.congr' hrat_ev.symm
      have hj_eq : j = j_s := by
        rcases lt_trichotomy j.1 j_s.1 with hlt | heq | hgt
        · exfalso
          have h0 := (S.prop_vii i' j j_s hlt g_nu hj_s g hg).2
          have hinv : Filter.Tendsto
              (fun n ↦ (g_nu n (S.zeta i' n) : ℝ) / (g n (S.zeta i' n) : ℝ))
              (Filter.atTop ⊓ Filter.principal S.A) (nhds ((r : ℝ)⁻¹)) :=
            (hlim_r.inv₀ (Rat.cast_ne_zero.mpr hr_ne)).congr fun _ ↦ inv_div _ _
          exact inv_ne_zero (Rat.cast_ne_zero.mpr hr_ne) (tendsto_nhds_unique hinv h0)
        · exact Fin.ext heq
        · exact absurd (tendsto_nhds_unique hlim_r (S.prop_vii i' j_s j hgt g hg g_nu hj_s).2)
            (Rat.cast_ne_zero.mpr hr_ne)
      subst hj_eq
      obtain ⟨h_star, hh_star, θ, hθ_lim, hθ_li⟩ := S.prop_vi i' j
      have hmul_ev : (fun n ↦ (g n (S.zeta i' n) : ℝ) / (h_star n (S.zeta i' n) : ℝ))
          =ᶠ[Filter.atTop ⊓ Filter.principal S.A]
            fun n ↦ (r : ℝ) * ((g_nu n (S.zeta i' n) : ℝ) / (h_star n (S.zeta i' n) : ℝ)) := by
        filter_upwards [hrat_ev,
          Filter.mem_inf_principal.mpr (Filter.Eventually.of_forall fun _ hn ↦ hn)] with n hr_n hnA
        have hgnu_nz : (g_nu n (S.zeta i' n) : ℝ) ≠ 0 :=
          Int.cast_ne_zero.mpr (Finsupp.mem_support_iff.mp (S.prop_iii i' j g_nu hj_s n hnA))
        rw [← hr_n, div_mul_div_cancel₀ hgnu_nz]
      have hθ_eq : θ ⟨g, hg⟩ = r • θ ⟨g_nu, hj_s⟩ := by
        have hlim2 : Filter.Tendsto
            (fun n ↦ (g n (S.zeta i' n) : ℝ) / (h_star n (S.zeta i' n) : ℝ))
            (Filter.atTop ⊓ Filter.principal S.A) (nhds ((r : ℝ) * θ ⟨g_nu, hj_s⟩)) :=
          ((hθ_lim ⟨g_nu, hj_s⟩).const_mul (r : ℝ)).congr' hmul_ev.symm
        simpa only [Rat.smul_def] using tendsto_nhds_unique (hθ_lim ⟨g, hg⟩) hlim2
      by_contra hne_g
      have hne_sub : (⟨g, hg⟩ : S.B i' j) ≠ ⟨g_nu, hj_s⟩ :=
        fun hEq ↦ hne_g (congrArg Subtype.val hEq)
      let c_θ : S.B i' j → ℚ := fun x ↦
        if x = ⟨g, hg⟩ then 1 else if x = ⟨g_nu, hj_s⟩ then -r else 0
      have hc_sum : ∑ x : S.B i' j, c_θ x • θ x = 0 := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ ⟨g, hg⟩),
          ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne_sub.symm, Finset.mem_univ _⟩)]
        have hrest : ∑ x ∈ (Finset.univ.erase ⟨g, hg⟩).erase ⟨g_nu, hj_s⟩, c_θ x • θ x = 0 :=
          Finset.sum_eq_zero fun x hx ↦ by
            simp [c_θ, (Finset.mem_erase.mp hx).1,
              (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1]
        rw [hrest, add_zero, show c_θ ⟨g, hg⟩ = 1 from ite_eq_left rfl,
          show c_θ ⟨g_nu, hj_s⟩ = -r from by simp [c_θ, hne_sub.symm],
          one_smul, neg_smul, hθ_eq, add_neg_cancel]
      exact one_ne_zero (by
        simpa [c_θ] using Fintype.linearIndependent_iff.mp hθ_li c_θ hc_sum ⟨g, hg⟩ : (1 : ℚ) = 0)
    obtain ⟨n₀, hn₀A⟩ := S.hA.nonempty
    have hfin_pre : (e ⁻¹' Set.range S.nu).Finite :=
      (Set.finite_range S.nu).preimage e.injective.injOn
    obtain ⟨k₁, hk₁_not, hk₁_gt⟩ := ((Set.infinite_univ (α := ℕ)).sdiff hfin_pre).exists_gt n₀
    have hμ₁_not_nu : ∀ i : Fin S.k0, S.nu i ≠ e k₁ := fun i hEq ↦ hk₁_not.2 ⟨i, hEq⟩
    have hex_inf_h : ∃ h₀ ∈ C_fam, {n : ℕ | n ∈ S.A ∧ h₀ n (e k₁) ≠ 0}.Infinite := by
      by_contra hall_fin; push Not at hall_fin
      have hcov : S.A \ Finset.range k₁ ⊆ ⋃ h ∈ C_fam, {n : ℕ | n ∈ S.A ∧ h n (e k₁) ≠ 0} := by
        intro n ⟨hnA, hn_not_lt⟩
        have hn_ge : k₁ ≤ n := Nat.le_of_not_lt (Finset.mem_range.not.mp hn_not_lt)
        by_contra hnone
        have hf_eq := DFunLike.congr_fun
          (hM n hnA f_ce ((hA_mem f_ce).mpr (Or.inl rfl))) (e k₁)
        dsimp only [f_ce] at hf_eq; rw [f_ce_emb_apply, ite_eq_left hn_ge] at hf_eq
        simp only [Finset.sum_apply', Finsupp.smul_apply, smul_eq_mul] at hf_eq
        have hsum0 : ∑ x ∈ C_fam, (M f_ce x : ℚ) * x n (e k₁) = 0 :=
          Finset.sum_eq_zero fun x hx ↦ by
            have hx0 : x n (e k₁) = 0 := by
              by_contra hx_nz; exact hnone (Set.mem_iUnion₂.mpr ⟨x, hx, hnA, hx_nz⟩)
            rw [hx0, mul_zero]
        rw [hsum0] at hf_eq; exact one_ne_zero hf_eq
      exact (S.hA.sdiff (Finset.finite_toSet _))
        ((C_fam.finite_toSet.biUnion fun h hh ↦ hall_fin h hh).subset hcov)
    obtain ⟨h₀, hh₀C, hh₀_inf⟩ := hex_inf_h
    obtain ⟨g₀, hg₀_mem, hg₀_eq⟩ := hC_in_B h₀ hh₀C
    obtain ⟨i₀, j₀, hg₀_B⟩ := (mem_stackLayerUnion_iff S g₀).mp hg₀_mem
    have hg₀_supp_inf : {n : ℕ | n ∈ S.A ∧ e k₁ ∈ (g₀ n).support}.Infinite := by
      refine hh₀_inf.mono ?_; rintro n ⟨hnA, hnz⟩
      exact ⟨hnA, Finsupp.mem_support_iff.mpr fun h0 ↦ hnz <| by
        have hv := hg_div h₀ hh₀C n hnA (e k₁)
        rw [hg₀_eq n hnA, h0, Int.cast_zero, zero_div] at hv; exact hv.symm⟩
    have hi₀_ge : S.k0 ≤ i₀.1 := by
      by_contra hlt; push Not at hlt
      have hg₀_nu := hconst_layer_eq ⟨i₀.1, hlt⟩ j₀ g₀ hg₀_B
      obtain ⟨n, _, hsupp⟩ := hg₀_supp_inf.nonempty
      rw [hg₀_nu, Finsupp.mem_support_iff, Finsupp.smul_apply,
        chiInt_ne_eq (hμ₁_not_nu ⟨i₀.1, hlt⟩), smul_zero] at hsupp
      exact hsupp rfl
    obtain ⟨c, hc_all⟩ := hStrict (e k₁) i₀ hi₀_ge j₀ g₀ hg₀_B hg₀_supp_inf
    have hc0 : c = 0 := by
      have hc_n₀ := hc_all n₀ hn₀A
      rw [← hg₀_eq n₀ hn₀A, hg_div h₀ hh₀C n₀ hn₀A (e k₁)] at hc_n₀
      have hN0 := DFunLike.congr_fun (hN n₀ hn₀A h₀ hh₀C) (e k₁)
      simp only [Finsupp.smul_apply, Finset.sum_apply', smul_eq_mul] at hN0
      have hsum0 : ∑ f ∈ A_fam, (N h₀ f : ℚ) * f n₀ (e k₁) = 0 :=
        Finset.sum_eq_zero fun f hf ↦ by
          rcases (hA_mem f).mp hf with rfl | ⟨i, rfl⟩
          · simp [f_ce_emb_apply, not_le.mpr hk₁_gt]
          · rw [constSeq_apply, chi_ne_eq (hμ₁_not_nu i), mul_zero]
      rw [hsum0, mul_zero] at hN0; exact hc_n₀.symm.trans hN0
    obtain ⟨n₁, hn₁A, hn₁_nz⟩ := hh₀_inf.nonempty
    have hc_n₁ := hc_all n₁ hn₁A
    rw [← hg₀_eq n₁ hn₁A, hg_div h₀ hh₀C n₁ hn₁A (e k₁), hc0] at hc_n₁
    exact hn₁_nz hc_n₁

/-- Polymorphic counterexample refuting unconditional `RationalStack.HasStrictConstCoord` for
every infinite coordinate type `κ` (and in particular every cardinal satisfying the standing
hypothesis $\kappa^{\omega} = \kappa$ of `main.tex:115`). -/
theorem counterexample_lema3_1_strictConstCoord_of_infinite {κ : Type*} [Infinite κ] :
    ∃ f_ce : ℕ → (κ →₀ ℚ),
      (∀ (p : Ultrafilter ℕ), p.IsFree →
        LinearIndependent ℚ
          (Sum.elim (fun f : ({f_ce} : Finset (ℕ → (κ →₀ ℚ))) ↦
              (f.1 : Filter.Germ (p : Filter ℕ) (κ →₀ ℚ)))
            (fun α : κ ↦ (constSeq (chi α) : Filter.Germ (p : Filter ℕ) (κ →₀ ℚ))))) ∧
      ¬ ∃ (S : RationalStack κ) (A_fam C_fam : Finset (ℕ → (κ →₀ ℚ)))
          (M N : (ℕ → (κ →₀ ℚ)) → (ℕ → (κ →₀ ℚ)) → ℤ),
          (∀ f, f ∈ A_fam ↔ f = f_ce ∨ ∃ i : Fin S.k0, f = constSeq (chi (S.nu i))) ∧
          S.HasStrictConstCoord ∧
          (∀ n ∈ S.A, ∀ h ∈ C_fam, ∃ g : κ →₀ ℤ, intToRatFinsupp g = (S.K n : ℚ) • h n) ∧
          (∀ h ∈ C_fam, ∃ g ∈ stackLayerUnion S, ∀ n ∈ S.A, arcSolverIntScale S.K h n = g n) ∧
          (∀ g ∈ stackLayerUnion S, ∃ h ∈ C_fam, ∀ n ∈ S.A, arcSolverIntScale S.K h n = g n) ∧
          (∀ n ∈ S.A, ∀ f ∈ A_fam, f n = ∑ h ∈ C_fam, (M f h : ℚ) • h n) ∧
          (∀ n ∈ S.A, ∀ h ∈ C_fam,
            h n = (1 / (S.T : ℚ) ^ 2) • ∑ f ∈ A_fam, (N h f : ℚ) • f n) :=
  ⟨_, counterexample_lema3_1_strictConstCoord_of_emb (Infinite.natEmbedding κ)⟩

/-- Explicit instantiation of `counterexample_lema3_1_strictConstCoord_of_infinite` at `κ = ℝ`,
verifying the paper's standing cardinal hypothesis $\kappa^{\omega} = \kappa$
(`Cardinal.mk ℝ ^ Cardinal.aleph0 = Cardinal.mk ℝ`) together with the refutation of
`RationalStack.HasStrictConstCoord`. -/
theorem counterexample_lema3_1_strictConstCoord_real :
    Cardinal.mk ℝ ^ Cardinal.aleph0 = Cardinal.mk ℝ ∧
    ∃ f_ce : ℕ → (ℝ →₀ ℚ),
      (∀ (p : Ultrafilter ℕ), p.IsFree →
        LinearIndependent ℚ
          (Sum.elim (fun f : ({f_ce} : Finset (ℕ → (ℝ →₀ ℚ))) ↦
              (f.1 : Filter.Germ (p : Filter ℕ) (ℝ →₀ ℚ)))
            (fun α : ℝ ↦ (constSeq (chi α) : Filter.Germ (p : Filter ℕ) (ℝ →₀ ℚ))))) ∧
      ¬ ∃ (S : RationalStack ℝ) (A_fam C_fam : Finset (ℕ → (ℝ →₀ ℚ)))
          (M N : (ℕ → (ℝ →₀ ℚ)) → (ℕ → (ℝ →₀ ℚ)) → ℤ),
          (∀ f, f ∈ A_fam ↔ f = f_ce ∨ ∃ i : Fin S.k0, f = constSeq (chi (S.nu i))) ∧
          S.HasStrictConstCoord ∧
          (∀ n ∈ S.A, ∀ h ∈ C_fam, ∃ g : ℝ →₀ ℤ, intToRatFinsupp g = (S.K n : ℚ) • h n) ∧
          (∀ h ∈ C_fam, ∃ g ∈ stackLayerUnion S, ∀ n ∈ S.A, arcSolverIntScale S.K h n = g n) ∧
          (∀ g ∈ stackLayerUnion S, ∃ h ∈ C_fam, ∀ n ∈ S.A, arcSolverIntScale S.K h n = g n) ∧
          (∀ n ∈ S.A, ∀ f ∈ A_fam, f n = ∑ h ∈ C_fam, (M f h : ℚ) • h n) ∧
          (∀ n ∈ S.A, ∀ h ∈ C_fam,
            h n = (1 / (S.T : ℚ) ^ 2) • ∑ f ∈ A_fam, (N h f : ℚ) • f n) :=
  ⟨by rw [Cardinal.mk_real, Cardinal.continuum_power_aleph0],
    counterexample_lema3_1_strictConstCoord_of_infinite⟩

/-- Counterexample refuting unconditional `RationalStack.HasStrictConstCoord` in the setting of
`prop_exists_rationalStack`: for `f_ce n = ∑ k ∈ Finset.range (n + 1), chi k` in `ℕ →₀ ℚ`,
`{[f_ce]_p} ∪ {[constSeq (chi α)]_p | α ∈ ℕ}` is $\mathbb{Q}$-linearly independent in
`Filter.Germ (p : Filter ℕ) (ℕ →₀ ℚ)` for every free ultrafilter `p`, yet no rational stack
`S : RationalStack ℕ` satisfying `(a)`, `(c)`, and `(d)` can satisfy `S.HasStrictConstCoord`. -/
theorem counterexample_lema3_1_strictConstCoord :
    let f_ce : ℕ → (ℕ →₀ ℚ) := fun n ↦ ∑ k ∈ Finset.range (n + 1), chi k
    (∀ (p : Ultrafilter ℕ), p.IsFree →
      LinearIndependent ℚ
        (Sum.elim (fun f : ({f_ce} : Finset (ℕ → (ℕ →₀ ℚ))) ↦
            (f.1 : Filter.Germ (p : Filter ℕ) (ℕ →₀ ℚ)))
          (fun α : ℕ ↦ (constSeq (chi α) : Filter.Germ (p : Filter ℕ) (ℕ →₀ ℚ))))) ∧
    ¬ ∃ (S : RationalStack ℕ) (C_fam : Finset (ℕ → (ℕ →₀ ℚ)))
        (M N : (ℕ → (ℕ →₀ ℚ)) → (ℕ → (ℕ →₀ ℚ)) → ℤ),
        let A_fam : Finset (ℕ → (ℕ →₀ ℚ)) := by
          classical
          exact {f_ce} ∪ Finset.univ.image (fun i : Fin S.k0 ↦ constSeq (chi (S.nu i)))
        S.HasStrictConstCoord ∧
        (∀ n ∈ S.A, ∀ h ∈ C_fam, ∃ g : ℕ →₀ ℤ, intToRatFinsupp g = (S.K n : ℚ) • h n) ∧
        (∀ h ∈ C_fam, ∃ g ∈ stackLayerUnion S, ∀ n ∈ S.A, arcSolverIntScale S.K h n = g n) ∧
        (∀ g ∈ stackLayerUnion S, ∃ h ∈ C_fam, ∀ n ∈ S.A, arcSolverIntScale S.K h n = g n) ∧
        (∀ n ∈ S.A, ∀ f ∈ A_fam, f n = ∑ h ∈ C_fam, (M f h : ℚ) • h n) ∧
        (∀ n ∈ S.A, ∀ h ∈ C_fam,
          h n = (1 / (S.T : ℚ) ^ 2) • ∑ f ∈ A_fam, (N h f : ℚ) • f n) := by
  obtain ⟨hLI, hno⟩ := counterexample_lema3_1_strictConstCoord_of_emb (Function.Embedding.refl ℕ)
  refine ⟨hLI, fun ⟨S, C_fam, M, N, hStrict, hC_int, hC_in_B, hB_in_C, hM, hN⟩ ↦ ?_⟩
  classical
  refine hno ⟨S, {fun n ↦ ∑ k ∈ Finset.range (n + 1), chi k} ∪
      Finset.univ.image (fun i : Fin S.k0 ↦ constSeq (chi (S.nu i))),
    C_fam, M, N, fun f ↦ ?_, hStrict, hC_int, hC_in_B, hB_in_C, hM, hN⟩
  simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_image, Finset.mem_univ, true_and]
  exact or_congr_right (exists_congr fun _ ↦ eq_comm)

end StrictConstCoordCounterexample

end Papers.arxiv_2210_08688
