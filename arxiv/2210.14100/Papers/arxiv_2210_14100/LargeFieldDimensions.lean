module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simon R. Blackburn, Jessica Claridge, "The
   Capacity of a Finite Field Matrix Channel", arXiv:2210.14100,
   https://arxiv.org/abs/2210.14100, DOI: https://doi.org/10.1109/tit.2025.3536077. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_14100.RowSpaceRank

/-!
# Large-Field Subspace Intersection and Generic Matrix Dimensions

This module formalizes the uniform subspace-intersection asymptotics and generic channel matrix
dimension bounds ( and ) of
Simon R. Blackburn and Jessica Claridge, *The Capacity of a Finite Field Matrix Channel*
(`arXiv:2210.14100`).

## Main declarations

- `probSubspaceInfDimEq`, `probSubspaceInfDimEq_def`, `probSubspaceInfDimEq_eq_of_le`,
  `probSubspaceInfDimEq_zero`, `probSubspaceInfDimEq_of_add_le`,
  `probSubspaceInfDimEq_sub_of_le_add`, `lem_subspace_intersection`,
  `lem_subspace_intersection_int`: uniform independent subspace-intersection probability over a
  finite field, exact Gaussian $q$-binomial closed forms, and $q \to \infty$ convergence to $1$.
- `probGenericDimensions`, `probGenericDimensions_def`, `probGenericDimensions_eq_pair`,
  `le_probGenericDimensions`, `lem_generic_dimensions`, `lem_generic_dimensions_int`: uniform
  channel-dimension probability for $Y = A(X + W)$, left $\mathrm{GL}_n(F)$-invariance reduction,
  finite-$q$ lower bound via quotient projection and conditional affine row shifts, and
  $q \to \infty$ convergence to $1$.

## Source correspondence

- `main.tex` (`arXiv:2210.14100`):
  - : `probSubspaceInfDimEq`, `probSubspaceInfDimEq_eq_of_le`,
    `probSubspaceInfDimEq_of_add_le`, `probSubspaceInfDimEq_sub_of_le_add`,
    `lem_subspace_intersection`, `lem_subspace_intersection_int`.
  - , , ,
    : `probGenericDimensions`, `probGenericDimensions_eq_pair`,
    `le_probGenericDimensions`, `lem_generic_dimensions`, `lem_generic_dimensions_int`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2210_14100

open Filter Topology
open scoped BigOperators ENNReal Matrix

section InternalHelpers

private lemma toReal_toOuterMeasure_uniformFintype {α : Type*} [Fintype α] [Nonempty α]
    (s : Set α) [DecidablePred (· ∈ s)] :
    ((PMF.uniformFintype α).toOuterMeasure s).toReal =
      ((Finset.univ.filter (· ∈ s)).card : ℝ) / (Fintype.card α : ℝ) := by
  have hsum : (PMF.uniformFintype α).toOuterMeasure s =
      ((Finset.univ.filter (· ∈ s)).card : ℝ≥0∞) * (Fintype.card α : ℝ≥0∞)⁻¹ := by
    rw [PMF.toOuterMeasure_apply, tsum_fintype]
    trans ∑ x ∈ Finset.univ.filter (· ∈ s), (Fintype.card α : ℝ≥0∞)⁻¹
    · rw [Finset.sum_filter]
      exact Finset.sum_congr rfl fun x _ ↦ by by_cases hxs : x ∈ s <;> simp [hxs]
    · rw [Finset.sum_const, nsmul_eq_mul]
  rw [hsum, ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_inv,
    ENNReal.toReal_natCast, div_eq_mul_inv]

private lemma toReal_toOuterMeasure_uniformFintype_le_one {α : Type*} [Fintype α] [Nonempty α]
    (s : Set α) : ((PMF.uniformFintype α).toOuterMeasure s).toReal ≤ 1 := by
  classical
  rw [toReal_toOuterMeasure_uniformFintype, div_le_one (by positivity)]
  exact_mod_cast Finset.card_filter_le Finset.univ _

private lemma uniformFintype_congr_fintype {α : Type*} [Nonempty α] (i₁ i₂ : Fintype α)
    (s : Set α) :
    ((@PMF.uniformFintype α i₁ _).toOuterMeasure s).toReal =
      ((@PMF.uniformFintype α i₂ _).toOuterMeasure s).toReal := by
  cases Subsingleton.elim i₁ i₂; rfl

private lemma uniformFintype_prod_right_invariant {α β : Type*} [Fintype α] [Nonempty α]
    [Fintype β] [Nonempty β] (p : α → Prop) :
    ((PMF.uniformFintype (α × β)).toOuterMeasure {q | p q.1}).toReal =
      ((PMF.uniformFintype α).toOuterMeasure {a | p a}).toReal := by
  classical
  rw [toReal_toOuterMeasure_uniformFintype, toReal_toOuterMeasure_uniformFintype]
  have hfilt : (Finset.univ.filter (· ∈ {q : α × β | p q.1})) =
      (Finset.univ.filter (· ∈ {a : α | p a})) ×ˢ (Finset.univ : Finset β) := by ext ⟨a, b⟩; simp
  have hb_pos : (0 : ℝ) < (Fintype.card β : ℝ) := by positivity
  rw [hfilt, Finset.card_product, Finset.card_univ, Fintype.card_prod, Nat.cast_mul, Nat.cast_mul,
    mul_div_mul_right _ _ hb_pos.ne']

private lemma card_inter_div_ge {α : Type*} [Fintype α] [DecidableEq α] (E G : Finset α)
    (hE : 0 < E.card) :
    1 - ((Fintype.card α : ℝ) - (G.card : ℝ)) / (E.card : ℝ) ≤
      ((E ∩ G).card : ℝ) / (E.card : ℝ) := by
  have hunion : (E ∪ G).card ≤ Fintype.card α := Finset.card_le_univ _
  have hiu := Finset.card_inter_add_card_union E G
  have hle : (E.card : ℝ) + (G.card : ℝ) - (Fintype.card α : ℝ) ≤ ((E ∩ G).card : ℝ) := by
    have hreal : (E.card : ℝ) + (G.card : ℝ) ≤ ((E ∩ G).card : ℝ) + (Fintype.card α : ℝ) := by
      exact_mod_cast (by omega : E.card + G.card ≤ (E ∩ G).card + Fintype.card α)
    linarith
  have hE_pos : (0 : ℝ) < (E.card : ℝ) := by exact_mod_cast hE
  calc 1 - ((Fintype.card α : ℝ) - (G.card : ℝ)) / (E.card : ℝ)
      = ((E.card : ℝ) + (G.card : ℝ) - (Fintype.card α : ℝ)) / (E.card : ℝ) := by
          field_simp [hE_pos.ne']; ring
    _ ≤ ((E ∩ G).card : ℝ) / (E.card : ℝ) := div_le_div_of_nonneg_right hle hE_pos.le

private lemma fiber_prob_ge_mul {α β : Type*} {γ : β → Type*}
    [Fintype α] [Fintype β] [Nonempty β] [∀ b, Fintype (γ b)]
    (e : α ≃ Σ b : β, γ b) {C : ℕ} (hC_pos : 0 < C) (hC : ∀ b : β, Fintype.card (γ b) = C)
    (goodB : Finset β) (goodA : α → Prop) [DecidablePred goodA] {c : ℝ}
    (hfib : ∀ b ∈ goodB,
      c ≤ ((Finset.univ.filter fun y : γ b ↦ goodA (e.symm ⟨b, y⟩)).card : ℝ) / (C : ℝ)) :
    ((goodB.card : ℝ) / (Fintype.card β : ℝ)) * c ≤
      ((Finset.univ.filter goodA).card : ℝ) / (Fintype.card α : ℝ) := by
  have hC_real : (0 : ℝ) < (C : ℝ) := by exact_mod_cast hC_pos
  have hβ_real : (0 : ℝ) < (Fintype.card β : ℝ) := by positivity
  have hcard_α : Fintype.card α = Fintype.card β * C := by
    rw [Fintype.card_congr e, Fintype.card_sigma]
    simp_rw [hC, Finset.sum_const, Finset.card_univ, smul_eq_mul]
  have htotal : (Finset.univ.filter goodA).card =
      ∑ b : β, (Finset.univ.filter fun y : γ b ↦ goodA (e.symm ⟨b, y⟩)).card := by
    classical
    rw [← Finset.card_sigma]
    refine Finset.card_bij' (fun a _ ↦ e a) (fun p _ ↦ e.symm p)
      (fun a ha ↦ by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha; simp [ha])
      (fun p hp ↦ by simpa using (Finset.mem_filter.mp (Finset.mem_sigma.mp hp).2).2)
      (fun a _ ↦ e.symm_apply_apply a) (fun p _ ↦ e.apply_symm_apply p)
  have hcomb : (goodB.card : ℝ) * (c * (C : ℝ)) ≤ ((Finset.univ.filter goodA).card : ℝ) := by
    refine (?_ : _ ≤ ∑ b ∈ goodB,
      ((Finset.univ.filter fun y : γ b ↦ goodA (e.symm ⟨b, y⟩)).card : ℝ)).trans ?_
    · rw [← nsmul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_le_sum fun b hb ↦ (le_div_iff₀ hC_real).mp (hfib b hb)
    · rw [htotal, Nat.cast_sum]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ goodB) fun _ _ _ ↦ by
        positivity
  rw [hcard_α, Nat.cast_mul]
  calc ((goodB.card : ℝ) / (Fintype.card β : ℝ)) * c
      = ((goodB.card : ℝ) * (c * (C : ℝ))) / ((Fintype.card β : ℝ) * (C : ℝ)) := by
          field_simp [hβ_real.ne', hC_real.ne']
    _ ≤ ((Finset.univ.filter goodA).card : ℝ) / ((Fintype.card β : ℝ) * (C : ℝ)) :=
          div_le_div_of_nonneg_right hcomb (mul_pos hβ_real hC_real).le

private def matrixRankSigmaEquiv (F : Type*) [Field F] (n m d : ℕ) :
    {M : Matrix (Fin n) (Fin m) F // M.rank = d} ≃
      Σ U : {U : Submodule F (Fin m → F) // Module.finrank F U = d},
        {M : Matrix (Fin n) (Fin m) F // rowSpace M = U.1} where
  toFun M := ⟨⟨rowSpace M.1, by rw [finrank_rowSpace, M.2]⟩, ⟨M.1, rfl⟩⟩
  invFun p := ⟨p.2.1, by rw [← finrank_rowSpace, p.2.2, p.1.2]⟩
  left_inv _ := rfl
  right_inv := fun ⟨⟨U, hU⟩, ⟨M, hM⟩⟩ ↦ by dsimp only at hM ⊢; subst hM; rfl

end InternalHelpers

/-! ### 1. Subspace Intersection Probability -/

section SubspaceIntersection

private lemma nonempty_submodule_finrank_eq {F : Type*} [Field F] {m k : ℕ} (hk : k ≤ m) :
    Nonempty {U : Submodule F (Fin m → F) // Module.finrank F U = k} := by
  have htop : k ≤ Module.finrank F (⊤ : Submodule F (Fin m → F)) := by
    rwa [finrank_top, Module.finrank_fin_fun]
  obtain ⟨U, -, hU⟩ := Submodule.exists_le_and_finrank_eq (⊤ : Submodule F (Fin m → F)) htop
  exact ⟨⟨U, hU⟩⟩

/-- Probability under independent uniform sampling of a $k$-dimensional subspace $U \le F^m$ and a
$t$-dimensional subspace $V \le F^m$ that $\dim_F(U \sqcap V) = d$. -/
noncomputable def probSubspaceInfDimEq (F : Type*) [Field F] [Fintype F]
    (m k t : ℕ) (hk : k ≤ m) (ht : t ≤ m) (d : ℕ) : ℝ :=
  let _ := nonempty_submodule_finrank_eq (F := F) hk
  let _ := nonempty_submodule_finrank_eq (F := F) ht
  ((PMF.uniformFintype ({U : Submodule F (Fin m → F) // Module.finrank F U = k} ×
    {V : Submodule F (Fin m → F) // Module.finrank F V = t})).toOuterMeasure
    {p | Module.finrank F ↥(p.1.1 ⊓ p.2.1) = d}).toReal

/-- Definitional unfolding of `probSubspaceInfDimEq` in terms of `PMF.uniformFintype`. -/
theorem probSubspaceInfDimEq_def (F : Type*) [Field F] [Fintype F]
    (m k t : ℕ) (hk : k ≤ m) (ht : t ≤ m) (d : ℕ) :
    probSubspaceInfDimEq F m k t hk ht d =
      let _ : Nonempty {U : Submodule F (Fin m → F) // Module.finrank F U = k} :=
        (Submodule.exists_le_and_finrank_eq ⊤
          (((finrank_top F (Fin m → F)).trans (Module.finrank_fin_fun F)).symm ▸ hk)).elim
          fun U hU ↦ ⟨⟨U, hU.2⟩⟩
      let _ : Nonempty {V : Submodule F (Fin m → F) // Module.finrank F V = t} :=
        (Submodule.exists_le_and_finrank_eq ⊤
          (((finrank_top F (Fin m → F)).trans (Module.finrank_fin_fun F)).symm ▸ ht)).elim
          fun V hV ↦ ⟨⟨V, hV.2⟩⟩
      ((PMF.uniformFintype ({U : Submodule F (Fin m → F) // Module.finrank F U = k} ×
        {V : Submodule F (Fin m → F) // Module.finrank F V = t})).toOuterMeasure
        {p | Module.finrank F ↥(p.1.1 ⊓ p.2.1) = d}).toReal := by
  rfl

/-- Exact Gaussian $q$-binomial formula for `probSubspaceInfDimEq` across all $d \le t$:
$\mathbb{P}(\dim_F(U \sqcap V) = d) =
\binom{k}{d}_q \binom{m - k}{t - d}_q q^{(k - d)(t - d)} / \binom{m}{t}_q$. -/
theorem probSubspaceInfDimEq_eq_of_le (F : Type*) [Field F] [Fintype F]
    {m k t d : ℕ} (hk : k ≤ m) (ht : t ≤ m) (hd : d ≤ t) :
    probSubspaceInfDimEq F m k t hk ht d =
      ((qBinom (Fintype.card F) k d * qBinom (Fintype.card F) (m - k) (t - d) *
          Fintype.card F ^ ((k - d) * (t - d)) : ℕ) : ℝ) /
        ((qBinom (Fintype.card F) m t : ℕ) : ℝ) := by
  classical
  let _ := nonempty_submodule_finrank_eq (F := F) hk
  let _ := nonempty_submodule_finrank_eq (F := F) ht
  rw [probSubspaceInfDimEq_def, toReal_toOuterMeasure_uniformFintype]
  set Sk := {U : Submodule F (Fin m → F) // Module.finrank F U = k}
  set St := {V : Submodule F (Fin m → F) // Module.finrank F V = t}
  let eqv : {p : Sk × St // p ∈ {p : Sk × St | Module.finrank F ↥(p.1.1 ⊓ p.2.1) = d}} ≃
      Σ U : Sk, {V : Submodule F (Fin m → F) //
        Module.finrank F V = t ∧ Module.finrank F ↥(V ⊓ U.1) = d} :=
    { toFun := fun ⟨⟨U, V⟩, h⟩ ↦ ⟨U, ⟨V.1, V.2, by
        rw [← LinearEquiv.finrank_eq (LinearEquiv.ofEq _ _ (inf_comm U.1 V.1))]; exact h⟩⟩
      invFun := fun ⟨U, ⟨V, hVt, hVU⟩⟩ ↦ ⟨(U, ⟨V, hVt⟩), by
        change Module.finrank F ↥(U.1 ⊓ V) = d
        rw [← LinearEquiv.finrank_eq (LinearEquiv.ofEq _ _ (inf_comm V U.1))]; exact hVU⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
      right_inv := fun ⟨_, ⟨_, _, _⟩⟩ ↦ rfl }
  have hfib : ∀ U : Sk, Fintype.card {V : Submodule F (Fin m → F) //
      Module.finrank F V = t ∧ Module.finrank F ↥(V ⊓ U.1) = d} =
      qBinom (Fintype.card F) k d * qBinom (Fintype.card F) (m - k) (t - d) *
        Fintype.card F ^ ((k - d) * (t - d)) := fun U ↦ by
    rw [← Nat.card_eq_fintype_card, Submodule.natCard_finrank_eq_and_finrank_inf_eq U.1 hd,
      Nat.card_eq_fintype_card, U.2, Module.finrank_fin_fun]
  have hnum : (Finset.univ.filter
      (· ∈ {p : Sk × St | Module.finrank F ↥(p.1.1 ⊓ p.2.1) = d})).card =
      Fintype.card Sk * (qBinom (Fintype.card F) k d * qBinom (Fintype.card F) (m - k) (t - d) *
        Fintype.card F ^ ((k - d) * (t - d))) := by
    rw [← Fintype.card_subtype, Fintype.card_congr eqv, Fintype.card_sigma]
    simp_rw [hfib, Finset.sum_const, Finset.card_univ, smul_eq_mul]
  have hden : Fintype.card (Sk × St) = Fintype.card Sk * qBinom (Fintype.card F) m t := by
    rw [Fintype.card_prod, ← Nat.card_eq_fintype_card (α := St), Submodule.natCard_finrank_eq,
      Nat.card_eq_fintype_card, Module.finrank_fin_fun]
  have hSk_pos : (0 : ℝ) < (Fintype.card Sk : ℝ) := by positivity
  rw [hnum, hden, Nat.cast_mul (Fintype.card Sk), Nat.cast_mul (Fintype.card Sk),
    mul_div_mul_left _ _ hSk_pos.ne']

/-- Exact trivial-intersection probability formula:
$\mathbb{P}(\dim_F(U \sqcap V) = 0) = \binom{m - k}{t}_q q^{tk} / \binom{m}{t}_q$. -/
theorem probSubspaceInfDimEq_zero (F : Type*) [Field F] [Fintype F] {m k t : ℕ}
    (hk : k ≤ m) (ht : t ≤ m) :
    probSubspaceInfDimEq F m k t hk ht 0 =
      ((qBinom (Fintype.card F) (m - k) t : ℕ) : ℝ) * (Fintype.card F : ℝ) ^ (t * k) /
        ((qBinom (Fintype.card F) m t : ℕ) : ℝ) := by
  rw [probSubspaceInfDimEq_eq_of_le F hk ht (Nat.zero_le t), qBinom_zero_right, one_mul,
    Nat.sub_zero, Nat.sub_zero, mul_comm k t, Nat.cast_mul, Nat.cast_pow]

/-- Exact closed-form formula for `probSubspaceInfDimEq` in the regime $k + t \le m$:
$\mathbb{P}(\dim_F(U \sqcap V) = k + t - m) = \binom{m - k}{t}_q q^{tk} / \binom{m}{t}_q$. -/
theorem probSubspaceInfDimEq_of_add_le (F : Type*) [Field F] [Fintype F] {m k t : ℕ}
    (hk : k ≤ m) (ht : t ≤ m) (hkt : k + t ≤ m) :
    probSubspaceInfDimEq F m k t hk ht (k + t - m) =
      ((qBinom (Fintype.card F) (m - k) t : ℕ) : ℝ) * (Fintype.card F : ℝ) ^ (t * k) /
        ((qBinom (Fintype.card F) m t : ℕ) : ℝ) := by
  rw [Nat.sub_eq_zero_of_le hkt, probSubspaceInfDimEq_zero F hk ht]

/-- Exact closed-form formula for `probSubspaceInfDimEq` in the regime $m \le k + t$:
$\mathbb{P}(\dim_F(U \sqcap V) = k + t - m) =
\binom{k}{k + t - m}_q q^{(m - k)(m - t)} / \binom{m}{t}_q$. -/
theorem probSubspaceInfDimEq_sub_of_le_add (F : Type*) [Field F] [Fintype F] {m k t : ℕ}
    (hk : k ≤ m) (ht : t ≤ m) (hkt : m ≤ k + t) :
    probSubspaceInfDimEq F m k t hk ht (k + t - m) =
      ((qBinom (Fintype.card F) k (k + t - m) : ℕ) : ℝ) *
          (Fintype.card F : ℝ) ^ ((m - k) * (m - t)) / ((qBinom (Fintype.card F) m t : ℕ) : ℝ) := by
  rw [probSubspaceInfDimEq_eq_of_le F hk ht (by omega), show t - (k + t - m) = m - k by omega,
    show k - (k + t - m) = m - t by omega, qBinom_self, mul_one, mul_comm (m - t) (m - k),
    Nat.cast_mul, Nat.cast_pow]

/-- For fixed $n, m, k, t \in \mathbb{N}$ with $k \le \min\{n, m\}$ and $t \le \min\{n, m\}$, as
the prime power $q \to \infty$, the probability that uniformly and independently chosen subspaces
$U, V \le \mathbb{F}_q^m$ of dimensions $k$ and $t$ satisfy
$\dim_{\mathbb{F}_q}(U \sqcap V) = k + t - m$ tends to $1$. -/
theorem lem_subspace_intersection {n m k t : ℕ} (hk : k ≤ min n m) (ht : t ≤ min n m) :
    Filter.Tendsto (fun q : {q : ℕ // IsPrimePow q} ↦ probSubspaceInfDimEq (PrimePowField q) m k t
      (hk.trans (Nat.min_le_right n m)) (ht.trans (Nat.min_le_right n m)) (k + t - m))
      Filter.atTop (nhds 1) := by
  have hkm : k ≤ m := hk.trans (Nat.min_le_right n m)
  have htm : t ≤ m := ht.trans (Nat.min_le_right n m)
  rcases le_or_gt (k + t) m with hkt | hkt
  · refine (tendsto_subspace_count_of_add_le hkt).congr fun q ↦ ?_
    rw [probSubspaceInfDimEq_of_add_le _ hkm htm hkt, card_primePowField]
  · refine (tendsto_subspace_count_of_le_add htm hkm hkt.le).congr fun q ↦ ?_
    rw [probSubspaceInfDimEq_sub_of_le_add _ hkm htm hkt.le, card_primePowField]

/-- Truncation-free signed-integer formulation of `lem_subspace_intersection` using
$\delta = \max\{0, (k : \mathbb{Z}) + t - m\} \in \mathbb{Z}$. -/
theorem lem_subspace_intersection_int {n m k t : ℕ} (hk : k ≤ min n m) (ht : t ≤ min n m) :
    Filter.Tendsto (fun q : {q : ℕ // IsPrimePow q} ↦
      let _ : Nonempty {U : Submodule (PrimePowField q) (Fin m → PrimePowField q) //
          Module.finrank (PrimePowField q) U = k} :=
        (Submodule.exists_le_and_finrank_eq ⊤
          (((finrank_top (PrimePowField q) (Fin m → PrimePowField q)).trans
            (Module.finrank_fin_fun (PrimePowField q))).symm ▸
            hk.trans (Nat.min_le_right n m))).elim fun U hU ↦ ⟨⟨U, hU.2⟩⟩
      let _ : Nonempty {V : Submodule (PrimePowField q) (Fin m → PrimePowField q) //
          Module.finrank (PrimePowField q) V = t} :=
        (Submodule.exists_le_and_finrank_eq ⊤
          (((finrank_top (PrimePowField q) (Fin m → PrimePowField q)).trans
            (Module.finrank_fin_fun (PrimePowField q))).symm ▸
            ht.trans (Nat.min_le_right n m))).elim fun V hV ↦ ⟨⟨V, hV.2⟩⟩
      ((PMF.uniformFintype ({U : Submodule (PrimePowField q) (Fin m → PrimePowField q) //
          Module.finrank (PrimePowField q) U = k} ×
        {V : Submodule (PrimePowField q) (Fin m → PrimePowField q) //
          Module.finrank (PrimePowField q) V = t})).toOuterMeasure
        {p | (Module.finrank (PrimePowField q) ↥(p.1.1 ⊓ p.2.1) : ℤ) =
          max 0 ((k : ℤ) + t - m)}).toReal) Filter.atTop (nhds 1) := by
  refine (lem_subspace_intersection hk ht).congr fun q ↦ ?_
  rw [probSubspaceInfDimEq_def]; dsimp only
  exact congrArg _ <| congrArg _ <| Set.ext fun p ↦ by simp only [Set.mem_ofPred_eq]; omega

end SubspaceIntersection

/-! ### 2. Generic Channel Matrix Dimensions -/

section GenericDimensions

/-- Probability under independent uniform sampling of $X \in M_{n \times m}(F)$ of rank $k$,
$W \in M_{n \times m}(F)$ of rank $t$, and $A \in \mathrm{GL}_n(F)$ that $Y = A(X + W)$ satisfies
$\mathrm{rank}(Y) = \min\{t + k, \min\{m, n\}\}$ and
$\dim_F(\mathrm{rowSpace}(X) \sqcap \mathrm{rowSpace}(Y)) = \min\{k, n - (t - (k + t - m))\}$. -/
noncomputable def probGenericDimensions (F : Type*) [Field F] [Fintype F]
    (n m k t : ℕ) (hk : k ≤ min n m) (ht : t ≤ min n m) : ℝ :=
  let _ : DecidableEq F := Classical.decEq F
  let _ := nonempty_matrix_rank_eq (F := F) hk
  let _ := nonempty_matrix_rank_eq (F := F) ht
  ((PMF.uniformFintype ({X : Matrix (Fin n) (Fin m) F // X.rank = k} ×
    {W : Matrix (Fin n) (Fin m) F // W.rank = t} ×
    Matrix.GeneralLinearGroup (Fin n) F)).toOuterMeasure
    {p | let Y := (p.2.2 : Matrix (Fin n) (Fin n) F) * (p.1.1 + p.2.1.1)
      Y.rank = min (t + k) (min m n) ∧
        Module.finrank F ↥(rowSpace p.1.1 ⊓ rowSpace Y) = min k (n - (t - (k + t - m)))}).toReal

/-- Definitional unfolding of `probGenericDimensions`. -/
theorem probGenericDimensions_def (F : Type*) [Field F] [Fintype F]
    (n m k t : ℕ) (hk : k ≤ min n m) (ht : t ≤ min n m) :
    probGenericDimensions F n m k t hk ht =
      let _ : DecidableEq F := Classical.decEq F
      let _ := nonempty_matrix_rank_eq (F := F) hk
      let _ := nonempty_matrix_rank_eq (F := F) ht
      ((PMF.uniformFintype ({X : Matrix (Fin n) (Fin m) F // X.rank = k} ×
        {W : Matrix (Fin n) (Fin m) F // W.rank = t} ×
        Matrix.GeneralLinearGroup (Fin n) F)).toOuterMeasure
        {p | let Y := (p.2.2 : Matrix (Fin n) (Fin n) F) * (p.1.1 + p.2.1.1)
          Y.rank = min (t + k) (min m n) ∧
            Module.finrank F ↥(rowSpace p.1.1 ⊓ rowSpace Y) =
              min k (n - (t - (k + t - m)))}).toReal := by
  rfl

/-- Left $\mathrm{GL}_n(F)$-invariance reduction of `probGenericDimensions`: since left
multiplication by $A \in \mathrm{GL}_n(F)$ preserves row spaces and matrix rank, the factor
$\mathrm{GL}_n(F)$ cancels out and `probGenericDimensions` equals the corresponding probability
over uniform $(X, W)$ with $Y = X + W$. -/
theorem probGenericDimensions_eq_pair (F : Type*) [Field F] [Fintype F]
    (n m k t : ℕ) (hk : k ≤ min n m) (ht : t ≤ min n m) :
    probGenericDimensions F n m k t hk ht =
      let _ := nonempty_matrix_rank_eq (F := F) hk
      let _ := nonempty_matrix_rank_eq (F := F) ht
      ((PMF.uniformFintype ({X : Matrix (Fin n) (Fin m) F // X.rank = k} ×
        {W : Matrix (Fin n) (Fin m) F // W.rank = t})).toOuterMeasure
        {p | (p.1.1 + p.2.1).rank = min (t + k) (min m n) ∧
          Module.finrank F ↥(rowSpace p.1.1 ⊓ rowSpace (p.1.1 + p.2.1)) =
            min k (n - (t - (k + t - m)))}).toReal := by
  classical
  let _ : DecidableEq F := Classical.decEq F
  let _ := nonempty_matrix_rank_eq (F := F) hk
  let _ := nonempty_matrix_rank_eq (F := F) ht
  set MX := {X : Matrix (Fin n) (Fin m) F // X.rank = k}
  set MW := {W : Matrix (Fin n) (Fin m) F // W.rank = t}
  set G := Matrix.GeneralLinearGroup (Fin n) F
  set P : MX × MW → Prop := fun p ↦ (p.1.1 + p.2.1).rank = min (t + k) (min m n) ∧
    Module.finrank F ↥(rowSpace p.1.1 ⊓ rowSpace (p.1.1 + p.2.1)) = min k (n - (t - (k + t - m)))
  rw [probGenericDimensions_def, toReal_toOuterMeasure_uniformFintype,
    ← uniformFintype_prod_right_invariant (β := G) P, toReal_toOuterMeasure_uniformFintype]
  have hcard_eq : Fintype.card (MX × (MW × G)) = Fintype.card ((MX × MW) × G) :=
    Fintype.card_congr (Equiv.prodAssoc MX MW G).symm
  have hfilt_eq : (Finset.univ.filter (· ∈ {p : MX × (MW × G) |
      let Y := (p.2.2 : Matrix (Fin n) (Fin n) F) * (p.1.1 + p.2.1.1)
      Y.rank = min (t + k) (min m n) ∧
        Module.finrank F ↥(rowSpace p.1.1 ⊓ rowSpace Y) = min k (n - (t - (k + t - m)))})).card =
      (Finset.univ.filter (· ∈ {q : (MX × MW) × G | P q.1})).card := by
    refine Finset.card_bij' (fun p _ ↦ ((p.1, p.2.1), p.2.2))
      (fun q _ ↦ (q.1.1, (q.1.2, q.2))) ?_ ?_ (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hp ⊢
      have hrow := rowSpace_gl_mul p.2.2 (p.1.1 + p.2.1.1)
      have hrk : ((p.2.2 : Matrix (Fin n) (Fin n) F) * (p.1.1 + p.2.1.1)).rank =
          (p.1.1 + p.2.1.1).rank := by rw [← finrank_rowSpace, hrow, finrank_rowSpace]
      rwa [hrk, hrow] at hp
    · intro q hq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hq ⊢
      have hrow := rowSpace_gl_mul q.2 (q.1.1.1 + q.1.2.1)
      have hrk : ((q.2 : Matrix (Fin n) (Fin n) F) * (q.1.1.1 + q.1.2.1)).rank =
          (q.1.1.1 + q.1.2.1).rank := by
        rw [← finrank_rowSpace, hrow, finrank_rowSpace]
      rwa [hrk, hrow]
  rw [hfilt_eq, hcard_eq]

private def matOfSubmoduleRows {F : Type*} [Field F] {n m : ℕ}
    (U : Submodule F (Fin m → F)) (x : Fin n → U) : Matrix (Fin n) (Fin m) F :=
  Matrix.of fun i j ↦ (x i).1 j

private lemma matOfSubmoduleRows_row {F : Type*} [Field F] {n m : ℕ}
    (U : Submodule F (Fin m → F)) (x : Fin n → U) (i : Fin n) :
    (matOfSubmoduleRows U x).row i = (x i).1 := by
  rfl

private lemma matOfSubmoduleRows_rowSpace {F : Type*} [Field F] {n m : ℕ}
    (U : Submodule F (Fin m → F)) (x : Fin n → U) :
    rowSpace (matOfSubmoduleRows U x) = (Submodule.span F (Set.range x)).map U.subtype := by
  rw [rowSpace_eq_span_row, Submodule.map_span]
  congr 1; ext v; simp [matOfSubmoduleRows_row]

private lemma matOfSubmoduleRows_rowSpace_le {F : Type*} [Field F] {n m : ℕ}
    (U : Submodule F (Fin m → F)) (x : Fin n → U) : rowSpace (matOfSubmoduleRows U x) ≤ U := by
  rw [matOfSubmoduleRows_rowSpace]; exact Submodule.map_subtype_le U _

private lemma matOfSubmoduleRows_rowSpace_eq_iff {F : Type*} [Field F] {n m : ℕ}
    (U : Submodule F (Fin m → F)) (x : Fin n → U) :
    rowSpace (matOfSubmoduleRows U x) = U ↔ Submodule.span F (Set.range x) = ⊤ := by
  rw [matOfSubmoduleRows_rowSpace]
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, Submodule.map_top, Submodule.range_subtype]⟩
  rw [← Submodule.comap_map_eq_of_injective U.injective_subtype (Submodule.span F (Set.range x)), h]
  ext v; simp

private def matOfSubmoduleRowsSpanEquiv {F : Type*} [Field F] {n m : ℕ}
    (U : Submodule F (Fin m → F)) :
    {x : Fin n → U // Submodule.span F (Set.range x) = ⊤} ≃
      {M : Matrix (Fin n) (Fin m) F // rowSpace M = U} where
  toFun p := ⟨matOfSubmoduleRows U p.1, (matOfSubmoduleRows_rowSpace_eq_iff U p.1).mpr p.2⟩
  invFun q := ⟨fun i ↦ ⟨q.1.row i, by have hm := row_mem_rowSpace q.1 i; rwa [q.2] at hm⟩, by
    have hM : matOfSubmoduleRows U
        (fun i ↦ ⟨q.1.row i, by have hm := row_mem_rowSpace q.1 i; rwa [q.2] at hm⟩) =
        q.1 := by ext i j; rfl
    exact (matOfSubmoduleRows_rowSpace_eq_iff U _).mp (by rw [hM]; exact q.2)⟩
  left_inv p := by ext i j; rfl
  right_inv q := by ext i j; rfl

@[simp]
private lemma matOfSubmoduleRowsSpanEquiv_apply_val {F : Type*} [Field F] {n m : ℕ}
    (U : Submodule F (Fin m → F)) (p : {x : Fin n → U // Submodule.span F (Set.range x) = ⊤}) :
    (matOfSubmoduleRowsSpanEquiv U p).1 = matOfSubmoduleRows U p.1 := by
  rfl

private lemma card_span_eq_top_div_eq_probSpanDimEqMin {F : Type*} [Field F]
    {U : Type*} [AddCommGroup U] [Module F U] [Fintype U] {n : ℕ} (hn : Module.finrank F U ≤ n)
    [DecidablePred fun x : Fin n → U ↦ Submodule.span F (Set.range x) = ⊤] :
    ((Finset.univ.filter fun x : Fin n → U ↦ Submodule.span F (Set.range x) = ⊤).card : ℝ) /
        (Fintype.card (Fin n → U) : ℝ) = probSpanDimEqMin F U n := by
  classical
  rw [probSpanDimEqMin_eq_card_div]
  have hfilt : (Finset.univ.filter fun x : Fin n → U ↦ Submodule.span F (Set.range x) = ⊤) =
      Finset.univ.filter fun x : Fin n → U ↦
        Module.finrank F (Submodule.span F (Set.range x)) = min (Module.finrank F U) n := by
    ext x; simp [Submodule.eq_top_iff_finrank_eq, Nat.min_eq_left hn]
  rw [hfilt]

private lemma card_filter_comp_surjective_linearMap {F V Q : Type*} [Field F]
    [AddCommGroup V] [Module F V] [Fintype V] [AddCommGroup Q] [Module F Q] [Fintype Q]
    (π : V →ₗ[F] Q) (hπ : Function.Surjective π) (d : ℕ)
    (R : (Fin d → Q) → Prop) [DecidablePred R] [DecidablePred fun w : Fin d → V ↦ R (π ∘ w)] :
    ((Finset.univ.filter fun w : Fin d → V ↦ R (π ∘ w)).card : ℝ) /
        (Fintype.card (Fin d → V) : ℝ) =
      ((Finset.univ.filter R).card : ℝ) / (Fintype.card (Fin d → Q) : ℝ) := by
  classical
  let s : Q → V := Function.surjInv hπ
  have hs : ∀ y : Q, π (s y) = y := Function.rightInverse_surjInv hπ
  let e : (Fin d → LinearMap.ker π) × (Fin d → Q) ≃ (Fin d → V) :=
    { toFun := fun p j ↦ (p.1 j).1 + s (p.2 j)
      invFun := fun w ↦
        (fun j ↦ ⟨w j - s (π (w j)), by rw [LinearMap.mem_ker, map_sub, hs, sub_self]⟩, π ∘ w)
      left_inv := fun ⟨k, y⟩ ↦ Prod.ext (funext fun j ↦ by simp [LinearMap.mem_ker.mp (k j).2, hs])
        (funext fun j ↦ by simp [LinearMap.mem_ker.mp (k j).2, hs])
      right_inv := fun w ↦ by ext j; simp }
  have hcard : Fintype.card (Fin d → V) =
      Fintype.card (Fin d → LinearMap.ker π) * Fintype.card (Fin d → Q) := by
    rw [← Fintype.card_prod, Fintype.card_congr e]
  have hfilt : (Finset.univ.filter fun w : Fin d → V ↦ R (π ∘ w)).card =
      Fintype.card (Fin d → LinearMap.ker π) * (Finset.univ.filter R).card := by
    rw [← Finset.card_univ (α := Fin d → LinearMap.ker π), ← Finset.card_product]
    refine Finset.card_bij' (fun w _ ↦ e.symm w) (fun p _ ↦ e p)
      (fun w hw ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw; simp [e, hw])
      (fun ⟨k, y⟩ hp ↦ by
        simp only [Finset.mem_product, Finset.mem_univ, Finset.mem_filter, true_and] at hp
        have hy : (π ∘ e (k, y)) = y := by ext j; simp [e, LinearMap.mem_ker.mp (k j).2, hs]
        simp [hy, hp])
      (fun w _ ↦ e.apply_symm_apply w) (fun p _ ↦ e.symm_apply_apply p)
  have hker_pos : (0 : ℝ) < (Fintype.card (Fin d → LinearMap.ker π) : ℝ) := by positivity
  rw [hfilt, hcard, Nat.cast_mul, Nat.cast_mul, mul_div_mul_left _ _ hker_pos.ne']

private def splitFinEquiv {d n : ℕ} (hd : d ≤ n) : Fin d ⊕ Fin (n - d) ≃ Fin n :=
  finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hd))

private def splitTupleEquiv {d n : ℕ} (hd : d ≤ n) (α : Type*) :
    (Fin d → α) × (Fin (n - d) → α) ≃ (Fin n → α) :=
  (Equiv.sumArrowEquivProdArrow (Fin d) (Fin (n - d)) α).symm.trans
    (Equiv.arrowCongr (splitFinEquiv hd) (Equiv.refl α))

private lemma splitTupleEquiv_inl {d n : ℕ} (hd : d ≤ n) {α : Type*}
    (p : (Fin d → α) × (Fin (n - d) → α)) (j : Fin d) :
    splitTupleEquiv hd α p (splitFinEquiv hd (Sum.inl j)) = p.1 j := by
  simp [splitTupleEquiv, Equiv.sumArrowEquivProdArrow]

private lemma splitTupleEquiv_inr {d n : ℕ} (hd : d ≤ n) {α : Type*}
    (p : (Fin d → α) × (Fin (n - d) → α)) (u : Fin (n - d)) :
    splitTupleEquiv hd α p (splitFinEquiv hd (Sum.inr u)) = p.2 u := by
  simp [splitTupleEquiv, Equiv.sumArrowEquivProdArrow]

private lemma finrank_map_mkQ_eq_sub {F : Type*} [Field F] {m : ℕ}
    (U V : Submodule F (Fin m → F)) :
    Module.finrank F ↥(V.map U.mkQ) = Module.finrank F V - Module.finrank F ↥(U ⊓ V) := by
  set f : V →ₗ[F] (Fin m → F) ⧸ U := U.mkQ.comp V.subtype
  have hrange : LinearMap.range f = V.map U.mkQ := by
    rw [LinearMap.range_comp, Submodule.range_subtype]
  have hker : LinearMap.ker f = (U ⊓ V).comap V.subtype := by ext v; simp [f, LinearMap.mem_ker]
  have hker_dim : Module.finrank F (LinearMap.ker f) = Module.finrank F ↥(U ⊓ V) := by
    rw [hker]
    exact (Submodule.comapSubtypeEquivOfLe (inf_le_right : U ⊓ V ≤ V)).finrank_eq
  have hrn := LinearMap.finrank_range_add_finrank_ker f
  rw [hrange, hker_dim] at hrn; omega

private lemma generic_dims_of_quotient_and_shift {F : Type*} [Field F] {n m k d : ℕ}
    {U V : Submodule F (Fin m → F)} (hU : Module.finrank F U = k)
    (hd : d ≤ n) (hQ_dim : Module.finrank F ↥(V.map U.mkQ) = d)
    {xTop : Fin d → U} {xBot : Fin (n - d) → U} {wTop : Fin d → V} {wBot : Fin (n - d) → V}
    (hG₁ : Submodule.span F
      (Set.range fun j : Fin d ↦ (U.mkQ.comp V.subtype).rangeRestrict (wTop j)) = ⊤)
    {α : Fin (n - d) → Fin d → F}
    (hα : ∀ u : Fin (n - d), (wBot u).1 - ∑ j : Fin d, α u j • (wTop j).1 ∈ U)
    (hG₂ : Module.finrank F (Submodule.span F (Set.range fun u : Fin (n - d) ↦
      xBot u - ∑ j : Fin d, α u j • xTop j + ⟨(wBot u).1 - ∑ j : Fin d, α u j • (wTop j).1,
        hα u⟩)) = min k (n - d)) :
    let x := splitTupleEquiv hd U (xTop, xBot)
    let w := splitTupleEquiv hd V (wTop, wBot)
    let Y := matOfSubmoduleRows U x + matOfSubmoduleRows V w
    Y.rank = d + min k (n - d) ∧ Module.finrank F ↥(U ⊓ rowSpace Y) = min k (n - d) := by
  intro x w Y
  set Q : Submodule F ((Fin m → F) ⧸ U) := V.map U.mkQ
  have hY_le : rowSpace Y ≤ U ⊔ V := (rowSpace_add_le _ _).trans
    (sup_le_sup (matOfSubmoduleRows_rowSpace_le U x) (matOfSubmoduleRows_rowSpace_le V w))
  have hmap_le : (rowSpace Y).map U.mkQ ≤ Q := by
    calc (rowSpace Y).map U.mkQ ≤ (U ⊔ V).map U.mkQ := Submodule.map_mono hY_le
      _ = U.map U.mkQ ⊔ V.map U.mkQ := Submodule.map_sup U V U.mkQ
      _ = Q := by
          have hU0 : U.map U.mkQ = ⊥ := by simp
          rw [hU0, bot_sup_eq]
  have hQ_le : Q ≤ (rowSpace Y).map U.mkQ := by
    rintro y hy
    have hmem_range : y ∈ LinearMap.range (U.mkQ.comp V.subtype) := by
      rwa [LinearMap.range_comp, Submodule.range_subtype]
    have hmem_top : (⟨y, hmem_range⟩ : LinearMap.range (U.mkQ.comp V.subtype)) ∈
        Submodule.span F
          (Set.range fun j : Fin d ↦ (U.mkQ.comp V.subtype).rangeRestrict (wTop j)) := by
      rw [hG₁]; exact Submodule.mem_top
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun F).mp hmem_top
    have hc_val : ∑ j : Fin d, c j • U.mkQ (wTop j).1 = y := by
      have hc' := congrArg (LinearMap.range (U.mkQ.comp V.subtype)).subtype hc
      rw [map_sum] at hc'; simpa using hc'
    refine ⟨∑ j : Fin d, c j • Y.row (splitFinEquiv hd (Sum.inl j)),
      Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (row_mem_rowSpace Y _), ?_⟩
    rw [map_sum, ← hc_val]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hrow_inl : Y.row (splitFinEquiv hd (Sum.inl j)) = (xTop j).1 + (wTop j).1 := by
      ext col; simp [Y, x, w, matOfSubmoduleRows, splitTupleEquiv_inl]
    rw [map_smul, hrow_inl, map_add,
      LinearMap.mem_ker.mp ((Submodule.ker_mkQ U).symm ▸ (xTop j).2), zero_add]
  have hmap_eq : (rowSpace Y).map U.mkQ = Q := le_antisymm hmap_le hQ_le
  set g : rowSpace Y →ₗ[F] (Fin m → F) ⧸ U := U.mkQ.comp (rowSpace Y).subtype
  have hg_range : LinearMap.range g = Q := by
    rw [LinearMap.range_comp, Submodule.range_subtype, hmap_eq]
  have hg_ker : LinearMap.ker g = (U ⊓ rowSpace Y).comap (rowSpace Y).subtype := by
    ext y; simp [g, LinearMap.mem_ker]
  have hg_ker_dim : Module.finrank F (LinearMap.ker g) = Module.finrank F ↥(U ⊓ rowSpace Y) := by
    rw [hg_ker]
    exact (Submodule.comapSubtypeEquivOfLe
      (inf_le_right : U ⊓ rowSpace Y ≤ rowSpace Y)).finrank_eq
  have hrn : d + Module.finrank F ↥(U ⊓ rowSpace Y) = Y.rank := by
    have h := LinearMap.finrank_range_add_finrank_ker g
    rw [hg_range, hQ_dim, hg_ker_dim, finrank_rowSpace] at h; exact h
  set z : Fin (n - d) → U := fun u ↦
    xBot u - ∑ j : Fin d, α u j • xTop j + ⟨(wBot u).1 - ∑ j : Fin d, α u j • (wTop j).1, hα u⟩
  have hz_mem : ∀ u : Fin (n - d), (z u).1 ∈ U ⊓ rowSpace Y := fun u ↦ by
    refine ⟨(z u).2, ?_⟩
    have hz_eq : (z u).1 = Y.row (splitFinEquiv hd (Sum.inr u)) -
        ∑ j : Fin d, α u j • Y.row (splitFinEquiv hd (Sum.inl j)) := by
      have hcoe_sum : (∑ j : Fin d, α u j • xTop j : U).1 =
          ∑ j : Fin d, α u j • (xTop j).1 := by simp
      ext col
      have hinr : Y.row (splitFinEquiv hd (Sum.inr u)) col = (xBot u).1 col + (wBot u).1 col := by
        simp [Y, x, w, matOfSubmoduleRows, splitTupleEquiv_inr]
      have hinl : ∀ j : Fin d,
          Y.row (splitFinEquiv hd (Sum.inl j)) col = (xTop j).1 col + (wTop j).1 col := fun j ↦ by
        simp [Y, x, w, matOfSubmoduleRows, splitTupleEquiv_inl]
      change ((xBot u).1 - (∑ j : Fin d, α u j • xTop j : U).1 +
          ((wBot u).1 - ∑ j : Fin d, α u j • (wTop j).1)) col = _
      rw [hcoe_sum]
      simp only [Pi.add_apply, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, hinr, hinl,
        smul_eq_mul]
      have hdist : (∑ j : Fin d, α u j * ((xTop j).1 col + (wTop j).1 col)) =
          (∑ j : Fin d, α u j * (xTop j).1 col) + ∑ j : Fin d, α u j * (wTop j).1 col := by
        rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ mul_add _ _ _
      rw [hdist]; ring
    rw [hz_eq]
    exact sub_mem (row_mem_rowSpace Y _)
      (Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (row_mem_rowSpace Y _))
  have hlow : min k (n - d) ≤ Module.finrank F ↥(U ⊓ rowSpace Y) := by
    have hmap_span : (Submodule.span F (Set.range z)).map U.subtype ≤ U ⊓ rowSpace Y := by
      rw [Submodule.map_span, Submodule.span_le]; rintro _ ⟨_, ⟨u, rfl⟩, rfl⟩; exact hz_mem u
    have hdim_eq : Module.finrank F ↥((Submodule.span F (Set.range z)).map U.subtype) =
        min k (n - d) := by
      rw [← (Submodule.equivMapOfInjective U.subtype U.injective_subtype _).finrank_eq]; exact hG₂
    exact hdim_eq ▸ Submodule.finrank_mono hmap_span
  have hup : Module.finrank F ↥(U ⊓ rowSpace Y) ≤ min k (n - d) :=
    le_min (hU ▸ Submodule.finrank_mono inf_le_left) (by have := Y.rank_le_height; omega)
  have hinf_eq : Module.finrank F ↥(U ⊓ rowSpace Y) = min k (n - d) := le_antisymm hup hlow
  exact ⟨by rw [← hrn, hinf_eq], hinf_eq⟩

private lemma unconditional_generic_prob_ge {F : Type*} [Field F] [Fintype F]
    {n m k t δ : ℕ} (ht : t ≤ n) {U V : Submodule F (Fin m → F)} [Fintype U] [Fintype V]
    (hU : Module.finrank F U = k) (hV : Module.finrank F V = t)
    (hUV : Module.finrank F ↥(U ⊓ V) = δ)
    [DecidablePred fun p : (Fin n → U) × (Fin n → V) ↦
      let Y := matOfSubmoduleRows U p.1 + matOfSubmoduleRows V p.2
      Y.rank = (t - δ) + min k (n - (t - δ)) ∧
        Module.finrank F ↥(U ⊓ rowSpace Y) = min k (n - (t - δ))] :
    eulerQProd (t - δ) (Fintype.card F) * eulerQProd k (Fintype.card F) ≤
      ((Finset.univ.filter fun p : (Fin n → U) × (Fin n → V) ↦
          let Y := matOfSubmoduleRows U p.1 + matOfSubmoduleRows V p.2
          Y.rank = (t - δ) + min k (n - (t - δ)) ∧
            Module.finrank F ↥(U ⊓ rowSpace Y) = min k (n - (t - δ))).card : ℝ) /
        (Fintype.card ((Fin n → U) × (Fin n → V)) : ℝ) := by
  classical
  set d : ℕ := t - δ
  have hd : d ≤ n := (Nat.sub_le t δ).trans ht
  set Ω := (Fin n → U) × (Fin n → V)
  set Base := (Fin d → V) × (Fin (n - d) → V) × (Fin d → U)
  let π := (U.mkQ.comp V.subtype).rangeRestrict
  have hπ_surj : Function.Surjective π := LinearMap.surjective_rangeRestrict _
  have hV_map_dim : Module.finrank F ↥(V.map U.mkQ) = d := by rw [finrank_map_mkQ_eq_sub, hV, hUV]
  have hQ_dim : Module.finrank F (LinearMap.range (U.mkQ.comp V.subtype)) = d := by
    rwa [LinearMap.range_comp, Submodule.range_subtype]
  let eΩ : Ω ≃ Σ _ : Base, (Fin (n - d) → U) :=
    { toFun := fun ⟨x, w⟩ ↦ ⟨(((splitTupleEquiv hd V).symm w).1, ((splitTupleEquiv hd V).symm w).2,
        ((splitTupleEquiv hd U).symm x).1), ((splitTupleEquiv hd U).symm x).2⟩
      invFun := fun ⟨⟨wTop, wBot, xTop⟩, xBot⟩ ↦
        (splitTupleEquiv hd U (xTop, xBot), splitTupleEquiv hd V (wTop, wBot))
      left_inv := fun ⟨x, w⟩ ↦ Prod.ext ((splitTupleEquiv hd U).apply_symm_apply x)
        ((splitTupleEquiv hd V).apply_symm_apply w)
      right_inv := fun ⟨⟨wTop, wBot, xTop⟩, xBot⟩ ↦ by
        dsimp only; rw [(splitTupleEquiv hd U).symm_apply_apply (xTop, xBot),
          (splitTupleEquiv hd V).symm_apply_apply (wTop, wBot)] }
  set goodBase : Finset Base := (Finset.univ.filter fun wTop : Fin d → V ↦
    (fun y ↦ Submodule.span F (Set.range y) = ⊤) (π ∘ wTop)) ×ˢ
    ((Finset.univ : Finset (Fin (n - d) → V)) ×ˢ (Finset.univ : Finset (Fin d → U)))
  have hbase_prob : (goodBase.card : ℝ) / (Fintype.card Base : ℝ) =
      eulerQProd d (Fintype.card F) := by
    have hne : (Fintype.card (Fin (n - d) → V) : ℝ) * (Fintype.card (Fin d → U) : ℝ) ≠ 0 := by
      positivity
    rw [Finset.card_product, Finset.card_product, Finset.card_univ, Finset.card_univ,
      Fintype.card_prod (Fin d → V), Fintype.card_prod (Fin (n - d) → V),
      Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, mul_div_mul_right _ _ hne,
      card_filter_comp_surjective_linearMap π hπ_surj d
        (fun y ↦ Submodule.span F (Set.range y) = ⊤),
      card_span_eq_top_div_eq_probSpanDimEqMin (by rw [hQ_dim]), ← hQ_dim, probSpanDimEqMin_self]
  have hfib_bound : ∀ b ∈ goodBase, eulerQProd k (Fintype.card F) ≤
      ((Finset.univ.filter fun xBot : Fin (n - d) → U ↦
        let p := eΩ.symm ⟨b, xBot⟩
        let Y := matOfSubmoduleRows U p.1 + matOfSubmoduleRows V p.2
        Y.rank = d + min k (n - d) ∧
          Module.finrank F ↥(U ⊓ rowSpace Y) = min k (n - d)).card : ℝ) /
        (Fintype.card (Fin (n - d) → U) : ℝ) := by
    rintro ⟨wTop, wBot, xTop⟩ hb
    have hwTop : Submodule.span F (Set.range (π ∘ wTop)) = ⊤ :=
      (Finset.mem_filter.mp (Finset.mem_product.mp hb).1).2
    have hex_α : ∀ u : Fin (n - d), ∃ c : Fin d → F, ∑ j : Fin d, c j • π (wTop j) = π (wBot u) :=
      fun u ↦ (Submodule.mem_span_range_iff_exists_fun F).mp <| by
        have hmem : π (wBot u) ∈ Submodule.span F (Set.range (π ∘ wTop)) := by
          rw [hwTop]; exact Submodule.mem_top
        exact hmem
    let α : Fin (n - d) → Fin d → F := fun u ↦ Classical.choose (hex_α u)
    have hα_mem : ∀ u : Fin (n - d), (wBot u).1 - ∑ j : Fin d, α u j • (wTop j).1 ∈ U := fun u ↦ by
      have hspec := congrArg (LinearMap.range (U.mkQ.comp V.subtype)).subtype
        (Classical.choose_spec (hex_α u))
      rw [map_sum] at hspec
      have hmkQ : U.mkQ (∑ j : Fin d, α u j • (wTop j).1) = U.mkQ (wBot u).1 := by
        rw [map_sum]
        exact (Finset.sum_congr rfl fun j _ ↦ map_smul U.mkQ (α u j) (wTop j).1).trans hspec
      rw [← Submodule.ker_mkQ U, LinearMap.mem_ker, map_sub, hmkQ, sub_self]
    let shift : Fin (n - d) → U := fun u ↦
      - (∑ j : Fin d, α u j • xTop j) + ⟨(wBot u).1 - ∑ j : Fin d, α u j • (wTop j).1, hα_mem u⟩
    set S_span : Finset (Fin (n - d) → U) := Finset.univ.filter fun z : Fin (n - d) → U ↦
      Module.finrank F (Submodule.span F (Set.range z)) = min (Module.finrank F U) (n - d)
    have hcard_le : S_span.card ≤ (Finset.univ.filter fun xBot : Fin (n - d) → U ↦
        let p := eΩ.symm ⟨(wTop, wBot, xTop), xBot⟩
        let Y := matOfSubmoduleRows U p.1 + matOfSubmoduleRows V p.2
        Y.rank = d + min k (n - d) ∧
          Module.finrank F ↥(U ⊓ rowSpace Y) = min k (n - d)).card := by
      refine Finset.card_le_card_of_injOn (fun z ↦ z - shift) (fun z hz ↦ ?_)
        fun z₁ _ z₂ _ h ↦ sub_left_inj.mp h
      have hz' : Module.finrank F (Submodule.span F (Set.range z)) = min k (n - d) := by
        have hm := (Finset.mem_filter.mp hz).2; rwa [hU] at hm
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
      have hz_eq : (fun u : Fin (n - d) ↦ (z - shift) u - ∑ j : Fin d, α u j • xTop j +
          ⟨(wBot u).1 - ∑ j : Fin d, α u j • (wTop j).1, hα_mem u⟩) = z := by
        ext u; simp [shift]; abel
      exact generic_dims_of_quotient_and_shift hU hd hV_map_dim hwTop hα_mem (hz_eq.symm ▸ hz')
    have heuler_le : eulerQProd k (Fintype.card F) ≤ probSpanDimEqMin F U (n - d) := by
      have hp := prod_le_probSpanDimEqMin F U (n - d); rwa [hU, ← eulerQProd_eq_prod_sub] at hp
    calc eulerQProd k (Fintype.card F) ≤ probSpanDimEqMin F U (n - d) := heuler_le
      _ = (S_span.card : ℝ) / (Fintype.card (Fin (n - d) → U) : ℝ) := by
            rw [probSpanDimEqMin_eq_card_div]
      _ ≤ _ := div_le_div_of_nonneg_right (by exact_mod_cast hcard_le) (by positivity)
  have hmain := fiber_prob_ge_mul eΩ (Fintype.card_pos (α := Fin (n - d) → U))
    (fun _ ↦ rfl) goodBase _ hfib_bound
  rw [hbase_prob, Finset.filter_congr_decidable] at hmain
  rw [Finset.filter_congr_decidable]; exact hmain

private lemma fiber_generic_prob_ge {F : Type*} [Field F] [Fintype F]
    {n m k t δ : ℕ} (hk : k ≤ n) (ht : t ≤ n)
    {U V : Submodule F (Fin m → F)} (hU : Module.finrank F U = k) (hV : Module.finrank F V = t)
    (hUV : Module.finrank F ↥(U ⊓ V) = δ)
    [DecidablePred fun p : {X : Matrix (Fin n) (Fin m) F // rowSpace X = U} ×
        {W : Matrix (Fin n) (Fin m) F // rowSpace W = V} ↦
      (p.1.1 + p.2.1).rank = (t - δ) + min k (n - (t - δ)) ∧
        Module.finrank F ↥(rowSpace p.1.1 ⊓ rowSpace (p.1.1 + p.2.1)) = min k (n - (t - δ))] :
    1 - 16 * (1 - eulerQProd (t - δ) (Fintype.card F) * eulerQProd k (Fintype.card F)) ≤
      ((Finset.univ.filter fun p : {X : Matrix (Fin n) (Fin m) F // rowSpace X = U} ×
            {W : Matrix (Fin n) (Fin m) F // rowSpace W = V} ↦
          (p.1.1 + p.2.1).rank = (t - δ) + min k (n - (t - δ)) ∧
            Module.finrank F ↥(rowSpace p.1.1 ⊓ rowSpace (p.1.1 + p.2.1)) =
              min k (n - (t - δ))).card : ℝ) /
        (Fintype.card ({X : Matrix (Fin n) (Fin m) F // rowSpace X = U} ×
          {W : Matrix (Fin n) (Fin m) F // rowSpace W = V}) : ℝ) := by
  classical
  set q : ℕ := Fintype.card F
  have hq2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (Nat.succ_le_of_lt Fintype.one_lt_card)
  set d : ℕ := t - δ
  set Ω := (Fin n → U) × (Fin n → V)
  set E : Finset Ω := (Finset.univ.filter fun x : Fin n → U ↦ Submodule.span F (Set.range x) = ⊤) ×ˢ
    (Finset.univ.filter fun w : Fin n → V ↦ Submodule.span F (Set.range w) = ⊤)
  set G : Finset Ω := Finset.univ.filter fun p : Ω ↦
    let Y := matOfSubmoduleRows U p.1 + matOfSubmoduleRows V p.2
    Y.rank = d + min k (n - d) ∧ Module.finrank F ↥(U ⊓ rowSpace Y) = min k (n - d)
  let eqvE : {p : Ω // p ∈ E} ≃ {X : Matrix (Fin n) (Fin m) F // rowSpace X = U} ×
      {W : Matrix (Fin n) (Fin m) F // rowSpace W = V} :=
    { toFun := fun ⟨⟨x, w⟩, hp⟩ ↦
        (matOfSubmoduleRowsSpanEquiv U ⟨x, (Finset.mem_filter.mp (Finset.mem_product.mp hp).1).2⟩,
          matOfSubmoduleRowsSpanEquiv V ⟨w, (Finset.mem_filter.mp (Finset.mem_product.mp hp).2).2⟩)
      invFun := fun ⟨X, W⟩ ↦
        ⟨((matOfSubmoduleRowsSpanEquiv U).symm X, (matOfSubmoduleRowsSpanEquiv V).symm W),
          Finset.mem_product.mpr
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ((matOfSubmoduleRowsSpanEquiv U).symm X).2⟩,
              Finset.mem_filter.mpr
                ⟨Finset.mem_univ _, ((matOfSubmoduleRowsSpanEquiv V).symm W).2⟩⟩⟩
      left_inv := fun ⟨⟨x, w⟩, _⟩ ↦ Subtype.ext <| Prod.ext
        (congrArg Subtype.val ((matOfSubmoduleRowsSpanEquiv U).left_inv _))
        (congrArg Subtype.val ((matOfSubmoduleRowsSpanEquiv V).left_inv _))
      right_inv := fun ⟨X, W⟩ ↦ Prod.ext ((matOfSubmoduleRowsSpanEquiv U).right_inv X)
        ((matOfSubmoduleRowsSpanEquiv V).right_inv W) }
  have hcard_E : E.card = Fintype.card ({X : Matrix (Fin n) (Fin m) F // rowSpace X = U} ×
      {W : Matrix (Fin n) (Fin m) F // rowSpace W = V}) := by
    rw [← Fintype.card_coe, Fintype.card_congr eqvE]
  have hinter_le : (E ∩ G).card ≤
      (Finset.univ.filter fun p : {X : Matrix (Fin n) (Fin m) F // rowSpace X = U} ×
          {W : Matrix (Fin n) (Fin m) F // rowSpace W = V} ↦
        (p.1.1 + p.2.1).rank = d + min k (n - d) ∧
          Module.finrank F ↥(rowSpace p.1.1 ⊓ rowSpace (p.1.1 + p.2.1)) =
            min k (n - d)).card := by
    rw [← Finset.card_attach]
    refine Finset.card_le_card_of_injOn (fun p ↦ eqvE ⟨p.1, (Finset.mem_inter.mp p.2).1⟩)
      (fun p _ ↦ ?_) fun p₁ _ p₂ _ h ↦
        Subtype.ext (congrArg (Subtype.val : {q : Ω // q ∈ E} → Ω) (eqvE.injective h))
    have hpG : p.1 ∈ G := (Finset.mem_inter.mp p.2).2
    simp only [G, Finset.mem_filter, Finset.mem_univ, true_and] at hpG
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [(eqvE ⟨p.1, (Finset.mem_inter.mp p.2).1⟩).1.2]; exact hpG
  have hpE : (1 / 16 : ℝ) < (E.card : ℝ) / (Fintype.card Ω : ℝ) := by
    rw [Finset.card_product, Fintype.card_prod, Nat.cast_mul, Nat.cast_mul, mul_div_mul_comm,
      card_span_eq_top_div_eq_probSpanDimEqMin (hU ▸ hk),
      card_span_eq_top_div_eq_probSpanDimEqMin (hV ▸ ht)]
    have h1 : (1 / 4 : ℝ) < probSpanDimEqMin F U n := (one_fourth_lt_eulerQProd hq2).trans_le
      (hU ▸ (probSpanDimEqMin_self F U).symm.trans_le (probSpanDimEqMin_self_le (hU ▸ hk)))
    have h2 : (1 / 4 : ℝ) < probSpanDimEqMin F V n := (one_fourth_lt_eulerQProd hq2).trans_le
      (hV ▸ (probSpanDimEqMin_self F V).symm.trans_le (probSpanDimEqMin_self_le (hV ▸ ht)))
    nlinarith
  have hE_pos : 0 < E.card := by
    by_contra h0; rw [Nat.eq_zero_of_not_pos h0, Nat.cast_zero, zero_div] at hpE; linarith
  have hpG : eulerQProd d q * eulerQProd k q ≤ (G.card : ℝ) / (Fintype.card Ω : ℝ) :=
    unconditional_generic_prob_ge ht hU hV hUV
  have hΩ_pos : (0 : ℝ) < (Fintype.card Ω : ℝ) := by positivity
  have hpG_le_one : (G.card : ℝ) / (Fintype.card Ω : ℝ) ≤ 1 :=
    (div_le_one hΩ_pos).mpr (by exact_mod_cast Finset.card_le_univ G)
  have hratio_eq : ((Fintype.card Ω : ℝ) - (G.card : ℝ)) / (E.card : ℝ) =
      (1 - (G.card : ℝ) / (Fintype.card Ω : ℝ)) / ((E.card : ℝ) / (Fintype.card Ω : ℝ)) := by
    have hE_ne : (E.card : ℝ) ≠ 0 := by exact_mod_cast hE_pos.ne'
    field_simp [hΩ_pos.ne', hE_ne]
  have hdiv_le :
      (1 - (G.card : ℝ) / (Fintype.card Ω : ℝ)) / ((E.card : ℝ) / (Fintype.card Ω : ℝ)) ≤
        16 * (1 - eulerQProd d q * eulerQProd k q) :=
    calc (1 - (G.card : ℝ) / (Fintype.card Ω : ℝ)) / ((E.card : ℝ) / (Fintype.card Ω : ℝ))
        ≤ (1 - (G.card : ℝ) / (Fintype.card Ω : ℝ)) / (1 / 16 : ℝ) :=
            div_le_div_of_nonneg_left (sub_nonneg.mpr hpG_le_one) (by norm_num) hpE.le
      _ = 16 * (1 - (G.card : ℝ) / (Fintype.card Ω : ℝ)) := by ring
      _ ≤ 16 * (1 - eulerQProd d q * eulerQProd k q) := by linarith
  calc 1 - 16 * (1 - eulerQProd d q * eulerQProd k q)
      ≤ 1 - ((Fintype.card Ω : ℝ) - (G.card : ℝ)) / (E.card : ℝ) := by rw [hratio_eq]; linarith
    _ ≤ ((E ∩ G).card : ℝ) / (E.card : ℝ) := card_inter_div_ge E G hE_pos
    _ ≤ _ := by
          rw [← hcard_E, Finset.filter_congr_decidable]
          exact div_le_div_of_nonneg_right (by exact_mod_cast hinter_le) (by positivity)

/-- Explicit finite-$q$ lower bound on `probGenericDimensions` obtained by conditioning on the
row-space pair $(U, V)$ having generic intersection dimension $\delta = k + t - m$. -/
theorem le_probGenericDimensions (F : Type*) [Field F] [Fintype F]
    {n m k t : ℕ} (hk : k ≤ min n m) (ht : t ≤ min n m) :
    probSubspaceInfDimEq F m k t
        (hk.trans (Nat.min_le_right n m)) (ht.trans (Nat.min_le_right n m)) (k + t - m) *
      (1 - 16 * (1 - eulerQProd (t - (k + t - m)) (Fintype.card F) *
        eulerQProd k (Fintype.card F))) ≤ probGenericDimensions F n m k t hk ht := by
  classical
  have hkn : k ≤ n := hk.trans (Nat.min_le_left n m)
  have hkm : k ≤ m := hk.trans (Nat.min_le_right n m)
  have htn : t ≤ n := ht.trans (Nat.min_le_left n m)
  have htm : t ≤ m := ht.trans (Nat.min_le_right n m)
  let _ := nonempty_matrix_rank_eq (F := F) hk
  let _ := nonempty_matrix_rank_eq (F := F) ht
  let _ := nonempty_submodule_finrank_eq (F := F) hkm
  let _ := nonempty_submodule_finrank_eq (F := F) htm
  set MX := {X : Matrix (Fin n) (Fin m) F // X.rank = k}
  set MW := {W : Matrix (Fin n) (Fin m) F // W.rank = t}
  set Sk := {U : Submodule F (Fin m → F) // Module.finrank F U = k}
  set St := {V : Submodule F (Fin m → F) // Module.finrank F V = t}
  set q : ℕ := Fintype.card F
  set Ck : ℕ := ∏ i ∈ Finset.range k, (q ^ n - q ^ i)
  set Ct : ℕ := ∏ i ∈ Finset.range t, (q ^ n - q ^ i)
  have hC_pos : 0 < Ck * Ct := Nat.mul_pos
    (Finset.prod_pos fun i hi ↦ Nat.sub_pos_of_lt
      (Nat.pow_lt_pow_right Fintype.one_lt_card (by have := Finset.mem_range.mp hi; omega)))
    (Finset.prod_pos fun i hi ↦ Nat.sub_pos_of_lt
      (Nat.pow_lt_pow_right Fintype.one_lt_card (by have := Finset.mem_range.mp hi; omega)))
  let eqv : MX × MW ≃ Σ uv : Sk × St,
      {X : Matrix (Fin n) (Fin m) F // rowSpace X = uv.1.1} ×
        {W : Matrix (Fin n) (Fin m) F // rowSpace W = uv.2.1} :=
    ((matrixRankSigmaEquiv F n m k).prodCongr (matrixRankSigmaEquiv F n m t)).trans
      { toFun := fun ⟨⟨U, X⟩, ⟨V, W⟩⟩ ↦ ⟨(U, V), (X, W)⟩
        invFun := fun ⟨⟨U, V⟩, ⟨X, W⟩⟩ ↦ (⟨U, X⟩, ⟨V, W⟩)
        left_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ rfl
        right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ rfl }
  have hfib_card : ∀ uv : Sk × St,
      Fintype.card ({X : Matrix (Fin n) (Fin m) F // rowSpace X = uv.1.1} ×
        {W : Matrix (Fin n) (Fin m) F // rowSpace W = uv.2.1}) = Ck * Ct := fun uv ↦ by
    rw [Fintype.card_prod, card_matrix_rowSpace_eq uv.1.2 hkn,
      card_matrix_rowSpace_eq uv.2.2 htn]
  set goodUV : Finset (Sk × St) :=
    Finset.univ.filter (· ∈ {uv : Sk × St | Module.finrank F ↥(uv.1.1 ⊓ uv.2.1) = k + t - m})
  have hrk_eq : (t - (k + t - m)) + min k (n - (t - (k + t - m))) = min (t + k) (min m n) := by
    omega
  have hstep := fiber_prob_ge_mul eqv hC_pos hfib_card goodUV
    (· ∈ {p : MX × MW | (p.1.1 + p.2.1).rank = min (t + k) (min m n) ∧
      Module.finrank F ↥(rowSpace p.1.1 ⊓ rowSpace (p.1.1 + p.2.1)) =
        min k (n - (t - (k + t - m)))})
    (c := 1 - 16 * (1 - eulerQProd (t - (k + t - m)) q * eulerQProd k q)) fun uv huv ↦ by
      simp only [goodUV, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at huv
      have h := fiber_generic_prob_ge hkn htn uv.1.2 uv.2.2 huv
      rw [hrk_eq, hfib_card uv, Finset.filter_congr_decidable] at h; exact h
  rw [probGenericDimensions_eq_pair, toReal_toOuterMeasure_uniformFintype,
    probSubspaceInfDimEq_def, toReal_toOuterMeasure_uniformFintype]
  exact hstep

/-- For fixed $n, m, k, t \in \mathbb{N}$ with $k \le \min\{n, m\}$ and $t \le \min\{n, m\}$, as
the prime power $q \to \infty$, the probability under uniform $(X, W, A)$ that $Y = A(X + W)$
simultaneously satisfies $\mathrm{rank}(Y) = \min\{t + k, m, n\}$ and
$\dim_{\mathbb{F}_q}(\mathrm{rowSpace}(X) \sqcap \mathrm{rowSpace}(Y)) =
\min\{k, n - (t - (k + t - m))\}$ tends to $1$. -/
theorem lem_generic_dimensions {n m k t : ℕ} (hk : k ≤ min n m) (ht : t ≤ min n m) :
    Filter.Tendsto
      (fun q : {q : ℕ // IsPrimePow q} ↦ probGenericDimensions (PrimePowField q) n m k t hk ht)
      Filter.atTop (nhds 1) := by
  have he₁ := (tendsto_eulerQProd_atTop (t - (k + t - m))).comp tendsto_primePow_atTop
  have he₂ := (tendsto_eulerQProd_atTop k).comp tendsto_primePow_atTop
  have hc : Filter.Tendsto (fun q : {q : ℕ // IsPrimePow q} ↦
      1 - 16 * (1 - eulerQProd (t - (k + t - m)) (q.1 : ℝ) * eulerQProd k (q.1 : ℝ)))
      Filter.atTop (nhds 1) := by
    have hprod := he₁.mul he₂; rw [mul_one] at hprod
    have hsub := tendsto_const_nhds (x := (1 : ℝ)).sub hprod; rw [sub_self] at hsub
    have hmul := hsub.const_mul 16; rw [mul_zero] at hmul
    simpa using tendsto_const_nhds (x := (1 : ℝ)).sub hmul
  have hlow : Filter.Tendsto (fun q : {q : ℕ // IsPrimePow q} ↦
      probSubspaceInfDimEq (PrimePowField q) m k t
        (hk.trans (Nat.min_le_right n m)) (ht.trans (Nat.min_le_right n m)) (k + t - m) *
        (1 - 16 * (1 - eulerQProd (t - (k + t - m)) (q.1 : ℝ) * eulerQProd k (q.1 : ℝ))))
      Filter.atTop (nhds 1) := by simpa using (lem_subspace_intersection hk ht).mul hc
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
  · filter_upwards with q
    have h := le_probGenericDimensions (PrimePowField q) hk ht; rwa [card_primePowField] at h
  · filter_upwards with q
    let _ : DecidableEq (PrimePowField q) := Classical.decEq (PrimePowField q)
    let _ := nonempty_matrix_rank_eq (F := PrimePowField q) hk
    let _ := nonempty_matrix_rank_eq (F := PrimePowField q) ht
    rw [probGenericDimensions_def]; exact toReal_toOuterMeasure_uniformFintype_le_one _

/-- Truncation-free signed-integer formulation of `lem_generic_dimensions` using
$\delta = \max\{0, (k : \mathbb{Z}) + t - m\} \in \mathbb{Z}$. -/
theorem lem_generic_dimensions_int {n m k t : ℕ} (hk : k ≤ min n m) (ht : t ≤ min n m) :
    Filter.Tendsto (fun q : {q : ℕ // IsPrimePow q} ↦
      let _ := nonempty_matrix_rank_eq (F := PrimePowField q) hk
      let _ := nonempty_matrix_rank_eq (F := PrimePowField q) ht
      let δ : ℤ := max 0 ((k : ℤ) + t - m)
      ((PMF.uniformFintype ({X : Matrix (Fin n) (Fin m) (PrimePowField q) // X.rank = k} ×
          {W : Matrix (Fin n) (Fin m) (PrimePowField q) // W.rank = t} ×
          Matrix.GeneralLinearGroup (Fin n) (PrimePowField q))).toOuterMeasure
        {p | let Y := (p.2.2 : Matrix (Fin n) (Fin n) (PrimePowField q)) * (p.1.1 + p.2.1.1)
          (Y.rank : ℤ) = min ((t : ℤ) + k) (min (m : ℤ) n) ∧
            (Module.finrank (PrimePowField q) ↥(rowSpace p.1.1 ⊓ rowSpace Y) : ℤ) =
              min (k : ℤ) ((n : ℤ) - ((t : ℤ) - δ))}).toReal) Filter.atTop (nhds 1) := by
  have hkm : k ≤ m := hk.trans (Nat.min_le_right n m)
  have htn : t ≤ n := ht.trans (Nat.min_le_left n m)
  have h1 : ((min (t + k) (min m n) : ℕ) : ℤ) = min ((t : ℤ) + k) (min (m : ℤ) n) := by omega
  have h2 : ((min k (n - (t - (k + t - m))) : ℕ) : ℤ) =
      min (k : ℤ) ((n : ℤ) - ((t : ℤ) - max 0 ((k : ℤ) + t - m))) := by omega
  refine (lem_generic_dimensions hk ht).congr fun q ↦ ?_
  let _ := nonempty_matrix_rank_eq (F := PrimePowField q) hk
  let _ := nonempty_matrix_rank_eq (F := PrimePowField q) ht
  rw [probGenericDimensions_def]; dsimp only; rw [uniformFintype_congr_fintype _ inferInstance]
  exact congrArg _ <| congrArg _ <|
    Set.ext fun p ↦ by simp only [Set.mem_ofPred_eq, ← h1, ← h2, Nat.cast_inj]

end GenericDimensions

end Papers.arxiv_2210_14100
