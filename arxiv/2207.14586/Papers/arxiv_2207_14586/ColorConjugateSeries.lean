module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hunter Waldron, "Bijective Approaches for
   Schmidt-Type Theorems", arXiv:2207.14586, https://arxiv.org/abs/2207.14586. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_14586.ColorConjugate
import Mathlib.RingTheory.MvPowerSeries.Rename

/-!
# Color-Slice Generating Functions and Bridges–Uncu Identities

Color-slice decomposition `coloredPartitionSigmaEquiv` of $t$-colored partitions into $t$-tuples
of Young diagrams, multivariate generating function identities implied by $\mathrm{C}_{t,r}$, and
the Bridges–Uncu specializations for Hunter Waldron, *Bijective Approaches for Schmidt-Type
Theorems* (`arXiv:2207.14586v1`).

## Main declarations

- `Papers.«arxiv-2207.14586».ofColorYoungDiagramsParts`,
  `Papers.«arxiv-2207.14586».ofColorYoungDiagrams`,
  `Papers.«arxiv-2207.14586».coloredPartitionSigmaEquiv`: bijection between $t$-colored partitions
  and `Fin t → YoungDiagram` via color slices.
- `Papers.«arxiv-2207.14586».color_conjugate_identity_1`,
  `Papers.«arxiv-2207.14586».color_conjugate_identity_1_invOfUnit`,
  `Papers.«arxiv-2207.14586».color_conjugate_identity_2`,
  `Papers.«arxiv-2207.14586».color_conjugate_identity_2_invOfUnit`: color-conjugate generating
  function identities over commutative topological rings.
- `Papers.«arxiv-2207.14586».bridges_uncu_1`,
  `Papers.«arxiv-2207.14586».bridges_uncu_1_invOfUnit`,
  `Papers.«arxiv-2207.14586».bridges_uncu_2`,
  `Papers.«arxiv-2207.14586».bridges_uncu_2_invOfUnit`: Bridges–Uncu odd and even Schmidt
  weight generating function identities (`t = 2, r = 1, 2`).
- `Papers.«arxiv-2207.14586».colorConjugate_eq8_erratum_counterexample`: counterexample on
  `MvPowerSeries (Fin 2) ℤ` showing why the exponent swap in eq. (21) (`final_draft.tex:637`) fails.
- `Papers.«arxiv-2207.14586».color_conjugate_series_witness`: concrete non-vacuity instantiation
  witness over `ℤ` (with discrete topology).

## Source correspondence

- `arXiv:2207.14586v1`, Section 1 (Theorem 1.6 `\label{theorem:bridges_uncu}`,
  `\label{theorem:bridges_uncu_1}`; Theorem 1.9 `\label{theorem:color_conjugate_identity}`,
  `\label{theorem:color_conjugate_identity_1}`, `\label{theorem:color_conjugate_identity_2}`)
  and Section 4 (proof of Theorem 1.9, eq. (21), lines 633–642).

## Formalization notes

- Section 4, eq. (21) (`final_draft.tex:637`): written $\sum_{\lambda \in \mathcal{P}^t}
  z^{\lambda_1} q^{\ell(\lambda)} = (qz; q)_\infty^{-t}$ instead of $\sum_{\mu \in \mathcal{P}^t}
  z^{\ell(\mu)} q^{|\mu|} = (qz; q)_\infty^{-t}$ (`colorConjugate_eq8_erratum_counterexample`).
-/

@[expose] public section

namespace Papers.arxiv_2207_14586

open scoped BigOperators Finset

/-! ### Color-slice decomposition and generating function identities -/

private lemma sigma_coloredPartition_ext {α : ℕ → ℕ}
    {a b : Σ n : ℕ, Combinatorics.ColoredPartition α n} (hparts : a.2.parts = b.2.parts) :
    a = b := by
  rcases a with ⟨n₁, μ₁⟩; rcases b with ⟨n₂, μ₂⟩
  have hn : n₁ = n₂ := by rw [← μ₁.parts_sum, hparts, μ₂.parts_sum]
  subst hn; congr 1; ext1; exact hparts

private lemma multiset_map_sum_finset {α β γ : Type*} (s : Finset α) (f : α → Multiset β)
    (g : β → γ) : (∑ x ∈ s, f x).map g = ∑ x ∈ s, (f x).map g := by
  classical induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => rw [Finset.sum_insert ha, Multiset.map_add, ih, Finset.sum_insert ha]

private lemma multiset_filter_sum_finset {α β : Type*} (s : Finset α) (f : α → Multiset β)
    (p : β → Prop) [DecidablePred p] : (∑ x ∈ s, f x).filter p = ∑ x ∈ s, (f x).filter p := by
  classical induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => rw [Finset.sum_insert ha, Multiset.filter_add, ih, Finset.sum_insert ha]

private lemma sum_filter_snd_eq_self (s : Multiset (ℕ × ℕ)) (t : ℕ) (hs : ∀ p ∈ s, p.2 < t) :
    (∑ c ∈ Finset.range t, s.filter (·.2 = c)) = s := by
  classical
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons a s ih =>
    have ha : a.2 < t := hs a (Multiset.mem_cons_self _ _)
    have hsplit : (∑ c ∈ Finset.range t, (a ::ₘ s).filter (·.2 = c)) =
        ∑ c ∈ Finset.range t, ((if c = a.2 then {a} else 0) + s.filter (·.2 = c)) :=
      Finset.sum_congr rfl fun c _ ↦ by
        by_cases hca : c = a.2
        · simp [Multiset.filter_cons_of_pos, hca]
        · simp [Multiset.filter_cons_of_neg, hca, ne_comm.mp hca]
    rw [hsplit, Finset.sum_add_distrib, ih fun p hp ↦ hs p (Multiset.mem_cons_of_mem hp),
      Finset.sum_ite_eq']
    split_ifs with hmem; · exact Multiset.singleton_add a s
    · exact absurd (Finset.mem_range.mpr ha) hmem

/-- Multiset of colored parts formed from a `t`-tuple of Young diagrams `δ`. -/
def ofColorYoungDiagramsParts {t : ℕ} (δ : Fin t → _root_.YoungDiagram) : Multiset (ℕ × ℕ) :=
  ∑ c : Fin t, ((δ c).rowLens : Multiset ℕ).map (·, c.1)

/-- The first-coordinate sum of `ofColorYoungDiagramsParts δ` equals the sum of diagram sizes. -/
theorem sum_ofColorYoungDiagramsParts_fst {t : ℕ} (δ : Fin t → _root_.YoungDiagram) :
    ((ofColorYoungDiagramsParts δ).map Prod.fst).sum = ∑ c : Fin t, (δ c).card := by
  rw [ofColorYoungDiagramsParts, multiset_map_sum_finset, Multiset.sum_sum]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [Multiset.map_map]; simp only [Function.comp_def, Multiset.map_id']
  rw [Multiset.sum_coe, _root_.YoungDiagram.sum_rowLens_eq_card]

/-- Colored partition assembled from `t` independent Young diagrams `δ : Fin t → YoungDiagram`. -/
def ofColorYoungDiagrams {t : ℕ} (δ : Fin t → _root_.YoungDiagram) :
    Combinatorics.ColoredPartition (fun _ ↦ t) (∑ c : Fin t, (δ c).card) where
  parts := ofColorYoungDiagramsParts δ
  parts_pos hp := by
    rw [ofColorYoungDiagramsParts, Multiset.mem_sum] at hp; obtain ⟨c, _, hc⟩ := hp
    obtain ⟨m, hm, rfl⟩ := Multiset.mem_map.mp hc
    exact (δ c).pos_of_mem_rowLens m (Multiset.mem_coe.mp hm)
  parts_color hp := by
    rw [ofColorYoungDiagramsParts, Multiset.mem_sum] at hp; obtain ⟨c, _, hc⟩ := hp
    obtain ⟨_, _, rfl⟩ := Multiset.mem_map.mp hc; exact c.isLt
  parts_sum := sum_ofColorYoungDiagramsParts_fst δ

private lemma filter_ofColorYoungDiagramsParts {t : ℕ} (δ : Fin t → _root_.YoungDiagram)
    (c : Fin t) :
    (ofColorYoungDiagramsParts δ).filter (·.2 = c.1) =
      ((δ c).rowLens : Multiset ℕ).map (·, c.1) := by
  rw [ofColorYoungDiagramsParts, multiset_filter_sum_finset, Finset.sum_eq_single c
    (fun c' _ hc' ↦ Multiset.filter_eq_nil.mpr fun p hp heq ↦ by
      obtain ⟨_, _, rfl⟩ := Multiset.mem_map.mp hp; exact hc' (Fin.ext heq))
    (fun hmem ↦ absurd (Finset.mem_univ c) hmem)]
  exact Multiset.filter_eq_self.mpr fun p hp ↦ by obtain ⟨_, _, rfl⟩ := Multiset.mem_map.mp hp; rfl

/-- Equivalence between all `t`-colored partitions and `t`-tuples of Young diagrams. -/
def coloredPartitionSigmaEquiv (t : ℕ) :
    (Σ n : ℕ, Combinatorics.ColoredPartition (fun _ ↦ t) n) ≃ (Fin t → _root_.YoungDiagram) where
  toFun x c := _root_.YoungDiagram.ofPartition (ColoredPartition.colorSlice x.2 c.1)
  invFun δ := ⟨∑ c : Fin t, (δ c).card, ofColorYoungDiagrams δ⟩
  left_inv x := by
    rcases x with ⟨n, μ⟩; refine sigma_coloredPartition_ext ?_
    change ofColorYoungDiagramsParts
      (fun c : Fin t ↦ _root_.YoungDiagram.ofPartition (ColoredPartition.colorSlice μ c.1)) =
      μ.parts
    rw [ofColorYoungDiagramsParts]
    have hslice : ∀ c : Fin t,
        ((_root_.YoungDiagram.ofPartition
          (ColoredPartition.colorSlice μ c.1)).rowLens : Multiset ℕ).map (·, c.1) =
          μ.parts.filter (·.2 = c.1) := fun c ↦ by
      rw [_root_.YoungDiagram.rowLens_ofPartition_eq_sort_parts, Multiset.sort_eq,
        ColoredPartition.colorSlice_parts, Multiset.map_map, Function.comp_def]
      conv_rhs => rw [← Multiset.map_id' (μ.parts.filter (·.2 = c.1))]
      exact Multiset.map_congr rfl fun p hp ↦ Prod.ext rfl (Multiset.mem_filter.mp hp).2.symm
    simp_rw [hslice]; rw [Fin.sum_univ_eq_sum_range (fun d ↦ μ.parts.filter (·.2 = d)) t]
    exact sum_filter_snd_eq_self μ.parts t fun _ hp ↦ μ.parts_color hp
  right_inv δ := by
    refine funext fun c ↦ _root_.YoungDiagram.rowLen_injective (funext fun i ↦ ?_)
    dsimp only
    rw [← _root_.YoungDiagram.getD_rowLens, ← _root_.YoungDiagram.getD_rowLens,
      _root_.YoungDiagram.rowLens_ofPartition_eq_sort_parts]
    have hparts : (ColoredPartition.colorSlice (ofColorYoungDiagrams δ) c.1).parts =
        ((δ c).rowLens : Multiset ℕ) := by
      rw [ColoredPartition.colorSlice_parts]
      change ((ofColorYoungDiagramsParts δ).filter (·.2 = c.1)).map Prod.fst = _
      rw [filter_ofColorYoungDiagramsParts δ c, Multiset.map_map]; simp
    rw [hparts, _root_.YoungDiagram.sort_coe_rowLens]

@[simp] theorem coloredPartitionSigmaEquiv_symm_fst (t : ℕ) (δ : Fin t → _root_.YoungDiagram) :
    ((coloredPartitionSigmaEquiv t).symm δ).1 = ∑ c : Fin t, (δ c).card := rfl

@[simp] theorem colorCount_coloredPartitionSigmaEquiv_symm (t : ℕ)
    (δ : Fin t → _root_.YoungDiagram) (c : Fin t) :
    ColoredPartition.colorCount ((coloredPartitionSigmaEquiv t).symm δ).2 c.1 =
      (δ c).colLen 0 := by
  rw [ColoredPartition.colorCount_def]
  change ((ofColorYoungDiagramsParts δ).filter (·.2 = c.1)).card = _
  rw [filter_ofColorYoungDiagramsParts, Multiset.card_map, Multiset.coe_card,
    _root_.YoungDiagram.length_rowLens]

@[simp] theorem card_parts_coloredPartitionSigmaEquiv_symm (t : ℕ)
    (δ : Fin t → _root_.YoungDiagram) :
    ((coloredPartitionSigmaEquiv t).symm δ).2.parts.card = ∑ c : Fin t, (δ c).colLen 0 := by
  change (ofColorYoungDiagramsParts δ).card = _
  rw [ofColorYoungDiagramsParts, Multiset.card_sum]; refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [Multiset.card_map, Multiset.coe_card, _root_.YoungDiagram.length_rowLens]

section GeneratingFunctionIdentities
open _root_.MvPowerSeries _root_.MvPowerSeries.WithPiTopology

private def fiberProdEquiv {α β σ : Type*} [DecidableEq σ] (e₁ : α → (σ →₀ ℕ))
    (e₂ : β → (σ →₀ ℕ)) (d : σ →₀ ℕ) :
    { x : α × β // e₁ x.1 + e₂ x.2 = d } ≃
      Σ p : Finset.antidiagonal d, { a // e₁ a = p.1.1 } × { b // e₂ b = p.1.2 } where
  toFun x := ⟨⟨(e₁ x.1.1, e₂ x.1.2), Finset.mem_antidiagonal.mpr x.2⟩, ⟨x.1.1, rfl⟩, ⟨x.1.2, rfl⟩⟩
  invFun y := ⟨(y.2.1.1, y.2.2.1), by
    rw [y.2.1.2, y.2.2.2]; exact Finset.mem_antidiagonal.mp y.1.2⟩
  left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
  right_inv := fun ⟨⟨⟨_, _⟩, _⟩, ⟨_, rfl⟩, ⟨_, rfl⟩⟩ ↦ rfl

private lemma finite_fiber_prod {α β σ : Type*} {e₁ : α → (σ →₀ ℕ)} {e₂ : β → (σ →₀ ℕ)}
    (h₁ : ∀ d, Finite { a // e₁ a = d }) (h₂ : ∀ d, Finite { b // e₂ b = d }) (d : σ →₀ ℕ) :
    Finite { x : α × β // e₁ x.1 + e₂ x.2 = d } := by
  classical have := h₁; have := h₂; exact Finite.of_equiv _ (fiberProdEquiv e₁ e₂ d).symm

private lemma finite_fiber_card_coord {σ : Type*} {e : _root_.YoungDiagram → (σ →₀ ℕ)} (i : σ)
    (he : ∀ μ, e μ i = μ.card) (d : σ →₀ ℕ) : Finite { μ : _root_.YoungDiagram // e μ = d } := by
  have := YoungDiagram.finite_card_le (d i)
  exact Finite.of_injective (fun x ↦ (⟨x.1, by
    have hi := congrArg (fun f : σ →₀ ℕ ↦ f i) x.2; rw [he] at hi; omega⟩ :
    { μ : _root_.YoungDiagram // μ.card ≤ d i })) (fun _ _ h ↦ Subtype.ext (congrArg
      (Subtype.val : { μ : _root_.YoungDiagram // μ.card ≤ d i } → _) h))

private lemma tsum_monomial_prod {α β σ R : Type*} [CommSemiring R] [TopologicalSpace R]
    [T2Space R] {e₁ : α → (σ →₀ ℕ)} {e₂ : β → (σ →₀ ℕ)}
    (h₁ : ∀ d, Finite { a // e₁ a = d }) (h₂ : ∀ d, Finite { b // e₂ b = d }) :
    (∑' x : α × β, monomial (e₁ x.1) (1 : R) * monomial (e₂ x.2) (1 : R)) =
      (∑' a : α, monomial (e₁ a) (1 : R)) * (∑' b : β, monomial (e₂ b) (1 : R)) := by
  classical
  let _ : ∀ d, Fintype { a // e₁ a = d } := fun _ ↦ Fintype.ofFinite _
  let _ : ∀ d, Fintype { b // e₂ b = d } := fun _ ↦ Fintype.ofFinite _
  have hfin := finite_fiber_prod h₁ h₂
  let _ : ∀ d, Fintype { x : α × β // e₁ x.1 + e₂ x.2 = d } := fun _ ↦ Fintype.ofFinite _
  rw [show (fun x : α × β ↦ monomial (e₁ x.1) (1 : R) * monomial (e₂ x.2) (1 : R)) =
    fun x ↦ monomial (e₁ x.1 + e₂ x.2) (1 : R) from funext fun _ ↦ by
      rw [monomial_mul_monomial, one_mul]]
  ext d
  rw [MvPowerSeries.coeff_tsum_monomial_of_finite_fiber hfin (fun _ ↦ (1 : R)) d, coeff_mul,
    Fintype.sum_equiv (fiberProdEquiv e₁ e₂ d) _ (fun _ ↦ (1 : R)) (fun _ ↦ rfl),
    Fintype.sum_sigma, ← Finset.sum_coe_sort (Finset.antidiagonal d)]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [MvPowerSeries.coeff_tsum_monomial_of_finite_fiber h₁ (fun _ ↦ (1 : R)) p.1.1,
    MvPowerSeries.coeff_tsum_monomial_of_finite_fiber h₂ (fun _ ↦ (1 : R)) p.1.2,
    Finset.sum_mul_sum, Fintype.sum_prod_type]; simp

private lemma prod_monomial_one {ι σ R : Type*} [CommSemiring R] (s : Finset ι)
    (g : ι → (σ →₀ ℕ)) :
    (∏ i ∈ s, monomial (g i) (1 : R)) = monomial (∑ i ∈ s, g i) (1 : R) := by
  classical induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, ih, monomial_mul_monomial, one_mul, Finset.sum_insert ha]

private lemma tsum_pi_monomial_prod {σ R : Type*} [CommSemiring R] [TopologicalSpace R]
    [T2Space R] :
    ∀ (m : ℕ) (α : Fin m → Type*) (e : (i : Fin m) → α i → (σ →₀ ℕ)),
      (∀ i d, Finite { a : α i // e i a = d }) →
      (∀ d, Finite { f : (i : Fin m) → α i // (∑ i, e i (f i)) = d }) ∧
        (∑' f : (i : Fin m) → α i, ∏ i : Fin m, monomial (e i (f i)) (1 : R)) =
          ∏ i : Fin m, ∑' a : α i, monomial (e i a) (1 : R) := by
  classical intro m; induction m with
  | zero =>
    intro α e _; refine ⟨fun _ ↦ Finite.of_injective (fun _ ↦ ())
      (fun _ _ _ ↦ Subtype.ext (funext fun i ↦ Fin.elim0 i)), ?_⟩
    rw [tsum_eq_single (fun i ↦ Fin.elim0 i)
      (fun _ hf ↦ absurd (funext fun i ↦ Fin.elim0 i) hf)]; simp
  | succ m ih =>
    intro α e he
    obtain ⟨hfin_tail, htsum_tail⟩ := ih (fun i ↦ α i.succ) (fun i ↦ e i.succ) (fun i ↦ he i.succ)
    let consEq : (α 0 × ((i : Fin m) → α i.succ)) ≃ ((i : Fin (m + 1)) → α i) :=
      { toFun := fun p ↦ Fin.cons p.1 p.2
        invFun := fun f ↦ (f 0, fun i ↦ f i.succ)
        left_inv := fun _ ↦ Prod.ext (by simp) (funext fun _ ↦ by simp)
        right_inv := fun _ ↦ funext fun i ↦ Fin.cases rfl (fun _ ↦ rfl) i }
    have hsum_eq : ∀ p : α 0 × ((i : Fin m) → α i.succ),
        (∑ i : Fin (m + 1), e i (consEq p i)) = e 0 p.1 + ∑ i : Fin m, e i.succ (p.2 i) :=
      fun _ ↦ by rw [Fin.sum_univ_succ]; rfl
    refine ⟨fun d ↦ by
      have := finite_fiber_prod (he 0) hfin_tail d
      exact Finite.of_equiv _ (Equiv.subtypeEquiv consEq fun p ↦ by rw [hsum_eq]), ?_⟩
    rw [← consEq.tsum_eq]
    simp_rw [show ∀ p : α 0 × ((i : Fin m) → α i.succ),
        (∏ i : Fin (m + 1), monomial (e i (consEq p i)) (1 : R)) =
          monomial (e 0 p.1) (1 : R) * monomial (∑ i : Fin m, e i.succ (p.2 i)) (1 : R) from
      fun _ ↦ by rw [Fin.prod_univ_succ, prod_monomial_one]; rfl]
    rw [tsum_monomial_prod (he 0) hfin_tail, show (∑' g : (i : Fin m) → α i.succ,
        monomial (∑ i : Fin m, e i.succ (g i)) (1 : R)) =
        ∏ i : Fin m, ∑' a : α i.succ, monomial (e i.succ a) (1 : R) by
      simp_rw [← prod_monomial_one Finset.univ]; exact htsum_tail, Fin.prod_univ_succ]

private lemma hasSum_colLen_le_rowLen_zero_mul_one_sub_pow {R : Type*} [CommRing R]
    [TopologicalSpace R] [T2Space R] [IsTopologicalRing R] (m : ℕ) :
    (∑' ν : { ν : _root_.YoungDiagram // ν.colLen 0 ≤ m },
      (X 0 : _root_.MvPowerSeries (Fin 2) R) ^ ν.1.rowLen 0) * (1 - X 0) ^ m = 1 := by
  let e1 : ℕ → (Fin 2 →₀ ℕ) := fun k ↦ Finsupp.single 0 k
  have hfin1 : ∀ d : Fin 2 →₀ ℕ, Finite { k : ℕ // e1 k = d } := fun d ↦
    Finite.of_injective (fun x : { k : ℕ // e1 k = d } ↦ (⟨x.1, by
      have h0 := congrArg (fun f : Fin 2 →₀ ℕ ↦ f 0) x.2; simp [e1] at h0; omega⟩ :
      Fin (d 0 + 1))) (fun _ _ h ↦ Subtype.ext (congrArg Fin.val h))
  have hgeom : (∑' k : ℕ, (X 0 : _root_.MvPowerSeries (Fin 2) R) ^ k) * (1 - X 0) = 1 := by
    have hsumm : Summable (fun k : ℕ ↦ (X 0 : _root_.MvPowerSeries (Fin 2) R) ^ k) :=
      (MvPowerSeries.summable_monomial_of_finite_fiber hfin1 (fun _ ↦ (1 : R))).congr
        fun k ↦ by simp [e1, X_pow_eq]
    exact hsumm.tsum_pow_mul_one_sub
  have hpi := (tsum_pi_monomial_prod (R := R) m (fun _ ↦ ℕ) (fun _ ↦ e1) (fun _ ↦ hfin1)).2
  have htsum_c : (∑' c : Fin m → ℕ,
      (X 0 : _root_.MvPowerSeries (Fin 2) R) ^ (∑ h : Fin m, c h)) =
      (∑' k : ℕ, (X 0 : _root_.MvPowerSeries (Fin 2) R) ^ k) ^ m := by
    have hlhs : (∑' c : Fin m → ℕ,
        (X 0 : _root_.MvPowerSeries (Fin 2) R) ^ (∑ h : Fin m, c h)) =
        ∑' c : Fin m → ℕ, ∏ h : Fin m, monomial (e1 (c h)) (1 : R) :=
      tsum_congr fun c ↦ by
        rw [← Finset.prod_pow_eq_pow_sum]
        exact Finset.prod_congr rfl fun h _ ↦ by simp [e1, X_pow_eq]
    rw [hlhs, hpi, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    congr 1; exact tsum_congr fun a ↦ by simp [e1, X_pow_eq]
  have htsum_ν : (∑' ν : { ν : _root_.YoungDiagram // ν.colLen 0 ≤ m },
      (X 0 : _root_.MvPowerSeries (Fin 2) R) ^ ν.1.rowLen 0) =
      ∑' c : Fin m → ℕ, (X 0 : _root_.MvPowerSeries (Fin 2) R) ^ (∑ h : Fin m, c h) := by
    rw [← (YoungDiagram.colMultEquiv m).symm.tsum_eq]
    exact tsum_congr fun c ↦ by rw [YoungDiagram.rowLen_zero_colMultEquiv_symm]
  rw [htsum_ν, htsum_c, ← mul_pow, hgeom, one_pow]

/-- **First color-conjugate generating function identity** (`1 ≤ t`, `1 ≤ r`):
$$\left(\sum_{\lambda \in \mathcal{P}} z^{\lambda_1} q^{\lambda_r + \lambda_{t+r} + \cdots}\right)
  (1 - z)^{r - 1} (qz; q)_\infty^t = 1.$$ -/
theorem color_conjugate_identity_1 {R : Type*} [CommRing R] [TopologicalSpace R]
    [T2Space R] [IsTopologicalRing R] {t r : ℕ} (ht : 1 ≤ t) (hr : 1 ≤ r) :
    (∑' lam : _root_.YoungDiagram,
      (X 0 : _root_.MvPowerSeries (Fin 2) R) ^ lam.rowLen 0 *
        (X 1) ^ YoungDiagram.schmidtWeight t r lam) *
      (1 - X 0) ^ (r - 1) *
      (∏' n : ℕ, (1 - (X 1 : _root_.MvPowerSeries (Fin 2) R) ^ (n + 1) * X 0)) ^ t = 1 := by
  let E : _root_.YoungDiagram ≃
      { ν : _root_.YoungDiagram // ν.colLen 0 ≤ r - 1 } × (Fin t → _root_.YoungDiagram) :=
    (colorConjugateEquiv t r ht hr).trans
      (Equiv.prodCongr (Equiv.refl _) (coloredPartitionSigmaEquiv t))
  let eν : { ν : _root_.YoungDiagram // ν.colLen 0 ≤ r - 1 } → (Fin 2 →₀ ℕ) :=
    fun ν ↦ Finsupp.single 0 (ν.1.rowLen 0)
  have hfin_ν : ∀ d : Fin 2 →₀ ℕ,
      Finite { ν : { ν : _root_.YoungDiagram // ν.colLen 0 ≤ r - 1 } // eν ν = d } := fun d ↦ by
    have := YoungDiagram.finite_colLen_zero_le_and_rowLen_zero_eq (r - 1) (d 0)
    exact Finite.of_injective
      (fun x ↦ (⟨x.1.1, x.1.2, by simpa [eν] using congrArg (fun f : Fin 2 →₀ ℕ ↦ f 0) x.2⟩ :
        { ν : _root_.YoungDiagram // ν.colLen 0 ≤ r - 1 ∧ ν.rowLen 0 = d 0 }))
      (fun _ _ h ↦ Subtype.ext (Subtype.ext (congrArg
        (Subtype.val :
          { ν : _root_.YoungDiagram // ν.colLen 0 ≤ r - 1 ∧ ν.rowLen 0 = d 0 } → _) h)))
  let eδ : _root_.YoungDiagram → (Fin 2 →₀ ℕ) :=
    fun μ ↦ Finsupp.single 0 (μ.colLen 0) + Finsupp.single 1 μ.card
  have hfin_δ1 := finite_fiber_card_coord (e := eδ) 1 fun μ ↦ by simp [eδ]
  obtain ⟨hfin_pi, htsum_pi⟩ := tsum_pi_monomial_prod (R := R) t
    (fun _ ↦ _root_.YoungDiagram) (fun _ ↦ eδ) (fun _ ↦ hfin_δ1)
  have hfactor : (∑' lam : _root_.YoungDiagram,
      (X 0 : _root_.MvPowerSeries (Fin 2) R) ^ lam.rowLen 0 *
        (X 1) ^ YoungDiagram.schmidtWeight t r lam) =
      (∑' ν : { ν : _root_.YoungDiagram // ν.colLen 0 ≤ r - 1 },
        (X 0 : _root_.MvPowerSeries (Fin 2) R) ^ ν.1.rowLen 0) *
      (∑' μ : _root_.YoungDiagram,
        (X 0 : _root_.MvPowerSeries (Fin 2) R) ^ μ.colLen 0 * (X 1) ^ μ.card) ^ t := by
    rw [← E.symm.tsum_eq]
    have hterm : ∀ p : { ν : _root_.YoungDiagram // ν.colLen 0 ≤ r - 1 } ×
        (Fin t → _root_.YoungDiagram),
        (X 0 : _root_.MvPowerSeries (Fin 2) R) ^ (E.symm p).rowLen 0 *
          (X 1) ^ YoungDiagram.schmidtWeight t r (E.symm p) =
        monomial (eν p.1) (1 : R) * monomial (∑ c : Fin t, eδ (p.2 c)) (1 : R) := fun p ↦ by
      have himg : colorConjugateEquiv t r ht hr (E.symm p) =
          (p.1, (coloredPartitionSigmaEquiv t).symm p.2) := by
        change colorConjugateEquiv t r ht hr
          ((colorConjugateEquiv t r ht hr).symm (p.1, (coloredPartitionSigmaEquiv t).symm p.2)) = _
        exact (colorConjugateEquiv t r ht hr).apply_symm_apply _
      have hrow0 := rowLen_zero_eq_add_colorConjugateEquiv t r ht hr (E.symm p)
      have hsch := (colorConjugateEquiv_snd_fst t r ht hr (E.symm p)).symm
      rw [himg, card_parts_coloredPartitionSigmaEquiv_symm] at hrow0
      rw [himg, coloredPartitionSigmaEquiv_symm_fst] at hsch
      rw [hrow0, hsch, pow_add, mul_assoc, X_pow_eq,
        ← prod_monomial_one Finset.univ (fun c ↦ eδ (p.2 c))]
      congr 1; rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_pow_eq_pow_sum,
        ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun c _ ↦ by simp [eδ, X_pow_eq, monomial_mul_monomial]
    simp_rw [hterm]; rw [tsum_monomial_prod hfin_ν hfin_pi]
    congr 1
    · exact tsum_congr fun ν ↦ by simp [eν, X_pow_eq]
    · simp_rw [← prod_monomial_one Finset.univ]
      rw [htsum_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      congr 1; exact tsum_congr fun μ ↦ by simp [eδ, X_pow_eq, monomial_mul_monomial]
  rw [hfactor]
  have h1 := hasSum_colLen_le_rowLen_zero_mul_one_sub_pow (R := R) (r - 1)
  have h2 := MvPowerSeries.hasSum_euler_colLen_mul_tprod (R := R)
  calc _ = ((∑' ν : { ν : _root_.YoungDiagram // ν.colLen 0 ≤ r - 1 },
          (X 0 : _root_.MvPowerSeries (Fin 2) R) ^ ν.1.rowLen 0) * (1 - X 0) ^ (r - 1)) *
        ((∑' μ : _root_.YoungDiagram,
          (X 0 : _root_.MvPowerSeries (Fin 2) R) ^ μ.colLen 0 * (X 1) ^ μ.card) *
          ∏' n : ℕ, (1 - (X 1 : _root_.MvPowerSeries (Fin 2) R) ^ (n + 1) * X 0)) ^ t := by
        rw [mul_pow]; ring
    _ = 1 := by rw [h1, h2]; simp

/-- Inverse-unit form of `color_conjugate_identity_1`. -/
theorem color_conjugate_identity_1_invOfUnit {R : Type*} [CommRing R] [TopologicalSpace R]
    [T2Space R] [IsTopologicalRing R] {t r : ℕ} (ht : 1 ≤ t) (hr : 1 ≤ r) :
    (∑' lam : _root_.YoungDiagram,
      (X 0 : _root_.MvPowerSeries (Fin 2) R) ^ lam.rowLen 0 *
        (X 1) ^ YoungDiagram.schmidtWeight t r lam) =
      invOfUnit ((1 - X 0) ^ (r - 1) *
        (∏' n : ℕ, (1 - (X 1 : _root_.MvPowerSeries (Fin 2) R) ^ (n + 1) * X 0)) ^ t) 1 := by
  refine MvPowerSeries.eq_invOfUnit_of_mul_eq_one
    (by rw [← mul_assoc]; exact color_conjugate_identity_1 ht hr) ?_
  rw [map_mul, map_pow, map_pow, MvPowerSeries.constantCoeff_tprod_eq_one (fun n ↦ by simp)]
  simp [map_sub]

/-- Genuine-carrier counterexample witnessing that $\sum_{\mu \in \mathcal{P}} z^{\mu_1}
q^{\ell(\mu)} (qz; q)_\infty \ne 1$ in `MvPowerSeries (Fin 2) ℤ` (at `z^2 q^1`, `μ = (2)`
contributes `1` on the left whereas `μ_1' = 2, |μ| = 1` is empty). -/
theorem colorConjugate_eq8_erratum_counterexample :
    (∑' μ : _root_.YoungDiagram,
      (X 0 : _root_.MvPowerSeries (Fin 2) ℤ) ^ μ.rowLen 0 * (X 1) ^ μ.colLen 0) *
      (∏' n : ℕ, (1 - (X 1 : _root_.MvPowerSeries (Fin 2) ℤ) ^ (n + 1) * X 0)) ≠ 1 := by
  classical
  intro hbad; have hgood := MvPowerSeries.hasSum_euler_colLen_mul_tprod (R := ℤ)
  let S := ∑' μ : _root_.YoungDiagram,
    (X 0 : _root_.MvPowerSeries (Fin 2) ℤ) ^ μ.rowLen 0 * (X 1) ^ μ.colLen 0
  let S' := ∑' μ : _root_.YoungDiagram,
    (X 0 : _root_.MvPowerSeries (Fin 2) ℤ) ^ μ.colLen 0 * (X 1) ^ μ.card
  let P := ∏' n : ℕ, (1 - (X 1 : _root_.MvPowerSeries (Fin 2) ℤ) ^ (n + 1) * X 0)
  have hSS' : S = S' := by
    calc S = S * (S' * P) := by rw [hgood, mul_one]
      _ = S' * (S * P) := by ring
      _ = S' := by rw [hbad, mul_one]
  let d : Fin 2 →₀ ℕ := Finsupp.single 0 2 + Finsupp.single 1 1
  let e : _root_.YoungDiagram → (Fin 2 →₀ ℕ) :=
    fun μ ↦ Finsupp.single 0 (μ.rowLen 0) + Finsupp.single 1 (μ.colLen 0)
  let e' : _root_.YoungDiagram → (Fin 2 →₀ ℕ) :=
    fun μ ↦ Finsupp.single 0 (μ.colLen 0) + Finsupp.single 1 μ.card
  have hfin_e : ∀ m : Fin 2 →₀ ℕ, Finite { μ : _root_.YoungDiagram // e μ = m } := fun m ↦ by
    have := YoungDiagram.finite_colLen_zero_le_and_rowLen_zero_eq (m 1) (m 0)
    exact Finite.of_injective (fun x ↦ (⟨x.1, by
      have h1 := congrArg (fun f : Fin 2 →₀ ℕ ↦ f 1) x.2; simp [e] at h1; omega,
      by simpa [e] using congrArg (fun f : Fin 2 →₀ ℕ ↦ f 0) x.2⟩ :
      { μ : _root_.YoungDiagram // μ.colLen 0 ≤ m 1 ∧ μ.rowLen 0 = m 0 })) (fun _ _ h ↦
      Subtype.ext (congrArg
        (Subtype.val : { μ : _root_.YoungDiagram // μ.colLen 0 ≤ m 1 ∧ μ.rowLen 0 = m 0 } → _) h))
  have hfin_e' := finite_fiber_card_coord (e := e') 1 fun μ ↦ by simp [e']
  let _ : ∀ m, Fintype { μ : _root_.YoungDiagram // e μ = m } := fun _ ↦ Fintype.ofFinite _
  let _ : ∀ m, Fintype { μ : _root_.YoungDiagram // e' μ = m } := fun _ ↦ Fintype.ofFinite _
  have hcS : coeff d S = (Fintype.card { μ : _root_.YoungDiagram // e μ = d } : ℤ) := by
    rw [show S = ∑' μ, monomial (e μ) (1 : ℤ) from
      tsum_congr fun μ ↦ by simp [e, X_pow_eq, monomial_mul_monomial],
      MvPowerSeries.coeff_tsum_monomial_of_finite_fiber hfin_e (fun _ ↦ (1 : ℤ)) d]; simp
  have hcS' : coeff d S' = (Fintype.card { μ : _root_.YoungDiagram // e' μ = d } : ℤ) := by
    rw [show S' = ∑' μ, monomial (e' μ) (1 : ℤ) from
      tsum_congr fun μ ↦ by simp [e', X_pow_eq, monomial_mul_monomial],
      MvPowerSeries.coeff_tsum_monomial_of_finite_fiber hfin_e' (fun _ ↦ (1 : ℤ)) d]; simp
  let μ₀ := _root_.YoungDiagram.ofRowLensFin ![2] (by decide)
  have hμ₀_row : μ₀.rowLen 0 = 2 :=
    _root_.YoungDiagram.rowLen_ofRowLensFin _ _ (⟨0, by decide⟩ : Fin 1)
  have hμ₀_col : μ₀.colLen 0 = 1 := eq_of_forall_lt_iff fun i ↦ by
    rw [← _root_.YoungDiagram.mem_iff_lt_colLen, _root_.YoungDiagram.mem_iff_lt_rowLen]
    by_cases hi : i < 1
    · obtain rfl : i = 0 := by omega
      rw [hμ₀_row]; decide
    · rw [_root_.YoungDiagram.rowLen_ofRowLensFin_eq_zero_of_le _ _ (not_lt.mp hi)]; omega
  have hne : Nonempty { μ : _root_.YoungDiagram // e μ = d } :=
    ⟨⟨μ₀, by ext j; fin_cases j <;> simp [e, d, hμ₀_row, hμ₀_col]⟩⟩
  have hemp : IsEmpty { μ : _root_.YoungDiagram // e' μ = d } := ⟨fun ⟨μ, hμ⟩ ↦ by
    have h0 := congrArg (fun f : Fin 2 →₀ ℕ ↦ f 0) hμ
    have h1 := congrArg (fun f : Fin 2 →₀ ℕ ↦ f 1) hμ; simp [e', d] at h0 h1
    have hcard := Finset.card_le_card (s := ({(0, 0), (1, 0)} : Finset (ℕ × ℕ)))
      (t := μ.cells) fun x hx ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> exact _root_.YoungDiagram.mem_iff_lt_colLen.mpr (by omega)
    have hpair : ({(0, 0), (1, 0)} : Finset (ℕ × ℕ)).card = 2 := by decide
    change _ ≤ μ.card at hcard; omega⟩
  have hpos : 0 < Fintype.card { μ : _root_.YoungDiagram // e μ = d } := @Fintype.card_pos _ _ hne
  have hzero : Fintype.card { μ : _root_.YoungDiagram // e' μ = d } = 0 :=
    @Fintype.card_eq_zero _ _ hemp
  have heq := congrArg (coeff d) hSS'; rw [hcS, hcS', hzero] at heq; omega

private lemma hasSum_euler_colLen_succ_var {R : Type*} [CommRing R] [TopologicalSpace R]
    [T2Space R] [IsTopologicalRing R] (t : ℕ) (c : Fin t) :
    (∑' μ : _root_.YoungDiagram,
      (X (Fin.succ c) : _root_.MvPowerSeries (Fin (t + 1)) R) ^ μ.colLen 0 * (X 0) ^ μ.card) *
      ∏' n : ℕ, (1 - (X 0 : _root_.MvPowerSeries (Fin (t + 1)) R) ^ (n + 1) * X (Fin.succ c)) =
      1 := by
  let f : Fin 2 → Fin (t + 1) := ![Fin.succ c, 0]
  let φ : _root_.MvPowerSeries (Fin 2) R →ₐ[R] _root_.MvPowerSeries (Fin (t + 1)) R :=
    _root_.MvPowerSeries.rename f
  have hcont : Continuous φ := continuous_pi fun x ↦ by
    simp_rw [show ∀ p : _root_.MvPowerSeries (Fin 2) R,
      φ p x = coeff x (_root_.MvPowerSeries.rename f p) from fun _ ↦ rfl,
      _root_.MvPowerSeries.coeff_rename]
    have hsum : ∀ s : Finset (Fin 2 →₀ ℕ),
        Continuous (fun p : _root_.MvPowerSeries (Fin 2) R ↦ ∑ y ∈ s, coeff y p) := fun s ↦ by
      classical induction s using Finset.induction_on with
      | empty => simpa using continuous_const
      | @insert a s ha ih => simp_rw [Finset.sum_insert ha]; exact (continuous_coeff R a).add ih
    exact hsum _
  let e : _root_.YoungDiagram → (Fin 2 →₀ ℕ) := fun μ ↦
    Finsupp.single 0 (μ.colLen 0) + Finsupp.single 1 μ.card
  have hfin := finite_fiber_card_coord (e := e) 1 fun μ ↦ by simp [e]
  have hsumm : Summable (fun μ : _root_.YoungDiagram ↦
      (X 0 : _root_.MvPowerSeries (Fin 2) R) ^ μ.colLen 0 * (X 1) ^ μ.card) :=
    (MvPowerSeries.summable_monomial_of_finite_fiber hfin (fun _ ↦ (1 : R))).congr
      fun μ ↦ by simp [e, X_pow_eq, monomial_mul_monomial]
  have htsum : φ (∑' μ : _root_.YoungDiagram,
      (X 0 : _root_.MvPowerSeries (Fin 2) R) ^ μ.colLen 0 * (X 1) ^ μ.card) =
      ∑' μ : _root_.YoungDiagram,
        (X (Fin.succ c) : _root_.MvPowerSeries (Fin (t + 1)) R) ^ μ.colLen 0 * (X 0) ^ μ.card := by
    rw [← (hsumm.hasSum.map φ hcont).tsum_eq]
    exact tsum_congr fun μ ↦ by simp [φ, f]
  let g : ℕ → _root_.MvPowerSeries (Fin 2) R :=
    fun n ↦ 1 - (X 1 : _root_.MvPowerSeries (Fin 2) R) ^ (n + 1) * X 0
  have hprod := MvPowerSeries.hasProd_of_coeff_eventually_zero (g := g) fun d ↦ ⟨d 1, fun n hn ↦ by
    rw [show g n - 1 = -monomial (Finsupp.single 1 (n + 1) + Finsupp.single 0 1) (1 : R) by
      dsimp [g]; rw [sub_sub_cancel_left, X_pow_eq, X_def, monomial_mul_monomial, one_mul],
      map_neg, coeff_monomial, neg_eq_zero]
    split_ifs with h
    · have h1 := congrArg (fun p : Fin 2 →₀ ℕ ↦ p 1) h; simp at h1; omega
    · rfl⟩
  have htprod : φ (∏' n : ℕ, g n) =
      ∏' n : ℕ, (1 - (X 0 : _root_.MvPowerSeries (Fin (t + 1)) R) ^ (n + 1) * X (Fin.succ c)) := by
    rw [← (hprod.map φ hcont).tprod_eq]
    exact tprod_congr fun n ↦ by simp [g, φ, f]
  have h0 := congrArg φ (MvPowerSeries.hasSum_euler_colLen_mul_tprod (R := R))
  rw [map_mul, map_one, htsum, htprod] at h0; exact h0

/-- **Second color-conjugate generating function identity** (`1 ≤ t`, variable `0` for `q` and
`Fin.succ c` for `z_{c+1}`):
$$\left(\sum_{\lambda \in \mathcal{P}} \left(\prod_{i=1}^t z_i^{c_i(\lambda)}\right)
  q^{\lambda_1 + \lambda_{t+1} + \cdots}\right) \prod_{i=1}^t (qz_i; q)_\infty = 1.$$ -/
theorem color_conjugate_identity_2 {R : Type*} [CommRing R] [TopologicalSpace R]
    [T2Space R] [IsTopologicalRing R] {t : ℕ} (ht : 1 ≤ t) :
    (∑' lam : _root_.YoungDiagram,
      (∏ c : Fin t, (X (Fin.succ c) : _root_.MvPowerSeries (Fin (t + 1)) R) ^
        colorDiffCount t 1 lam c.1) * (X 0) ^ YoungDiagram.schmidtWeight t 1 lam) *
      ∏ c : Fin t, ∏' n : ℕ,
        (1 - (X 0 : _root_.MvPowerSeries (Fin (t + 1)) R) ^ (n + 1) * X (Fin.succ c)) = 1 := by
  let E := (liYeeBlockEquiv t ht).trans (coloredPartitionSigmaEquiv t)
  let ec : Fin t → _root_.YoungDiagram → (Fin (t + 1) →₀ ℕ) :=
    fun c μ ↦ Finsupp.single (Fin.succ c) (μ.colLen 0) + Finsupp.single 0 μ.card
  obtain ⟨_, htsum_pi⟩ := tsum_pi_monomial_prod (R := R) t (fun _ ↦ _root_.YoungDiagram) ec
    fun c ↦ finite_fiber_card_coord (e := ec c) 0 fun μ ↦ by simp [ec]
  have hfactor : (∑' lam : _root_.YoungDiagram,
      (∏ c : Fin t, (X (Fin.succ c) : _root_.MvPowerSeries (Fin (t + 1)) R) ^
        colorDiffCount t 1 lam c.1) * (X 0) ^ YoungDiagram.schmidtWeight t 1 lam) =
      ∏ c : Fin t, ∑' μ : _root_.YoungDiagram,
        (X (Fin.succ c) : _root_.MvPowerSeries (Fin (t + 1)) R) ^ μ.colLen 0 * (X 0) ^ μ.card := by
    rw [← E.symm.tsum_eq]
    have hterm : ∀ δ : Fin t → _root_.YoungDiagram,
        (∏ c : Fin t, (X (Fin.succ c) : _root_.MvPowerSeries (Fin (t + 1)) R) ^
          colorDiffCount t 1 (E.symm δ) c.1) *
          (X 0) ^ YoungDiagram.schmidtWeight t 1 (E.symm δ) =
        ∏ c : Fin t, monomial (ec c (δ c)) (1 : R) := fun δ ↦ by
      have himg : liYeeBlockEquiv t ht (E.symm δ) = (coloredPartitionSigmaEquiv t).symm δ := by
        dsimp [E]; rw [(liYeeBlockEquiv t ht).apply_symm_apply]
      have hsch : YoungDiagram.schmidtWeight t 1 (E.symm δ) = ∑ c : Fin t, (δ c).card := by
        have h1 := (liYeeBlockEquiv_fst t ht (E.symm δ)).symm
        rw [himg, coloredPartitionSigmaEquiv_symm_fst] at h1; exact h1
      have hcd : ∀ c : Fin t, colorDiffCount t 1 (E.symm δ) c.1 = (δ c).colLen 0 := fun c ↦ by
        have h2 : (liYeeBlockEquiv t ht (E.symm δ)).2.parts =
            ((coloredPartitionSigmaEquiv t).symm δ).2.parts :=
          congrArg (fun x : Σ m : ℕ, Combinatorics.ColoredPartition (fun _ ↦ t) m ↦ x.2.parts)
            himg
        rw [← colorCount_liYeeBlockEquiv ht (E.symm δ) c.isLt, ColoredPartition.colorCount_def, h2,
          ← ColoredPartition.colorCount_def, colorCount_coloredPartitionSigmaEquiv_symm]
      simp_rw [hcd]; rw [hsch, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun c _ ↦ by simp [ec, X_pow_eq, monomial_mul_monomial]
    simp_rw [hterm]; rw [htsum_pi]
    exact Finset.prod_congr rfl fun c _ ↦ tsum_congr fun μ ↦ by
      simp [ec, X_pow_eq, monomial_mul_monomial]
  rw [hfactor, ← Finset.prod_mul_distrib]
  exact Finset.prod_eq_one fun c _ ↦ hasSum_euler_colLen_succ_var t c

/-- Inverse-unit form of `color_conjugate_identity_2`. -/
theorem color_conjugate_identity_2_invOfUnit {R : Type*} [CommRing R] [TopologicalSpace R]
    [T2Space R] [IsTopologicalRing R] {t : ℕ} (ht : 1 ≤ t) :
    (∑' lam : _root_.YoungDiagram,
      (∏ c : Fin t, (X (Fin.succ c) : _root_.MvPowerSeries (Fin (t + 1)) R) ^
        colorDiffCount t 1 lam c.1) * (X 0) ^ YoungDiagram.schmidtWeight t 1 lam) =
      invOfUnit (∏ c : Fin t, ∏' n : ℕ,
        (1 - (X 0 : _root_.MvPowerSeries (Fin (t + 1)) R) ^ (n + 1) * X (Fin.succ c))) 1 := by
  refine MvPowerSeries.eq_invOfUnit_of_mul_eq_one (color_conjugate_identity_2 ht) ?_
  rw [map_prod]; exact Finset.prod_eq_one fun c _ ↦
    MvPowerSeries.constantCoeff_tprod_eq_one fun n ↦ by simp

/-- **Theorem (Bridges–Uncu, odd-indexed Schmidt weight)**: specialization at `t = 2, r = 1`. -/
theorem bridges_uncu_1 {R : Type*} [CommRing R] [TopologicalSpace R]
    [T2Space R] [IsTopologicalRing R] :
    (∑' lam : _root_.YoungDiagram,
      (X 0 : _root_.MvPowerSeries (Fin 2) R) ^ lam.rowLen 0 *
        (X 1) ^ YoungDiagram.schmidtWeight 2 1 lam) *
      (∏' n : ℕ, (1 - (X 1 : _root_.MvPowerSeries (Fin 2) R) ^ (n + 1) * X 0)) ^ 2 = 1 := by
  simpa using color_conjugate_identity_1 (R := R) (t := 2) (r := 1) (by decide) (by decide)

/-- Inverse-unit form of `bridges_uncu_1`. -/
theorem bridges_uncu_1_invOfUnit {R : Type*} [CommRing R] [TopologicalSpace R]
    [T2Space R] [IsTopologicalRing R] :
    (∑' lam : _root_.YoungDiagram,
      (X 0 : _root_.MvPowerSeries (Fin 2) R) ^ lam.rowLen 0 *
        (X 1) ^ YoungDiagram.schmidtWeight 2 1 lam) =
      invOfUnit
        ((∏' n : ℕ, (1 - (X 1 : _root_.MvPowerSeries (Fin 2) R) ^ (n + 1) * X 0)) ^ 2) 1 :=
  MvPowerSeries.eq_invOfUnit_of_mul_eq_one bridges_uncu_1 <| by
    rw [map_pow, MvPowerSeries.constantCoeff_tprod_eq_one (fun n ↦ by simp), one_pow]

/-- **Theorem (Bridges–Uncu, even-indexed Schmidt weight)**: specialization at `t = 2, r = 2`. -/
theorem bridges_uncu_2 {R : Type*} [CommRing R] [TopologicalSpace R]
    [T2Space R] [IsTopologicalRing R] :
    (∑' lam : _root_.YoungDiagram,
      (X 0 : _root_.MvPowerSeries (Fin 2) R) ^ lam.rowLen 0 *
        (X 1) ^ YoungDiagram.schmidtWeight 2 2 lam) * (1 - X 0) *
      (∏' n : ℕ, (1 - (X 1 : _root_.MvPowerSeries (Fin 2) R) ^ (n + 1) * X 0)) ^ 2 = 1 := by
  simpa using color_conjugate_identity_1 (R := R) (t := 2) (r := 2) (by decide) (by decide)

/-- Inverse-unit form of `bridges_uncu_2`. -/
theorem bridges_uncu_2_invOfUnit {R : Type*} [CommRing R] [TopologicalSpace R]
    [T2Space R] [IsTopologicalRing R] :
    (∑' lam : _root_.YoungDiagram,
      (X 0 : _root_.MvPowerSeries (Fin 2) R) ^ lam.rowLen 0 *
        (X 1) ^ YoungDiagram.schmidtWeight 2 2 lam) =
      invOfUnit ((1 - X 0) *
        (∏' n : ℕ, (1 - (X 1 : _root_.MvPowerSeries (Fin 2) R) ^ (n + 1) * X 0)) ^ 2) 1 := by
  refine MvPowerSeries.eq_invOfUnit_of_mul_eq_one
    (by rw [← mul_assoc]; exact bridges_uncu_2) ?_
  rw [map_mul, map_pow, MvPowerSeries.constantCoeff_tprod_eq_one (fun n ↦ by simp)]; simp [map_sub]

/-- Concrete non-vacuity witness over `ℤ` (with discrete topology) instantiating
`color_conjugate_identity_1` at `(t, r) = (3, 4)`, `color_conjugate_identity_2` at `t = 3`,
`bridges_uncu_1`, `bridges_uncu_2`, and verifying that the constant coefficient of the
`(t, r) = (3, 4)` generating series is `1`. -/
theorem color_conjugate_series_witness :
    ((∑' lam : _root_.YoungDiagram,
        (X 0 : _root_.MvPowerSeries (Fin 2) ℤ) ^ lam.rowLen 0 *
          (X 1) ^ YoungDiagram.schmidtWeight 3 4 lam) *
      (1 - X 0) ^ (4 - 1) *
      (∏' n : ℕ, (1 - (X 1 : _root_.MvPowerSeries (Fin 2) ℤ) ^ (n + 1) * X 0)) ^ 3 = 1) ∧
    ((∑' lam : _root_.YoungDiagram,
        (∏ c : Fin 3, (X (Fin.succ c) : _root_.MvPowerSeries (Fin 4) ℤ) ^
          colorDiffCount 3 1 lam c.1) * (X 0) ^ YoungDiagram.schmidtWeight 3 1 lam) *
      ∏ c : Fin 3, ∏' n : ℕ,
        (1 - (X 0 : _root_.MvPowerSeries (Fin 4) ℤ) ^ (n + 1) * X (Fin.succ c)) = 1) ∧
    ((∑' lam : _root_.YoungDiagram,
        (X 0 : _root_.MvPowerSeries (Fin 2) ℤ) ^ lam.rowLen 0 *
          (X 1) ^ YoungDiagram.schmidtWeight 2 1 lam) *
      (∏' n : ℕ, (1 - (X 1 : _root_.MvPowerSeries (Fin 2) ℤ) ^ (n + 1) * X 0)) ^ 2 = 1) ∧
    ((∑' lam : _root_.YoungDiagram,
        (X 0 : _root_.MvPowerSeries (Fin 2) ℤ) ^ lam.rowLen 0 *
          (X 1) ^ YoungDiagram.schmidtWeight 2 2 lam) * (1 - X 0) *
      (∏' n : ℕ, (1 - (X 1 : _root_.MvPowerSeries (Fin 2) ℤ) ^ (n + 1) * X 0)) ^ 2 = 1) ∧
    constantCoeff (∑' lam : _root_.YoungDiagram,
      (X 0 : _root_.MvPowerSeries (Fin 2) ℤ) ^ lam.rowLen 0 *
        (X 1) ^ YoungDiagram.schmidtWeight 3 4 lam) = 1 := by
  have h1 := color_conjugate_identity_1 (R := ℤ) (t := 3) (r := 4) (by decide) (by decide)
  have h2 := color_conjugate_identity_2 (R := ℤ) (t := 3) (by decide)
  have hbu1 := bridges_uncu_1 (R := ℤ)
  have hbu2 := bridges_uncu_2 (R := ℤ)
  refine ⟨h1, h2, hbu1, hbu2, ?_⟩
  have hc := congrArg constantCoeff h1
  rw [map_mul, map_mul, map_pow, map_pow,
    MvPowerSeries.constantCoeff_tprod_eq_one (fun n ↦ by simp),
    map_sub, map_one, constantCoeff_X, sub_zero, one_pow, mul_one, mul_one] at hc
  exact hc

end GeneratingFunctionIdentities
end Papers.arxiv_2207_14586
