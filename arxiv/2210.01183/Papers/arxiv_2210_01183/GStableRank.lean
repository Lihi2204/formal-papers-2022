module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mandar Juvekar, Arian Nadjimzadah, "Notions
   of Tensor Rank", arXiv:2210.01183, https://arxiv.org/abs/2210.01183. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.FieldTheory.Perfect
public import Papers.arxiv_2210_01183.WeightedFiltration

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Finset.Sort
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.FieldTheory.Normal.Closure
import Mathlib.FieldTheory.Separable
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.Compact

/-!
# $G$-Stable Rank and Field Descent for Slice Rank of $3$-Tensors

This module proves the field-descent bound
$2\,\mathrm{SR}_{\mathbb{F}}(T) \le 3\,\overline{\mathrm{SR}}(T)$ for every $3$-tensor $T$ over
a perfect field $\mathbb{F}$ (`main.tex:629`, Derksen 2020), which is the key descent ingredient in
the proof of Theorem `thm:sr-gr` ($\mathrm{SR}(T) \le 3\,\mathrm{GR}(T)$).

Building on `Papers.arxiv_2210_01183.WeightedFiltration`:
1. Validity of a triple of weighted filtrations (`IsValidFiltration`), its basis characterization,
   and existence of a valid filtration with $\ell^1$ norm at most $\mathrm{SR}(T)$.
2. Discrete simplex averaging with $(u, \frac{1}{3}+u, \frac{2}{3}-2u)$ yielding
   $2\,\mathrm{SR}(T) \le 3 \sum_s \|F_s\|_1$.
3. Existence (via compactness on finitely many realizable support polytopes) and uniqueness (via
   strict $\ell^2$-convexity at the midpoint) of the lexicographic $(\|\cdot\|_1, \|\cdot\|_2^2)$
   minimizing valid filtration over $\overline{\mathbb{F}}$.
4. Galois descent over any perfect field $\mathbb{F}$ via pivot-graph coordinates for
   $\mathrm{Aut}(\overline{\mathbb{F}}/\mathbb{F})$-invariant subspaces.

## Main definitions

* `Papers.arxiv_2210_01183.IsValidFiltration`: validity of a triple of weighted filtrations for a
  $3$-tensor $T$.
* `Papers.arxiv_2210_01183.IsLexMinFiltration`: lexicographic $(\|\cdot\|_1, \|\cdot\|_2^2)$
  minimality of a valid filtration.

## Main results

* `Papers.arxiv_2210_01183.two_mul_sliceRank_le_three_mul_l1Norm`: discrete simplex averaging
  bound $2\,\mathrm{SR}(T) \le 3 \sum_s \|F_s\|_1$.
* `Papers.arxiv_2210_01183.eq_of_isLexMinFiltration` and
  `Papers.arxiv_2210_01183.exists_isLexMinFiltration`: uniqueness and existence of the optimal
  valid filtration.
* `Papers.arxiv_2210_01183.two_mul_sliceRank_le_three_mul_algClosureSliceRank`:
  $2\,\mathrm{SR}_{\mathbb{F}}(T) \le 3\,\overline{\mathrm{SR}}(T)$ for every $3$-tensor $T$ over
  any perfect field $\mathbb{F}$ (`main.tex:629`).
-/

public section

namespace Papers.arxiv_2210_01183

/-! ### Valid filtrations, uniqueness, existence, and simplex averaging -/

section ValidFiltrations

variable {K : Type*} [Field K] {V : Fin 3 → Type*}
  [∀ i, AddCommGroup (V i)] [∀ i, Module K (V i)] [∀ i, Module.Finite K (V i)]

/-- A triple of weighted filtrations `F` is valid for a $3$-tensor $T$ if $T$ vanishes on
$F_0(t_0) \times F_1(t_1) \times F_2(t_2)$ whenever $t_0 + t_1 + t_2 < 1$. -/
@[expose] def IsValidFiltration (T : MultilinearMap (RingHom.id K) V K)
    (F : ∀ s : Fin 3, WeightedFiltration K (V s)) : Prop :=
  ∀ t : Fin 3 → ℝ, t 0 + t 1 + t 2 < 1 →
    ∀ x : ∀ s : Fin 3, V s, (∀ s, x s ∈ (F s).sub (t s)) → T x = 0

omit [∀ i, Module.Finite K (V i)] in
private lemma multilinear_expand_basis_three (T : MultilinearMap (RingHom.id K) V K)
    (b : ∀ s : Fin 3, Module.Basis (Fin (Module.finrank K (V s))) K (V s))
    (x : ∀ s : Fin 3, V s) :
    T x = ∑ i₀ : Fin (Module.finrank K (V 0)),
      ∑ i₁ : Fin (Module.finrank K (V 1)), ∑ i₂ : Fin (Module.finrank K (V 2)),
      (b 0).repr (x 0) i₀ * (b 1).repr (x 1) i₁ * (b 2).repr (x 2) i₂ *
        T (fun s ↦ match s with | 0 => b 0 i₀ | 1 => b 1 i₁ | 2 => b 2 i₂) := by
  classical
  have hx_eq (s : Fin 3) : x s = ∑ i : Fin (Module.finrank K (V s)),
      (b s).repr (x s) i • b s i := ((b s).sum_repr (x s)).symm
  have h0 : x = Function.update x 0 (∑ i₀, (b 0).repr (x 0) i₀ • b 0 i₀) := by
    funext s; by_cases hs : s = 0
    · subst hs; simp [← hx_eq 0]
    · simp [hs]
  conv_lhs => rw [h0]
  rw [T.map_update_sum]
  refine Finset.sum_congr rfl fun i₀ _ ↦ ?_
  rw [T.map_update_smul, RingHom.id_apply, smul_eq_mul]
  let y1 := Function.update x 0 (b 0 i₀)
  have hy1 : y1 1 = x 1 := by simp [y1]
  have h1 : y1 = Function.update y1 1 (∑ i₁, (b 1).repr (x 1) i₁ • b 1 i₁) := by
    funext s; by_cases hs : s = 1
    · subst hs; simp [hy1, ← hx_eq 1]
    · simp [hs]
  change (b 0).repr (x 0) i₀ * T y1 = _
  conv_lhs => rw [h1]
  rw [T.map_update_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i₁ _ ↦ ?_
  rw [T.map_update_smul, RingHom.id_apply, smul_eq_mul]
  let y2 := Function.update y1 1 (b 1 i₁)
  have hy2 : y2 2 = x 2 := by simp [y2, y1]
  have h2 : y2 = Function.update y2 2 (∑ i₂, (b 2).repr (x 2) i₂ • b 2 i₂) := by
    funext s; by_cases hs : s = 2
    · subst hs; simp [hy2, ← hx_eq 2]
    · simp [hs]
  change (b 0).repr (x 0) i₀ * ((b 1).repr (x 1) i₁ * T y2) = _
  conv_lhs => rw [h2]
  rw [T.map_update_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i₂ _ ↦ ?_
  rw [T.map_update_smul, RingHom.id_apply, smul_eq_mul]
  have harg : Function.update y2 2 (b 2 i₂) =
      (fun s : Fin 3 ↦ (match s with | 0 => b 0 i₀ | 1 => b 1 i₁ | 2 => b 2 i₂ : V s)) := by
    funext s; fin_cases s <;> simp [y2, y1]
  rw [harg]; ring

/-- Basis characterization of `IsValidFiltration`. -/
theorem isValidFiltration_iff_adapted (T : MultilinearMap (RingHom.id K) V K)
    {F : ∀ s : Fin 3, WeightedFiltration K (V s)}
    {b : ∀ s : Fin 3, Module.Basis (Fin (Module.finrank K (V s))) K (V s)}
    {w : ∀ s : Fin 3, Fin (Module.finrank K (V s)) → ℝ}
    (had : ∀ s, IsAdaptedBasis (F s) (b s) (w s)) :
    IsValidFiltration T F ↔
      ∀ (i₀ : Fin (Module.finrank K (V 0))) (i₁ : Fin (Module.finrank K (V 1)))
        (i₂ : Fin (Module.finrank K (V 2))),
        T (fun s ↦ match s with | 0 => b 0 i₀ | 1 => b 1 i₁ | 2 => b 2 i₂) ≠ 0 →
        1 ≤ w 0 i₀ + w 1 i₁ + w 2 i₂ := by
  classical
  constructor
  · intro hval i₀ i₁ i₂ hne
    by_contra hlt
    push Not at hlt
    apply hne
    refine hval (fun s ↦ match s with | 0 => w 0 i₀ | 1 => w 1 i₁ | 2 => w 2 i₂) hlt _ fun s ↦ ?_
    fin_cases s <;>
      · rw [(had _).2]
        exact Submodule.subset_span ⟨_, le_rfl, rfl⟩
  · intro hbasis t ht x hx
    have hcoeff (s : Fin 3) (i : Fin (Module.finrank K (V s))) (hw : t s < w s i) :
        (b s).repr (x s) i = 0 := by
      have hmem := hx s
      rw [(had s).2 (t s)] at hmem
      refine Submodule.span_induction (p := fun v _ ↦ (b s).repr v i = 0) ?_ ?_ ?_ ?_ hmem
      · rintro _ ⟨j, hj, rfl⟩
        rw [Module.Basis.repr_self, Finsupp.single_apply]
        have hne : j ≠ i := fun h ↦ by subst h; linarith
        simp [hne]
      · simp
      · intro u v _ _ hu hv; simp [hu, hv]
      · intro c u _ hu; simp [hu]
    rw [multilinear_expand_basis_three T b x]
    refine Finset.sum_eq_zero fun i₀ _ ↦ Finset.sum_eq_zero fun i₁ _ ↦
      Finset.sum_eq_zero fun i₂ _ ↦ ?_
    by_cases h0 : t 0 < w 0 i₀
    · rw [hcoeff 0 i₀ h0]; simp
    · by_cases h1 : t 1 < w 1 i₁
      · rw [hcoeff 1 i₁ h1]; simp
      · by_cases h2 : t 2 < w 2 i₂
        · rw [hcoeff 2 i₂ h2]; simp
        · push Not at h0 h1 h2
          have hT0 :
              T (fun s ↦ match s with | 0 => b 0 i₀ | 1 => b 1 i₁ | 2 => b 2 i₂) = 0 := by
            by_contra hne
            have hge := hbasis i₀ i₁ i₂ hne
            linarith
          rw [hT0, mul_zero]

/-- Existence of a valid filtration whose total $\ell^1$ norm is at most $\mathrm{SR}(T)$. -/
theorem exists_valid_filtration_l1_le_sliceRank (T : MultilinearMap (RingHom.id K) V K) :
    ∃ F : ∀ s : Fin 3, WeightedFiltration K (V s),
      IsValidFiltration T F ∧ (∑ s : Fin 3, (F s).l1Norm) ≤ (sliceRank T : ℝ) := by
  classical
  obtain ⟨U, hcodim, hvan⟩ :=
    (sliceRank_le_iff_exists_vanishing_subspaces T (sliceRank T)).mp le_rfl
  choose C hcompl using fun s : Fin 3 ↦ Submodule.exists_isCompl (U s)
  have hF_ex (s : Fin 3) : ∃ F : WeightedFiltration K (V s),
      (∀ t : ℝ, t < 0 → F.sub t = ⊥) ∧ (∀ t : ℝ, 0 ≤ t → t < 1 → F.sub t = U s) ∧
      F.l1Norm = ((Module.finrank K (V s) - Module.finrank K (U s) : ℕ) : ℝ) := by
    let dU := Module.finrank K (U s)
    let dC := Module.finrank K (C s)
    let bU : Module.Basis (Fin dU) K (U s) := Module.finBasis K (U s)
    let bC : Module.Basis (Fin dC) K (C s) := Module.finBasis K (C s)
    have hsum_d : dU + dC = Module.finrank K (V s) :=
      Submodule.finrank_add_eq_of_isCompl (hcompl s)
    let bsum : Module.Basis (Fin dU ⊕ Fin dC) K (V s) :=
      (bU.prod bC).map (Submodule.prodEquivOfIsCompl (U s) (C s) (hcompl s))
    let eqv : (Fin dU ⊕ Fin dC) ≃ Fin (Module.finrank K (V s)) :=
      finSumFinEquiv.trans (finCongr hsum_d)
    let b := bsum.reindex eqv
    let w : Fin (Module.finrank K (V s)) → ℝ := fun i ↦
      match eqv.symm i with | Sum.inl _ => 0 | Sum.inr _ => 1
    have hw : ∀ i, w i ∈ Set.Icc (0 : ℝ) 1 := fun i ↦ by
      dsimp only [w]; cases eqv.symm i <;> simp
    let F := filtrationOfBasis b w hw
    have had : IsAdaptedBasis F b w := isAdaptedBasis_filtrationOfBasis b w hw
    refine ⟨F, fun t ht ↦ F.sub_eq_bot_of_lt_zero ht, fun t ht0 ht1 ↦ ?_, ?_⟩
    · rw [filtrationOfBasis_sub]
      have hset :
          {v : V s | ∃ i, w i ≤ t ∧ b i = v} = Set.range (fun j : Fin dU ↦ (bU j : V s)) := by
        ext v; constructor
        · rintro ⟨i, hi, rfl⟩
          dsimp only [w] at hi
          cases hq : eqv.symm i with
          | inl j =>
            refine ⟨j, ?_⟩
            simp [b, bsum, hq]
          | inr j => rw [hq] at hi; linarith
        · rintro ⟨j, rfl⟩
          refine ⟨eqv (Sum.inl j), ?_, ?_⟩
          · simp [w, ht0]
          · simp [b, bsum]
      rw [hset]
      have hrange : Set.range (fun j : Fin dU ↦ (bU j : V s)) =
          (U s).subtype '' Set.range bU := by
        ext v; simp
      rw [hrange, ← Submodule.map_span, bU.span_eq, Submodule.map_top, Submodule.range_subtype]
    · rw [F.l1Norm_eq_sum had]
      calc ∑ i : Fin (Module.finrank K (V s)), w i
          = ∑ q : Fin dU ⊕ Fin dC, match q with | Sum.inl _ => (0 : ℝ) | Sum.inr _ => 1 := by
            rw [← eqv.sum_comp]
            refine Finset.sum_congr rfl fun q _ ↦ by simp [w]
        _ = (dC : ℝ) := by simp [Fintype.sum_sum_type]
        _ = ((Module.finrank K (V s) - Module.finrank K (U s) : ℕ) : ℝ) := by
            congr 1; omega
  choose F hFbot hFU hFl1 using hF_ex
  refine ⟨F, fun t ht x hx ↦ ?_, ?_⟩
  · by_cases h0 : t 0 < 0
    · have : x 0 = 0 := by have h := hx 0; rwa [hFbot 0 (t 0) h0, Submodule.mem_bot] at h
      exact T.map_coord_zero 0 this
    · by_cases h1 : t 1 < 0
      · have : x 1 = 0 := by have h := hx 1; rwa [hFbot 1 (t 1) h1, Submodule.mem_bot] at h
        exact T.map_coord_zero 1 this
      · by_cases h2 : t 2 < 0
        · have : x 2 = 0 := by have h := hx 2; rwa [hFbot 2 (t 2) h2, Submodule.mem_bot] at h
          exact T.map_coord_zero 2 this
        · push Not at h0 h1 h2
          exact hvan x fun s ↦ by
            fin_cases s
            · change x 0 ∈ U 0; rw [← hFU 0 (t 0) h0 (by linarith)]; exact hx 0
            · change x 1 ∈ U 1; rw [← hFU 1 (t 1) h1 (by linarith)]; exact hx 1
            · change x 2 ∈ U 2; rw [← hFU 2 (t 2) h2 (by linarith)]; exact hx 2
  · simp_rw [hFl1]
    exact_mod_cast hcodim

private lemma card_le_simplex_triple {M : ℕ} (hM : 1 ≤ M) {w : ℝ} (hw0 : 0 ≤ w) (_hw1 : w ≤ 1) :
    (((Finset.univ.filter fun m : Fin M ↦ ((m.val + 1 : ℕ) : ℝ) / (3 * M : ℝ) ≤ w).card +
      (Finset.univ.filter fun m : Fin M ↦
        (1 : ℝ) / 3 + ((m.val + 1 : ℕ) : ℝ) / (3 * M : ℝ) ≤ w).card +
      (Finset.univ.filter fun m : Fin M ↦
        (2 : ℝ) / 3 - 2 * (((m.val + 1 : ℕ) : ℝ) / (3 * M : ℝ)) ≤ w).card : ℕ) : ℝ) ≤
    (9 : ℝ) / 2 * (M : ℝ) * w + 1 := by
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hcard1 (c : ℝ) (hc : 0 ≤ c) :
      ((Finset.univ.filter fun m : Fin M ↦ ((m.val + 1 : ℕ) : ℝ) ≤ c).card : ℝ) ≤ c := by
    let k := Nat.floor c
    have hsub : (Finset.univ.filter fun m : Fin M ↦ ((m.val + 1 : ℕ) : ℝ) ≤ c).card ≤ k := by
      let S := Finset.univ.filter fun m : Fin M ↦ ((m.val + 1 : ℕ) : ℝ) ≤ c
      have himg : S.image (fun m : Fin M ↦ m.val) ⊆ Finset.range k := by
        intro x hx
        obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hx
        rw [Finset.mem_range]
        have hle : ((m.val + 1 : ℕ) : ℝ) ≤ c := (Finset.mem_filter.mp hm).2
        have : m.val + 1 ≤ k := Nat.le_floor hle
        omega
      calc S.card = (S.image fun m : Fin M ↦ m.val).card :=
            (Finset.card_image_of_injective _ Fin.val_injective).symm
        _ ≤ (Finset.range k).card := Finset.card_le_card himg
        _ = k := Finset.card_range k
    exact (Nat.cast_le.mpr hsub).trans (Nat.floor_le hc)
  have hcard2 (c : ℝ) (hc : 0 ≤ c) :
      ((Finset.univ.filter fun m : Fin M ↦ (M : ℝ) - c ≤ ((m.val + 1 : ℕ) : ℝ)).card : ℝ) ≤
        c + 1 := by
    let k := Nat.floor c
    have hsub : (Finset.univ.filter fun m : Fin M ↦
        (M : ℝ) - c ≤ ((m.val + 1 : ℕ) : ℝ)).card ≤ k + 1 := by
      let S := Finset.univ.filter fun m : Fin M ↦ (M : ℝ) - c ≤ ((m.val + 1 : ℕ) : ℝ)
      have himg : S.image (fun m : Fin M ↦ M - 1 - m.val) ⊆ Finset.range (k + 1) := by
        intro x hx
        obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hx
        rw [Finset.mem_range]
        have hge : (M : ℝ) - c ≤ ((m.val + 1 : ℕ) : ℝ) := (Finset.mem_filter.mp hm).2
        have hle : ((M - 1 - m.val : ℕ) : ℝ) ≤ c := by
          have hm1 : m.val + 1 ≤ M := m.isLt
          have hcast : ((M - 1 - m.val : ℕ) : ℝ) = (M : ℝ) - ((m.val + 1 : ℕ) : ℝ) := by
            have : (M - 1 - m.val) + (m.val + 1) = M := by omega
            have h' : ((M - 1 - m.val : ℕ) : ℝ) + ((m.val + 1 : ℕ) : ℝ) = (M : ℝ) := by
              exact_mod_cast this
            linarith
          linarith
        have : M - 1 - m.val ≤ k := Nat.le_floor hle
        omega
      have hinj : Set.InjOn (fun m : Fin M ↦ M - 1 - m.val) S := by
        intro a _ b _ hab
        dsimp only at hab
        exact Fin.ext (by have := a.isLt; have := b.isLt; omega)
      calc S.card = (S.image fun m : Fin M ↦ M - 1 - m.val).card :=
            (Finset.card_image_of_injOn hinj).symm
        _ ≤ (Finset.range (k + 1)).card := Finset.card_le_card himg
        _ = k + 1 := Finset.card_range (k + 1)
    calc ((Finset.univ.filter fun m : Fin M ↦ (M : ℝ) - c ≤ ((m.val + 1 : ℕ) : ℝ)).card : ℝ)
        ≤ ((k + 1 : ℕ) : ℝ) := Nat.cast_le.mpr hsub
      _ = (k : ℝ) + 1 := by push_cast; rfl
      _ ≤ c + 1 := by linarith [Nat.floor_le hc]
  have hA_eq : (Finset.univ.filter fun m : Fin M ↦ ((m.val + 1 : ℕ) : ℝ) / (3 * M : ℝ) ≤ w) =
      Finset.univ.filter fun m : Fin M ↦ ((m.val + 1 : ℕ) : ℝ) ≤ 3 * M * w := by
    ext m; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [div_le_iff₀ (by positivity)]; ring_nf
  have hB_eq : (Finset.univ.filter fun m : Fin M ↦
        (1 : ℝ) / 3 + ((m.val + 1 : ℕ) : ℝ) / (3 * M : ℝ) ≤ w) =
      Finset.univ.filter fun m : Fin M ↦ ((m.val + 1 : ℕ) : ℝ) ≤ 3 * M * w - M := by
    ext m; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor <;> intro h
    · have := mul_le_mul_of_nonneg_right h (by positivity : (0 : ℝ) ≤ 3 * M)
      field_simp [hMpos.ne'] at this; linarith
    · have h1 : (M : ℝ) + ((m.val + 1 : ℕ) : ℝ) ≤ 3 * (M : ℝ) * w := by linarith
      have h2 := div_le_div_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ 3 * M)
      have h3 : ((M : ℝ) + ((m.val + 1 : ℕ) : ℝ)) / (3 * M) =
          (1 : ℝ) / 3 + ((m.val + 1 : ℕ) : ℝ) / (3 * M) := by field_simp [hMpos.ne']
      have h4 : (3 * (M : ℝ) * w) / (3 * M) = w := by field_simp [hMpos.ne']
      linarith
  have hC_eq : (Finset.univ.filter fun m : Fin M ↦
        (2 : ℝ) / 3 - 2 * (((m.val + 1 : ℕ) : ℝ) / (3 * M : ℝ)) ≤ w) =
      Finset.univ.filter fun m : Fin M ↦ (M : ℝ) - 3 / 2 * M * w ≤ ((m.val + 1 : ℕ) : ℝ) := by
    ext m; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor <;> intro h
    · have := mul_le_mul_of_nonneg_right h (by positivity : (0 : ℝ) ≤ 3 * M)
      field_simp [hMpos.ne'] at this; linarith
    · have h1 : (2 : ℝ) * (M : ℝ) - 2 * ((m.val + 1 : ℕ) : ℝ) ≤ 3 * (M : ℝ) * w := by linarith
      have h2 := div_le_div_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ 3 * M)
      have h3 : (2 * (M : ℝ) - 2 * ((m.val + 1 : ℕ) : ℝ)) / (3 * M) =
          (2 : ℝ) / 3 - 2 * (((m.val + 1 : ℕ) : ℝ) / (3 * M)) := by field_simp [hMpos.ne']
      have h4 : (3 * (M : ℝ) * w) / (3 * M) = w := by field_simp [hMpos.ne']
      linarith
  have htriv (P : Fin M → Prop) [DecidablePred P] :
      ((Finset.univ.filter P).card : ℝ) ≤ (M : ℝ) := by
    have : (Finset.univ.filter P).card ≤ M :=
      (Finset.card_filter_le _ _).trans (by simp)
    exact_mod_cast this
  rw [hA_eq, hB_eq, hC_eq, Nat.cast_add, Nat.cast_add]
  by_cases hw_13 : w ≤ 1 / 3
  · have hB0 :
        (Finset.univ.filter fun m : Fin M ↦ ((m.val + 1 : ℕ) : ℝ) ≤ 3 * M * w - M) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro m hm
      have hle := (Finset.mem_filter.mp hm).2
      have h1 : (1 : ℝ) ≤ ((m.val + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m.val
      have h2 : 3 * (M : ℝ) * w - M ≤ 0 := by nlinarith
      linarith
    have hA_le := hcard1 (3 * M * w) (by positivity)
    have hC_le := hcard2 (3 / 2 * M * w) (by positivity)
    rw [hB0, Finset.card_empty, Nat.cast_zero]
    linarith
  · push Not at hw_13
    by_cases hw_23 : w ≤ 2 / 3
    · have hA_le := htriv fun m : Fin M ↦ ((m.val + 1 : ℕ) : ℝ) ≤ 3 * M * w
      have hB_le := hcard1 (3 * M * w - M) (by nlinarith)
      have hC_le := hcard2 (3 / 2 * M * w) (by positivity)
      linarith
    · push Not at hw_23
      have hA_le := htriv fun m : Fin M ↦ ((m.val + 1 : ℕ) : ℝ) ≤ 3 * M * w
      have hB_le := htriv fun m : Fin M ↦ ((m.val + 1 : ℕ) : ℝ) ≤ 3 * M * w - M
      have hC_le := htriv fun m : Fin M ↦ (M : ℝ) - 3 / 2 * M * w ≤ ((m.val + 1 : ℕ) : ℝ)
      nlinarith

/-- **Simplex averaging bound**: for any valid filtration `F` of a $3$-tensor $T$,
$2\,\mathrm{SR}(T) \le 3 \sum_{s=0}^2 \|F_s\|_1$. -/
theorem two_mul_sliceRank_le_three_mul_l1Norm (T : MultilinearMap (RingHom.id K) V K)
    {F : ∀ s : Fin 3, WeightedFiltration K (V s)} (hval : IsValidFiltration T F) :
    2 * (sliceRank T : ℝ) ≤ 3 * ∑ s : Fin 3, (F s).l1Norm := by
  classical
  choose b w had using fun s : Fin 3 ↦ (F s).exists_adapted
  have had' : ∀ s, IsAdaptedBasis (F s) (b s) (w s) := had
  have hbasis := (isValidFiltration_iff_adapted T had').mp hval
  have hsr_le (t : Fin 3 → ℝ) (ht : t 0 + t 1 + t 2 ≤ 1) :
      sliceRank T ≤ ∑ s : Fin 3, (Finset.univ.filter fun i ↦ t s ≤ w s i).card := by
    let U (s : Fin 3) : Submodule K (V s) :=
      Submodule.span K {v | ∃ i, w s i < t s ∧ b s i = v}
    have hdimU (s : Fin 3) :
        Module.finrank K (U s) = (Finset.univ.filter fun i ↦ w s i < t s).card := by
      let S := {i : Fin (Module.finrank K (V s)) // w s i < t s}
      have hset :
          {v : V s | ∃ i, w s i < t s ∧ b s i = v} = Set.range (fun i : S ↦ b s i.1) := by
        ext v; constructor
        · rintro ⟨i, hi, rfl⟩; exact ⟨⟨i, hi⟩, rfl⟩
        · rintro ⟨⟨i, hi⟩, rfl⟩; exact ⟨i, hi, rfl⟩
      rw [show U s = Submodule.span K (Set.range fun i : S ↦ b s i.1) by simp [U, hset]]
      have hli : LinearIndependent K (fun i : S ↦ b s i.1) :=
        (b s).linearIndependent.comp Subtype.val Subtype.val_injective
      rw [finrank_span_eq_card hli, Fintype.card_subtype]
    have hcodim (s : Fin 3) :
        Module.finrank K (V s) - Module.finrank K (U s) =
          (Finset.univ.filter fun i ↦ t s ≤ w s i).card := by
      rw [hdimU s]
      have hcompl : (Finset.univ.filter fun i ↦ w s i < t s).card +
          (Finset.univ.filter fun i ↦ t s ≤ w s i).card = Module.finrank K (V s) := by
        rw [← Finset.card_union_of_disjoint]
        · have hu : (Finset.univ.filter fun i ↦ w s i < t s) ∪
              (Finset.univ.filter fun i ↦ t s ≤ w s i) = Finset.univ := by
            ext i; simp [lt_or_ge]
          rw [hu, Finset.card_univ, Fintype.card_fin]
        · rw [Finset.disjoint_left]
          intro i h1 h2
          linarith [(Finset.mem_filter.mp h1).2, (Finset.mem_filter.mp h2).2]
      omega
    rw [sliceRank_le_iff_exists_vanishing_subspaces]
    refine ⟨U, by simp_rw [hcodim]; exact le_rfl, fun x hx ↦ ?_⟩
    have hcoeff (s : Fin 3) (i : Fin (Module.finrank K (V s))) (hw : t s ≤ w s i) :
        (b s).repr (x s) i = 0 := by
      refine Submodule.span_induction (p := fun v _ ↦ (b s).repr v i = 0) ?_ ?_ ?_ ?_ (hx s)
      · rintro _ ⟨j, hj, rfl⟩
        rw [Module.Basis.repr_self, Finsupp.single_apply]
        have hne : j ≠ i := fun h ↦ by subst h; linarith
        simp [hne]
      · simp
      · intro u v _ _ hu hv; simp [hu, hv]
      · intro c u _ hu; simp [hu]
    rw [multilinear_expand_basis_three T b x]
    refine Finset.sum_eq_zero fun i₀ _ ↦ Finset.sum_eq_zero fun i₁ _ ↦
      Finset.sum_eq_zero fun i₂ _ ↦ ?_
    by_cases h0 : t 0 ≤ w 0 i₀
    · rw [hcoeff 0 i₀ h0]; simp
    · by_cases h1 : t 1 ≤ w 1 i₁
      · rw [hcoeff 1 i₁ h1]; simp
      · by_cases h2 : t 2 ≤ w 2 i₂
        · rw [hcoeff 2 i₂ h2]; simp
        · push Not at h0 h1 h2
          have hT0 :
              T (fun s ↦ match s with | 0 => b 0 i₀ | 1 => b 1 i₁ | 2 => b 2 i₂) = 0 := by
            by_contra hne
            have hge := hbasis i₀ i₁ i₂ hne
            linarith
          rw [hT0, mul_zero]
  have hM_bound (M : ℕ) (hM : 1 ≤ M) :
      3 * (M : ℝ) * (sliceRank T : ℝ) ≤
        9 / 2 * (M : ℝ) * (∑ s : Fin 3, (F s).l1Norm) +
          ((∑ s : Fin 3, Module.finrank K (V s) : ℕ) : ℝ) := by
    let u (m : Fin M) : ℝ := ((m.val + 1 : ℕ) : ℝ) / (3 * M : ℝ)
    let fA (m : Fin M) : ℝ := u m
    let fB (m : Fin M) : ℝ := 1 / 3 + u m
    let fC (m : Fin M) : ℝ := 2 / 3 - 2 * u m
    have hsum1 (m : Fin M) : fA m + fB m + fC m ≤ 1 := by dsimp [fA, fB, fC]; linarith
    have hsum2 (m : Fin M) : fB m + fC m + fA m ≤ 1 := by dsimp [fA, fB, fC]; linarith
    have hsum3 (m : Fin M) : fC m + fA m + fB m ≤ 1 := by dsimp [fA, fB, fC]; linarith
    have h3m (m : Fin M) : 3 * sliceRank T ≤
        ∑ s : Fin 3,
          ((Finset.univ.filter fun i ↦ fA m ≤ w s i).card +
           (Finset.univ.filter fun i ↦ fB m ≤ w s i).card +
           (Finset.univ.filter fun i ↦ fC m ≤ w s i).card) := by
      have c1 := hsr_le ![fA m, fB m, fC m] (hsum1 m)
      have c2 := hsr_le ![fB m, fC m, fA m] (hsum2 m)
      have c3 := hsr_le ![fC m, fA m, fB m] (hsum3 m)
      have h0 (a b c : ℝ) : ![a, b, c] 0 = a := rfl
      have h1 (a b c : ℝ) : ![a, b, c] 1 = b := rfl
      have h2 (a b c : ℝ) : ![a, b, c] 2 = c := rfl
      simp only [Fin.sum_univ_three, h0, h1, h2] at c1 c2 c3 ⊢
      omega
    have htot_nat : 3 * M * sliceRank T ≤
        ∑ s : Fin 3, ∑ i : Fin (Module.finrank K (V s)),
          ((Finset.univ.filter fun m : Fin M ↦ fA m ≤ w s i).card +
           (Finset.univ.filter fun m : Fin M ↦ fB m ≤ w s i).card +
           (Finset.univ.filter fun m : Fin M ↦ fC m ≤ w s i).card) := by
      calc 3 * M * sliceRank T
          = ∑ _m : Fin M, 3 * sliceRank T := by simp; ring
        _ ≤ ∑ m : Fin M, ∑ s : Fin 3,
              ((Finset.univ.filter fun i ↦ fA m ≤ w s i).card +
               (Finset.univ.filter fun i ↦ fB m ≤ w s i).card +
               (Finset.univ.filter fun i ↦ fC m ≤ w s i).card) :=
            Finset.sum_le_sum fun m _ ↦ h3m m
        _ = ∑ s : Fin 3, ∑ m : Fin M,
              ((Finset.univ.filter fun i ↦ fA m ≤ w s i).card +
               (Finset.univ.filter fun i ↦ fB m ≤ w s i).card +
               (Finset.univ.filter fun i ↦ fC m ≤ w s i).card) := Finset.sum_comm
        _ = ∑ s : Fin 3, ∑ i : Fin (Module.finrank K (V s)),
              ((Finset.univ.filter fun m : Fin M ↦ fA m ≤ w s i).card +
               (Finset.univ.filter fun m : Fin M ↦ fB m ≤ w s i).card +
               (Finset.univ.filter fun m : Fin M ↦ fC m ≤ w s i).card) := by
            refine Finset.sum_congr rfl fun s _ ↦ ?_
            simp only [Finset.sum_add_distrib, Finset.card_filter]
            congr 1
            · congr 1
              · exact Finset.sum_comm
              · exact Finset.sum_comm
            · exact Finset.sum_comm
    have htot_real : 3 * (M : ℝ) * (sliceRank T : ℝ) ≤
        ∑ s : Fin 3, ∑ i : Fin (Module.finrank K (V s)),
          (((Finset.univ.filter fun m : Fin M ↦ fA m ≤ w s i).card +
            (Finset.univ.filter fun m : Fin M ↦ fB m ≤ w s i).card +
            (Finset.univ.filter fun m : Fin M ↦ fC m ≤ w s i).card : ℕ) : ℝ) := by
      exact_mod_cast htot_nat
    calc 3 * (M : ℝ) * (sliceRank T : ℝ)
        ≤ ∑ s : Fin 3, ∑ i : Fin (Module.finrank K (V s)),
            (9 / 2 * (M : ℝ) * w s i + 1) :=
          htot_real.trans (Finset.sum_le_sum fun s _ ↦ Finset.sum_le_sum fun i _ ↦
            card_le_simplex_triple hM ((had' s).1 i).1 ((had' s).1 i).2)
      _ = 9 / 2 * (M : ℝ) * (∑ s : Fin 3, ∑ i : Fin (Module.finrank K (V s)), w s i) +
            ((∑ s : Fin 3, Module.finrank K (V s) : ℕ) : ℝ) := by
          simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_sum]
      _ = 9 / 2 * (M : ℝ) * (∑ s : Fin 3, (F s).l1Norm) +
            ((∑ s : Fin 3, Module.finrank K (V s) : ℕ) : ℝ) := by
          simp_rw [(F _).l1Norm_eq_sum (had' _)]
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  let D : ℕ := ∑ s : Fin 3, Module.finrank K (V s)
  let M : ℕ := max 1 (⌈(2 * (D : ℝ)) / (3 * ε)⌉₊ + 1)
  have hM1 : 1 ≤ M := le_max_left _ _
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM1
  have hMgt : (2 * (D : ℝ)) / (3 * ε) < (M : ℝ) := by
    have h1 : (2 * (D : ℝ)) / (3 * ε) < ((⌈(2 * (D : ℝ)) / (3 * ε)⌉₊ + 1 : ℕ) : ℝ) := by
      rw [Nat.cast_add, Nat.cast_one]; exact (Nat.le_ceil _).trans_lt (lt_add_one _)
    have hmax : ⌈(2 * (D : ℝ)) / (3 * ε)⌉₊ + 1 ≤ M := le_max_right 1 _
    exact h1.trans_le (Nat.cast_le.mpr hmax)
  have hD_le : 2 * (D : ℝ) ≤ 3 * (M : ℝ) * ε := by
    have := (div_lt_iff₀ (by positivity : (0 : ℝ) < 3 * ε)).mp hMgt
    linarith
  have hMb := hM_bound M hM1
  have hmul : 3 * (M : ℝ) * (2 * (sliceRank T : ℝ)) ≤
      3 * (M : ℝ) * (3 * (∑ s : Fin 3, (F s).l1Norm) + ε) := by
    dsimp only [D] at hD_le
    linarith
  exact le_of_mul_le_mul_left hmul (by positivity)

/-- A valid filtration `F` is a lexicographic $(\|\cdot\|_1, \|\cdot\|_2^2)$-minimizer for `T`. -/
def IsLexMinFiltration (T : MultilinearMap (RingHom.id K) V K)
    (F : ∀ s : Fin 3, WeightedFiltration K (V s)) : Prop :=
  IsValidFiltration T F ∧
  (∀ F' : ∀ s : Fin 3, WeightedFiltration K (V s), IsValidFiltration T F' →
    ∑ s : Fin 3, (F s).l1Norm ≤ ∑ s : Fin 3, (F' s).l1Norm) ∧
  (∀ F' : ∀ s : Fin 3, WeightedFiltration K (V s), IsValidFiltration T F' →
    ∑ s : Fin 3, (F' s).l1Norm = ∑ s : Fin 3, (F s).l1Norm →
    ∑ s : Fin 3, (F s).l2NormSq ≤ ∑ s : Fin 3, (F' s).l2NormSq)

/-- **Uniqueness of the optimal valid filtration**: strict $\ell^2$-convexity at the midpoint
using a common adapted basis forces any two lexicographic minimizers to coincide. -/
theorem eq_of_isLexMinFiltration (T : MultilinearMap (RingHom.id K) V K)
    {F F' : ∀ s : Fin 3, WeightedFiltration K (V s)}
    (hF : IsLexMinFiltration T F) (hF' : IsLexMinFiltration T F') :
    F = F' := by
  choose b w w' had had' using fun s : Fin 3 ↦ exists_common_adapted_basis (F s) (F' s)
  let m (s : Fin 3) (i : Fin (Module.finrank K (V s))) : ℝ := (w s i + w' s i) / 2
  have hm_Icc (s : Fin 3) (i : Fin (Module.finrank K (V s))) : m s i ∈ Set.Icc (0 : ℝ) 1 := by
    have h1 := (had s).1 i
    have h2 := (had' s).1 i
    exact ⟨by dsimp [m]; linarith [h1.1, h2.1], by dsimp [m]; linarith [h1.2, h2.2]⟩
  let M (s : Fin 3) : WeightedFiltration K (V s) := filtrationOfBasis (b s) (m s) (hm_Icc s)
  have hadM (s : Fin 3) : IsAdaptedBasis (M s) (b s) (m s) :=
    isAdaptedBasis_filtrationOfBasis (b s) (m s) (hm_Icc s)
  have hM_val : IsValidFiltration T M := by
    rw [isValidFiltration_iff_adapted T hadM]
    intro i₀ i₁ i₂ hne
    have h1 := (isValidFiltration_iff_adapted T had).mp hF.1 i₀ i₁ i₂ hne
    have h2 := (isValidFiltration_iff_adapted T had').mp hF'.1 i₀ i₁ i₂ hne
    dsimp only [m]; linarith
  have hl1_eq : ∑ s : Fin 3, (F' s).l1Norm = ∑ s : Fin 3, (F s).l1Norm :=
    le_antisymm (hF'.2.1 F hF.1) (hF.2.1 F' hF'.1)
  have hM_l1 : ∑ s : Fin 3, (M s).l1Norm = ∑ s : Fin 3, (F s).l1Norm := by
    have h1 : ∑ s : Fin 3, (M s).l1Norm =
        ((∑ s : Fin 3, (F s).l1Norm) + ∑ s : Fin 3, (F' s).l1Norm) / 2 := by
      simp_rw [WeightedFiltration.l1Norm_eq_sum (hadM _), WeightedFiltration.l1Norm_eq_sum (had _),
        WeightedFiltration.l1Norm_eq_sum (had' _)]
      simp only [m, div_eq_mul_inv, ← Finset.sum_add_distrib, ← Finset.sum_mul]
    rw [h1, hl1_eq]; ring
  have hl2_eq : ∑ s : Fin 3, (F' s).l2NormSq = ∑ s : Fin 3, (F s).l2NormSq :=
    le_antisymm (hF'.2.2 F hF.1 hl1_eq.symm) (hF.2.2 F' hF'.1 hl1_eq)
  have hM_l2 : ∑ s : Fin 3, (F s).l2NormSq ≤ ∑ s : Fin 3, (M s).l2NormSq :=
    hF.2.2 M hM_val hM_l1
  have hpar : ∑ s : Fin 3, (M s).l2NormSq +
      (1 / 4 : ℝ) * ∑ s : Fin 3, ∑ i : Fin (Module.finrank K (V s)), (w s i - w' s i) ^ 2 =
      ((∑ s : Fin 3, (F s).l2NormSq) + ∑ s : Fin 3, (F' s).l2NormSq) / 2 := by
    simp_rw [WeightedFiltration.l2NormSq_eq_sum (hadM _),
      WeightedFiltration.l2NormSq_eq_sum (had _), WeightedFiltration.l2NormSq_eq_sum (had' _)]
    simp only [div_eq_mul_inv, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp only [m]; ring
  have hdiff_le :
      ∑ s : Fin 3, ∑ i : Fin (Module.finrank K (V s)), (w s i - w' s i) ^ 2 ≤ 0 := by
    linarith
  have hdiff_ge : ∀ s : Fin 3, ∀ i : Fin (Module.finrank K (V s)), w s i = w' s i := by
    intro s i
    have hsq0 : (w s i - w' s i) ^ 2 = 0 := by
      have hterm_le : (w s i - w' s i) ^ 2 ≤
          ∑ s' : Fin 3, ∑ i' : Fin (Module.finrank K (V s')), (w s' i' - w' s' i') ^ 2 := by
        have h1 : (w s i - w' s i) ^ 2 ≤
            ∑ i' : Fin (Module.finrank K (V s)), (w s i' - w' s i') ^ 2 :=
          Finset.single_le_sum (f := fun j ↦ (w s j - w' s j) ^ 2)
            (fun j _ ↦ sq_nonneg _) (Finset.mem_univ i)
        have h2 : (∑ i' : Fin (Module.finrank K (V s)), (w s i' - w' s i') ^ 2) ≤
            ∑ s' : Fin 3, ∑ i' : Fin (Module.finrank K (V s')), (w s' i' - w' s' i') ^ 2 :=
          Finset.single_le_sum (f := fun s' ↦ ∑ i', (w s' i' - w' s' i') ^ 2)
            (fun s' _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
            (Finset.mem_univ s)
        exact h1.trans h2
      linarith [sq_nonneg (w s i - w' s i)]
    have hsub0 : w s i - w' s i = 0 := sq_eq_zero_iff.mp hsq0
    linarith
  funext s
  ext t
  rw [(had s).2 t, (had' s).2 t]
  simp_rw [hdiff_ge s]

/-- **Existence of the optimal valid filtration**: by compactness of each support polytope in
$[0, 1]^{n_0 + n_1 + n_2}$ and finiteness of the set of realizable supports. -/
theorem exists_isLexMinFiltration (T : MultilinearMap (RingHom.id K) V K) :
    ∃ F : ∀ s : Fin 3, WeightedFiltration K (V s), IsLexMinFiltration T F := by
  classical
  let n (s : Fin 3) := Module.finrank K (V s)
  let Idx := Fin (n 0) × Fin (n 1) × Fin (n 2)
  let W := (Fin (n 0) → ℝ) × (Fin (n 1) → ℝ) × (Fin (n 2) → ℝ)
  let l1 (w : W) : ℝ := (∑ i, w.1 i) + (∑ j, w.2.1 j) + ∑ k, w.2.2 k
  let l2 (w : W) : ℝ := (∑ i, (w.1 i) ^ 2) + (∑ j, (w.2.1 j) ^ 2) + ∑ k, (w.2.2 k) ^ 2
  have hsum_cont {ι : Type} (s : Finset ι) (f : ι → W → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
      Continuous fun w ↦ ∑ i ∈ s, f i w := by
    induction s using Finset.induction with
    | empty => simpa using continuous_const
    | @insert a s ha ih =>
      have hfun : (fun w ↦ ∑ i ∈ insert a s, f i w) = fun w ↦ f a w + ∑ i ∈ s, f i w :=
        funext fun w ↦ Finset.sum_insert ha
      rw [hfun]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
  have hl1_cont : Continuous l1 := by
    refine Continuous.add (Continuous.add ?_ ?_) ?_
    · exact hsum_cont Finset.univ (fun i w ↦ w.1 i) fun i _ ↦
        (continuous_apply i).comp continuous_fst
    · exact hsum_cont Finset.univ (fun j w ↦ w.2.1 j) fun j _ ↦
        (continuous_apply j).comp (continuous_fst.comp continuous_snd)
    · exact hsum_cont Finset.univ (fun k w ↦ w.2.2 k) fun k _ ↦
        (continuous_apply k).comp (continuous_snd.comp continuous_snd)
  have hl2_cont : Continuous l2 := by
    refine Continuous.add (Continuous.add ?_ ?_) ?_
    · exact hsum_cont Finset.univ (fun i w ↦ w.1 i ^ 2) fun i _ ↦
        ((continuous_apply i).comp continuous_fst).pow 2
    · exact hsum_cont Finset.univ (fun j w ↦ w.2.1 j ^ 2) fun j _ ↦
        ((continuous_apply j).comp (continuous_fst.comp continuous_snd)).pow 2
    · exact hsum_cont Finset.univ (fun k w ↦ w.2.2 k ^ 2) fun k _ ↦
        ((continuous_apply k).comp (continuous_snd.comp continuous_snd)).pow 2
  let Box : Set W :=
    (Set.pi Set.univ fun _ ↦ Set.Icc (0 : ℝ) 1) ×ˢ
    ((Set.pi Set.univ fun _ ↦ Set.Icc (0 : ℝ) 1) ×ˢ
     (Set.pi Set.univ fun _ ↦ Set.Icc (0 : ℝ) 1))
  have hBox_cpt : IsCompact Box :=
    (isCompact_univ_pi fun _ ↦ isCompact_Icc).prod
      ((isCompact_univ_pi fun _ ↦ isCompact_Icc).prod (isCompact_univ_pi fun _ ↦ isCompact_Icc))
  let Poly (S : Finset Idx) : Set W :=
    Box ∩ {w : W | ∀ p ∈ S, 1 ≤ w.1 p.1 + w.2.1 p.2.1 + w.2.2 p.2.2}
  have hPoly_cpt (S : Finset Idx) : IsCompact (Poly S) := by
    refine hBox_cpt.of_isClosed_subset ?_ Set.inter_subset_left
    have hclosed_box : IsClosed Box := hBox_cpt.isClosed
    refine hclosed_box.inter ?_
    have heq : {w : W | ∀ p ∈ S, 1 ≤ w.1 p.1 + w.2.1 p.2.1 + w.2.2 p.2.2} =
        ⋂ p ∈ S, {w : W | 1 ≤ w.1 p.1 + w.2.1 p.2.1 + w.2.2 p.2.2} := by
      ext w; simp
    rw [heq]
    refine isClosed_biInter fun p _ ↦ isClosed_le continuous_const ?_
    exact Continuous.add
      (Continuous.add ((continuous_apply p.1).comp continuous_fst)
        ((continuous_apply p.2.1).comp (continuous_fst.comp continuous_snd)))
      ((continuous_apply p.2.2).comp (continuous_snd.comp continuous_snd))
  have hPoly_ne (S : Finset Idx) : (Poly S).Nonempty := by
    refine ⟨(fun _ ↦ 1, fun _ ↦ 1, fun _ ↦ 1), ⟨⟨fun _ _ ↦ by norm_num, fun _ _ ↦ by norm_num,
      fun _ _ ↦ by norm_num⟩, fun _ _ ↦ by norm_num⟩⟩
  have hmin_S (S : Finset Idx) : ∃ w₀ ∈ Poly S,
      (∀ w ∈ Poly S, l1 w₀ ≤ l1 w) ∧ (∀ w ∈ Poly S, l1 w = l1 w₀ → l2 w₀ ≤ l2 w) := by
    obtain ⟨w₁, hw₁, hw₁_min⟩ :=
      (hPoly_cpt S).exists_isMinOn (hPoly_ne S) hl1_cont.continuousOn
    let P1 := Poly S ∩ {w : W | l1 w = l1 w₁}
    have hP1_cpt : IsCompact P1 :=
      (hPoly_cpt S).of_isClosed_subset
        ((hPoly_cpt S).isClosed.inter (isClosed_eq hl1_cont continuous_const))
        Set.inter_subset_left
    have hP1_ne : P1.Nonempty := ⟨w₁, hw₁, rfl⟩
    obtain ⟨w₀, ⟨hw₀P, hw₀eq⟩, hw₀_min⟩ := hP1_cpt.exists_isMinOn hP1_ne hl2_cont.continuousOn
    refine ⟨w₀, hw₀P, fun w hw ↦ hw₀eq.symm ▸ hw₁_min hw, fun w hw heq ↦
      hw₀_min ⟨hw, heq.trans hw₀eq⟩⟩
  choose wOpt hwOptP hwOpt1 hwOpt2 using hmin_S
  let supp (b : ∀ s : Fin 3, Module.Basis (Fin (n s)) K (V s)) : Finset Idx :=
    Finset.univ.filter fun p : Idx ↦
      T (fun s ↦ match s with | 0 => b 0 p.1 | 1 => b 1 p.2.1 | 2 => b 2 p.2.2) ≠ 0
  let Realizable : Finset (Finset Idx) :=
    Finset.univ.filter fun S : Finset Idx ↦
      ∃ b : ∀ s : Fin 3, Module.Basis (Fin (n s)) K (V s), supp b = S
  have hReal_ne : Realizable.Nonempty := by
    let b0 : ∀ s : Fin 3, Module.Basis (Fin (n s)) K (V s) := fun s ↦ Module.finBasis K (V s)
    exact ⟨supp b0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, b0, rfl⟩⟩
  obtain ⟨S₁, hS₁_mem, hS₁_min⟩ := Realizable.exists_min_image (fun S ↦ l1 (wOpt S)) hReal_ne
  let R1 := Realizable.filter fun S ↦ l1 (wOpt S) = l1 (wOpt S₁)
  have hR1_ne : R1.Nonempty := ⟨S₁, Finset.mem_filter.mpr ⟨hS₁_mem, rfl⟩⟩
  obtain ⟨S₀, hS₀_mem, hS₀_min⟩ := R1.exists_min_image (fun S ↦ l2 (wOpt S)) hR1_ne
  have hS₀_real : S₀ ∈ Realizable := (Finset.mem_filter.mp hS₀_mem).1
  have hS₀_l1 : l1 (wOpt S₀) = l1 (wOpt S₁) := (Finset.mem_filter.mp hS₀_mem).2
  obtain ⟨b₀, hb₀⟩ := (Finset.mem_filter.mp hS₀_real).2
  let wVec (w : W) (s : Fin 3) : Fin (n s) → ℝ :=
    match s with | 0 => w.1 | 1 => w.2.1 | 2 => w.2.2
  have hwOpt_Icc (s : Fin 3) (i : Fin (n s)) : wVec (wOpt S₀) s i ∈ Set.Icc (0 : ℝ) 1 := by
    have hbox := (hwOptP S₀).1
    fin_cases s
    · exact hbox.1 i (Set.mem_univ _)
    · exact hbox.2.1 i (Set.mem_univ _)
    · exact hbox.2.2 i (Set.mem_univ _)
  let F₀ (s : Fin 3) : WeightedFiltration K (V s) :=
    filtrationOfBasis (b₀ s) (wVec (wOpt S₀) s) (hwOpt_Icc s)
  have had₀ (s : Fin 3) : IsAdaptedBasis (F₀ s) (b₀ s) (wVec (wOpt S₀) s) :=
    isAdaptedBasis_filtrationOfBasis (b₀ s) (wVec (wOpt S₀) s) (hwOpt_Icc s)
  have hF₀_val : IsValidFiltration T F₀ := by
    rw [isValidFiltration_iff_adapted T had₀]
    intro i₀ i₁ i₂ hne
    have hmem : (i₀, i₁, i₂) ∈ S₀ := by
      rw [← hb₀]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩
    exact (hwOptP S₀).2 (i₀, i₁, i₂) hmem
  have hF₀_l1 : ∑ s : Fin 3, (F₀ s).l1Norm = l1 (wOpt S₀) := by
    rw [Fin.sum_univ_three]
    simp only [WeightedFiltration.l1Norm_eq_sum (had₀ _), wVec, l1]
    rfl
  have hF₀_l2 : ∑ s : Fin 3, (F₀ s).l2NormSq = l2 (wOpt S₀) := by
    rw [Fin.sum_univ_three]
    simp only [WeightedFiltration.l2NormSq_eq_sum (had₀ _), wVec, l2]
    rfl
  refine ⟨F₀, hF₀_val, fun F' hF' ↦ ?_, fun F' hF' heq ↦ ?_⟩
  · choose b' w' had' using fun s : Fin 3 ↦ (F' s).exists_adapted
    let S' := supp b'
    have hS'_real : S' ∈ Realizable := Finset.mem_filter.mpr ⟨Finset.mem_univ _, b', rfl⟩
    let w'W : W := (w' 0, w' 1, w' 2)
    have hw'P : w'W ∈ Poly S' := by
      refine ⟨⟨fun i _ ↦ (had' 0).1 i, fun j _ ↦ (had' 1).1 j, fun k _ ↦ (had' 2).1 k⟩,
        fun p hp ↦ ?_⟩
      exact (isValidFiltration_iff_adapted T had').mp hF' p.1 p.2.1 p.2.2
        (Finset.mem_filter.mp hp).2
    have hF'_l1 : ∑ s : Fin 3, (F' s).l1Norm = l1 w'W := by
      rw [Fin.sum_univ_three]
      simp only [WeightedFiltration.l1Norm_eq_sum (had' _), l1, w'W]
      rfl
    rw [hF₀_l1, hF'_l1, hS₀_l1]
    exact (hS₁_min S' hS'_real).trans (hwOpt1 S' w'W hw'P)
  · choose b' w' had' using fun s : Fin 3 ↦ (F' s).exists_adapted
    let S' := supp b'
    have hS'_real : S' ∈ Realizable := Finset.mem_filter.mpr ⟨Finset.mem_univ _, b', rfl⟩
    let w'W : W := (w' 0, w' 1, w' 2)
    have hw'P : w'W ∈ Poly S' := by
      refine ⟨⟨fun i _ ↦ (had' 0).1 i, fun j _ ↦ (had' 1).1 j, fun k _ ↦ (had' 2).1 k⟩,
        fun p hp ↦ ?_⟩
      exact (isValidFiltration_iff_adapted T had').mp hF' p.1 p.2.1 p.2.2
        (Finset.mem_filter.mp hp).2
    have hF'_l1 : ∑ s : Fin 3, (F' s).l1Norm = l1 w'W := by
      rw [Fin.sum_univ_three]
      simp only [WeightedFiltration.l1Norm_eq_sum (had' _), l1, w'W]
      rfl
    have hF'_l2 : ∑ s : Fin 3, (F' s).l2NormSq = l2 w'W := by
      rw [Fin.sum_univ_three]
      simp only [WeightedFiltration.l2NormSq_eq_sum (had' _), l2, w'W]
      rfl
    have hS'_l1 : l1 (wOpt S') = l1 (wOpt S₁) := by
      apply le_antisymm
      · calc l1 (wOpt S') ≤ l1 w'W := hwOpt1 S' w'W hw'P
          _ = l1 (wOpt S₀) := by rw [← hF'_l1, heq, hF₀_l1]
          _ = l1 (wOpt S₁) := hS₀_l1
      · exact hS₁_min S' hS'_real
    have hS'_R1 : S' ∈ R1 := Finset.mem_filter.mpr ⟨hS'_real, hS'_l1⟩
    have hw'_eq : l1 w'W = l1 (wOpt S') := by rw [hS'_l1, ← hS₀_l1, ← hF₀_l1, ← heq, hF'_l1]
    rw [hF₀_l2, hF'_l2]
    exact (hS₀_min S' hS'_R1).trans (hwOpt2 S' w'W hw'P hw'_eq)

end ValidFiltrations

/-! ### Galois descent of invariant subspaces over a perfect field -/

section GaloisDescent

/-- Over any perfect field `F`, an element of `AlgebraicClosure F` fixed by every
`F`-automorphism of `AlgebraicClosure F` lies in the image of
`algebraMap F (AlgebraicClosure F)`. -/
theorem mem_range_algebraMap_of_forall_algEquiv_eq {F : Type*} [Field F] [PerfectField F]
    (x : AlgebraicClosure F) (hfix : ∀ σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F, σ x = x) :
    ∃ a : F, algebraMap F (AlgebraicClosure F) a = x := by
  let K := AlgebraicClosure F
  let L : IntermediateField F K := IntermediateField.adjoin F ({x} : Set K)
  have hxL : x ∈ L := IntermediateField.subset_adjoin F {x} rfl
  have hfinL : FiniteDimensional F L :=
    IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral x)
  let E : IntermediateField F K := IntermediateField.normalClosure F L K
  have hLE : L ≤ E := IntermediateField.le_normalClosure L
  have hxE : x ∈ E := hLE hxL
  have _ : FiniteDimensional F E := inferInstance
  have _ : Normal F E := inferInstance
  have _ : Algebra.IsSeparable F E := inferInstance
  have _ : IsGalois F E := {}
  have hx_fixed : (⟨x, hxE⟩ : E) ∈ IntermediateField.fixedField (⊤ : Subgroup (E ≃ₐ[F] E)) := by
    intro ⟨σ, _⟩
    let σK : K ≃ₐ[F] K := σ.liftNormal K
    have hcomm := AlgEquiv.liftNormal_commutes (F := F) (E := K) σ ⟨x, hxE⟩
    have hval : σK x = (σ ⟨x, hxE⟩ : K) := hcomm
    apply Subtype.ext
    change (σ ⟨x, hxE⟩ : K) = x
    rw [← hval, hfix σK]
  rw [IsGalois.fixedField_top] at hx_fixed
  obtain ⟨a, ha⟩ := IntermediateField.mem_bot.mp hx_fixed
  exact ⟨a, congrArg Subtype.val ha⟩

/-- Coordinatewise action of `σ : K ≃ₐ[F] K` on a subspace `W ≤ (Fin n → K)`. -/
private def mapSubmoduleCoord {F K : Type*} [Field F] [Field K] [Algebra F K] {n : ℕ}
    (σ : K ≃ₐ[F] K) (W : Submodule K (Fin n → K)) : Submodule K (Fin n → K) where
  carrier := {v | (fun i ↦ σ.symm (v i)) ∈ W}
  add_mem' {u v} hu hv := by
    change (fun i ↦ σ.symm ((u + v) i)) ∈ W
    have h : (fun i ↦ σ.symm ((u + v) i)) = (fun i ↦ σ.symm (u i)) + (fun i ↦ σ.symm (v i)) := by
      funext i; exact map_add σ.symm _ _
    rw [h]; exact W.add_mem hu hv
  zero_mem' := by
    change (fun _ : Fin n ↦ σ.symm (0 : K)) ∈ W
    have h : (fun _ : Fin n ↦ σ.symm (0 : K)) = 0 := by funext i; exact map_zero σ.symm
    rw [h]; exact W.zero_mem
  smul_mem' c {v} hv := by
    change (fun i ↦ σ.symm ((c • v) i)) ∈ W
    have h : (fun i ↦ σ.symm ((c • v) i)) = σ.symm c • (fun i ↦ σ.symm (v i)) := by
      funext i; exact map_mul σ.symm _ _
    rw [h]; exact W.smul_mem _ hv

private lemma mem_mapSubmoduleCoord_iff {F K : Type*} [Field F] [Field K] [Algebra F K] {n : ℕ}
    (σ : K ≃ₐ[F] K) (W : Submodule K (Fin n → K)) (v : Fin n → K) :
    v ∈ mapSubmoduleCoord σ W ↔ (fun i ↦ σ.symm (v i)) ∈ W :=
  Iff.rfl

/-- **Pivot-graph Galois descent**: every `Aut(AlgebraicClosure F / F)`-invariant subspace
`W ≤ (Fin n → AlgebraicClosure F)` over a perfect field `F` descends to a subspace
`W₀ ≤ (Fin n → F)` of the same dimension whose base change lies in `W` (and is uniquely determined
as `{u | algebraMap F K ∘ u ∈ W}`). -/
private theorem exists_descent_submodule {F : Type*} [Field F] [PerfectField F] {n : ℕ}
    (W : Submodule (AlgebraicClosure F) (Fin n → AlgebraicClosure F))
    (hinv : ∀ σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F, mapSubmoduleCoord σ W = W) :
    let K := AlgebraicClosure F
    let W₀ : Submodule F (Fin n → F) :=
      { carrier := {u | (algebraMap F K ∘ u) ∈ W}
        add_mem' := fun {u v} hu hv ↦ by
          change algebraMap F K ∘ (u + v) ∈ W
          have h : algebraMap F K ∘ (u + v) = (algebraMap F K ∘ u) + (algebraMap F K ∘ v) := by
            funext i; exact map_add _ _ _
          rw [h]; exact W.add_mem hu hv
        zero_mem' := by
          change algebraMap F K ∘ (0 : Fin n → F) ∈ W
          have h : algebraMap F K ∘ (0 : Fin n → F) = 0 := by funext _; exact map_zero _
          rw [h]; exact W.zero_mem
        smul_mem' := fun c {u} hu ↦ by
          change algebraMap F K ∘ (c • u) ∈ W
          have h : algebraMap F K ∘ (c • u) = algebraMap F K c • (algebraMap F K ∘ u) := by
            funext i; exact map_mul _ _ _
          rw [h]; exact W.smul_mem _ hu }
    Module.finrank F W₀ = Module.finrank K W := by
  classical
  intro K W₀
  let eDual (i : Fin n) : Module.Dual K W :=
    { toFun := fun v ↦ (v : Fin n → K) i
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hspan_dual : Submodule.span K (Set.range eDual) = ⊤ := by
    rw [eq_top_iff]
    intro φ _
    obtain ⟨C, hcompl⟩ := Submodule.exists_isCompl W
    let ψ : (Fin n → K) →ₗ[K] K := φ.comp (W.projectionOnto C hcompl)
    have hψ : φ = ∑ i : Fin n, ψ (Pi.single i 1) • eDual i := by
      ext v
      have hv : (v : Fin n → K) = ∑ i : Fin n, (v : Fin n → K) i • Pi.single i (1 : K) := by
        funext j; simp [Finset.sum_apply, Pi.single_apply]
      have h1 : φ v = ψ (v : Fin n → K) := by
        simp [ψ, Submodule.projectionOnto_apply_left hcompl v]
      rw [h1, hv, map_sum]
      simp only [LinearMap.sum_apply, LinearMap.smul_apply, map_smul, smul_eq_mul, eDual,
        LinearMap.coe_mk, AddHom.coe_mk]
      exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    rw [hψ]
    exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  obtain ⟨I, hI_sub, hI_span, hI_li⟩ := exists_linearIndependent K (Set.range eDual)
  have hI_ex : ∃ J : Finset (Fin n),
      LinearIndependent K (fun i : J ↦ eDual i.1) ∧
      Submodule.span K (Set.range fun i : J ↦ eDual i.1) = ⊤ := by
    have hset : Set.range eDual = (Finset.univ.image eDual : Set (Module.Dual K W)) := by
      ext x; simp
    have hfin : I.Finite := (Finset.finite_toSet _).subset (hset ▸ hI_sub)
    let Ifin : Finset (Module.Dual K W) := hfin.toFinset
    have hIfin_sub : ∀ φ ∈ Ifin, ∃ i : Fin n, eDual i = φ := fun φ hφ ↦
      hI_sub (hfin.mem_toFinset.mp hφ)
    choose idx hidx using fun φ : Ifin ↦ hIfin_sub φ.1 φ.2
    let J : Finset (Fin n) := Finset.univ.image idx
    have hinj : Function.Injective idx := fun a b hab ↦ Subtype.ext <| by
      rw [← hidx a, ← hidx b, hab]
    have hliJ : LinearIndependent K (fun i : J ↦ eDual i.1) := by
      rw [Fintype.linearIndependent_iff]
      intro c hc j
      have hsum0 :
          ∑ φ : Ifin, c ⟨idx φ, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩ • φ.1 = 0 := by
        let heqv : Ifin ≃ J := Equiv.ofBijective
          (fun φ ↦ ⟨idx φ, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩)
          ⟨fun a b h ↦ hinj (congrArg Subtype.val h), fun ⟨k, hk⟩ ↦ by
            obtain ⟨φ, _, rfl⟩ := Finset.mem_image.mp hk; exact ⟨φ, rfl⟩⟩
        rw [← hc]
        refine Fintype.sum_equiv heqv _ _ fun φ ↦ ?_
        change c ⟨idx φ, _⟩ • φ.1 = c ⟨idx φ, _⟩ • eDual (idx φ)
        rw [hidx φ]
      have hliIfin : LinearIndependent K (fun φ : Ifin ↦ φ.1) := by
        have hEq : (fun φ : Ifin ↦ φ.1) = (fun φ : I ↦ φ.1) ∘
            (Equiv.subtypeEquivRight fun x ↦ hfin.mem_toFinset) := rfl
        rw [hEq]
        exact hI_li.comp _ (Equiv.injective _)
      obtain ⟨φ, _, hφj⟩ := Finset.mem_image.mp j.2
      have h0 := Fintype.linearIndependent_iff.mp hliIfin
        (fun φ ↦ c ⟨idx φ, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩) hsum0 φ
      have hjeq : (⟨idx φ, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩ : J) = j :=
        Subtype.ext hφj
      rwa [hjeq] at h0
    have hspanJ : Submodule.span K (Set.range fun i : J ↦ eDual i.1) = ⊤ := by
      refine le_antisymm le_top ?_
      rw [← hspan_dual, ← hI_span, Submodule.span_le]
      intro φ hφ
      have hφ' : φ ∈ Ifin := hfin.mem_toFinset.mpr hφ
      exact Submodule.subset_span ⟨⟨idx ⟨φ, hφ'⟩, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩,
        hidx ⟨φ, hφ'⟩⟩
    exact ⟨J, hliJ, hspanJ⟩
  obtain ⟨J, hJ_li, hJ_span⟩ := hI_ex
  let πJ : W →ₗ[K] (J → K) :=
    { toFun := fun v i ↦ (v : Fin n → K) i.1
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hJ_card : J.card = Module.finrank K W := by
    let bDual : Module.Basis J K (Module.Dual K W) := Module.Basis.mk hJ_li hJ_span.ge
    have h1 : Module.finrank K (Module.Dual K W) = Fintype.card J :=
      Module.finrank_eq_card_basis bDual
    have h2 : Module.finrank K (Module.Dual K W) = Module.finrank K W :=
      Subspace.dual_finrank_eq
    simpa using h1.symm.trans h2
  have hπJ_inj : Function.Injective πJ := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro v hv
    rw [LinearMap.mem_ker] at hv
    have hall : ∀ φ : Module.Dual K W, φ v = 0 := fun φ ↦ by
      have hmem : φ ∈ Submodule.span K (Set.range fun i : J ↦ eDual i.1) := by
        rw [hJ_span]; trivial
      refine Submodule.span_induction (p := fun ψ _ ↦ ψ v = 0) ?_ ?_ ?_ ?_ hmem
      · rintro _ ⟨i, rfl⟩; exact congrFun hv i
      · rfl
      · intro a b _ _ ha hb; simp [ha, hb]
      · intro c a _ ha; simp [ha]
    by_contra hv0
    let bW := Module.finBasis K W
    have hne : bW.repr v ≠ 0 := fun h ↦ hv0 (bW.repr.injective (h.trans (map_zero _).symm))
    obtain ⟨i, hi⟩ : ∃ i, bW.repr v i ≠ 0 := by
      by_contra h0; push Not at h0; exact hne (Finsupp.ext h0)
    exact hi (hall ((Finsupp.lapply i).comp bW.repr.toLinearMap))
  have hπJ_surj : Function.Surjective πJ := by
    rw [← LinearMap.range_eq_top]
    refine Submodule.eq_top_of_finrank_eq ?_
    rw [LinearMap.finrank_range_of_inj hπJ_inj, Module.finrank_pi_fintype, Finset.sum_const,
      Finset.card_univ, Fintype.card_coe, smul_eq_mul, Module.finrank_self, mul_one, hJ_card]
  let eπJ : W ≃ₗ[K] (J → K) := LinearEquiv.ofBijective πJ ⟨hπJ_inj, hπJ_surj⟩
  let v (i : J) : W := eπJ.symm (Pi.single i 1)
  have hv_pivot (i j : J) : (v i : Fin n → K) j.1 = if j = i then 1 else 0 := by
    have h := congrFun (eπJ.apply_symm_apply (Pi.single i (1 : K))) j
    exact h.trans (Pi.single_apply ..)
  have hv_fixed (i : J) (σ : K ≃ₐ[F] K) (k : Fin n) :
      σ ((v i : Fin n → K) k) = (v i : Fin n → K) k := by
    let w : Fin n → K := fun r ↦ σ ((v i : Fin n → K) r)
    have hw_mem : w ∈ W := by
      have h1 : w ∈ mapSubmoduleCoord σ W := by
        rw [mem_mapSubmoduleCoord_iff]
        have heq : (fun r ↦ σ.symm (w r)) = (v i : Fin n → K) := by
          funext r; exact σ.symm_apply_apply _
        rw [heq]; exact (v i).2
      rwa [hinv σ] at h1
    have hEq : (⟨w, hw_mem⟩ : W) = v i := by
      apply hπJ_inj
      funext j
      change σ ((v i : Fin n → K) j.1) = (v i : Fin n → K) j.1
      rw [hv_pivot i j]
      split_ifs <;> simp
    exact congrFun (congrArg Subtype.val hEq) k
  have hu_ex (i : J) : ∃ u : Fin n → F, algebraMap F K ∘ u = (v i : Fin n → K) := by
    choose u hu using fun k : Fin n ↦
      mem_range_algebraMap_of_forall_algEquiv_eq ((v i : Fin n → K) k) fun σ ↦ hv_fixed i σ k
    exact ⟨u, funext hu⟩
  choose u hu using hu_ex
  have hu_mem (i : J) : u i ∈ W₀ := by
    change algebraMap F K ∘ u i ∈ W
    rw [hu i]; exact (v i).2
  have hu_pivot (i j : J) : u i j.1 = if j = i then 1 else 0 := by
    apply (algebraMap F K).injective
    have h1 : algebraMap F K (u i j.1) = (v i : Fin n → K) j.1 := congrFun (hu i) j.1
    rw [h1, hv_pivot i j]
    split_ifs <;> simp
  have hu_li : LinearIndependent F (fun i : J ↦ (⟨u i, hu_mem i⟩ : W₀)) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have h1 := congrFun (congrArg Subtype.val hc) i.1
    simp only [Submodule.coe_sum, SetLike.val_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      ZeroMemClass.coe_zero, Pi.zero_apply, hu_pivot, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] at h1
    exact h1
  have hu_span : Submodule.span F (Set.range fun i : J ↦ (⟨u i, hu_mem i⟩ : W₀)) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have hx_eq : x = ∑ i : J, (x : Fin n → F) i.1 • (⟨u i, hu_mem i⟩ : W₀) := by
      apply Subtype.ext
      funext k
      apply (algebraMap F K).injective
      let xK : W := ⟨algebraMap F K ∘ (x : Fin n → F), x.2⟩
      let yK : W := ∑ i : J, algebraMap F K ((x : Fin n → F) i.1) • v i
      have hxy : xK = yK := by
        apply hπJ_inj
        funext j
        change algebraMap F K ((x : Fin n → F) j.1) = (yK : Fin n → K) j.1
        simp only [yK, Submodule.coe_sum, SetLike.val_smul, Finset.sum_apply, Pi.smul_apply,
          smul_eq_mul, hv_pivot, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
          ↓reduceIte]
      have hk := congrFun (congrArg Subtype.val hxy) k
      simp only [xK, yK, Function.comp_apply, Submodule.coe_sum, SetLike.val_smul,
        Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hk
      rw [hk, Submodule.coe_sum]
      simp only [Finset.sum_apply, SetLike.val_smul, Pi.smul_apply, smul_eq_mul, map_sum, map_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← congrFun (hu i) k]; rfl
    rw [hx_eq]
    exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  let bW₀ : Module.Basis J F W₀ := Module.Basis.mk hu_li hu_span.ge
  rw [Module.finrank_eq_card_basis bW₀, Fintype.card_coe, hJ_card]

end GaloisDescent

/-! ### Main theorem: $2\,\mathrm{SR}_{\mathbb{F}}(T) \le 3\,\overline{\mathrm{SR}}(T)$ -/

section MainDescentTheorem

/-- **Derksen's $G$-stable rank field descent (`main.tex:629`)**: for every $3$-tensor $T$ over a
perfect field $\mathbb{F}$, $2\,\mathrm{SR}(T) \le 3\,\overline{\mathrm{SR}}(T)$. -/
theorem two_mul_sliceRank_le_three_mul_algClosureSliceRank {F : Type*} [Field F] [PerfectField F]
    {n₀ n₁ n₂ : ℕ} (T : DTensor F ![n₀, n₁, n₂]) :
    2 * sliceRank T ≤ 3 * algClosureSliceRank T := by
  classical
  let K := AlgebraicClosure F
  let ι : F →+* K := algebraMap F K
  let TK : DTensor K ![n₀, n₁, n₂] := baseChangeTensor ι T
  obtain ⟨Fstar, hFstar⟩ := exists_isLexMinFiltration TK
  have hσ_fix (σ : K ≃ₐ[F] K) :
      ∀ (s : Fin 3) (t : ℝ), mapSubmoduleCoord σ ((Fstar s).sub t) = (Fstar s).sub t := by
    have hmap_ex (s : Fin 3) : ∃ G : WeightedFiltration K (Fin (![n₀, n₁, n₂] s) → K),
        (∀ t : ℝ, G.sub t = mapSubmoduleCoord σ ((Fstar s).sub t)) ∧
        G.l1Norm = (Fstar s).l1Norm ∧ G.l2NormSq = (Fstar s).l2NormSq := by
      obtain ⟨b, w, hw, hsub⟩ := (Fstar s).exists_adapted
      let σv (v : Fin (![n₀, n₁, n₂] s) → K) : Fin (![n₀, n₁, n₂] s) → K := fun i ↦ σ (v i)
      let σvInv (v : Fin (![n₀, n₁, n₂] s) → K) : Fin (![n₀, n₁, n₂] s) → K :=
        fun i ↦ σ.symm (v i)
      have hli : LinearIndependent K (fun i ↦ σv (b i)) := by
        rw [Fintype.linearIndependent_iff]
        intro c hc i
        have h0 : ∑ j, σ.symm (c j) • b j = 0 := by
          funext k
          have hk := congrFun hc k
          have := congrArg σ.symm hk
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, map_sum,
            map_mul, map_zero, σv, σ.symm_apply_apply] at this ⊢
          exact this
        have hci := Fintype.linearIndependent_iff.mp b.linearIndependent
          (fun j ↦ σ.symm (c j)) h0 i
        exact σ.symm.injective (by simpa using hci)
      have hspan : Submodule.span K (Set.range fun i ↦ σv (b i)) = ⊤ := by
        rw [eq_top_iff]
        intro v _
        have hv := b.sum_repr (σvInv v)
        have hv' : v = ∑ j, σ (b.repr (σvInv v) j) • σv (b j) := by
          funext k
          have hk := congrArg σ (congrFun hv k)
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_sum, map_mul, σv, σvInv,
            σ.apply_symm_apply] at hk ⊢
          exact hk.symm
        rw [hv']
        exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
      let bσ : Module.Basis (Fin (Module.finrank K (Fin (![n₀, n₁, n₂] s) → K))) K
          (Fin (![n₀, n₁, n₂] s) → K) := Module.Basis.mk hli hspan.ge
      let G := filtrationOfBasis bσ w hw
      have hadG : IsAdaptedBasis G bσ w := isAdaptedBasis_filtrationOfBasis bσ w hw
      have hadF : IsAdaptedBasis (Fstar s) b w := ⟨hw, hsub⟩
      refine ⟨G, fun t ↦ ?_, ?_, ?_⟩
      · ext v
        rw [mem_mapSubmoduleCoord_iff, hsub t, filtrationOfBasis_sub]
        have hbσ : ∀ i, bσ i = σv (b i) := fun i ↦ Module.Basis.mk_apply hli hspan.ge i
        simp_rw [hbσ]
        constructor
        · intro hv
          refine Submodule.span_induction (p := fun u _ ↦ σvInv u ∈ _) ?_ ?_ ?_ ?_ hv
          · rintro _ ⟨i, hi, rfl⟩
            have heq : σvInv (σv (b i)) = b i := funext fun k ↦ σ.symm_apply_apply _
            rw [heq]; exact Submodule.subset_span ⟨i, hi, rfl⟩
          · have h0 : σvInv 0 = 0 := funext fun _ ↦ map_zero _
            rw [h0]; exact Submodule.zero_mem _
          · intro x y _ _ hx hy
            have ha : σvInv (x + y) = σvInv x + σvInv y := funext fun _ ↦ map_add _ _ _
            rw [ha]; exact Submodule.add_mem _ hx hy
          · intro c x _ hx
            have hs : σvInv (c • x) = σ.symm c • σvInv x := funext fun _ ↦ map_mul _ _ _
            rw [hs]; exact Submodule.smul_mem _ _ hx
        · intro hv
          have hv' : σv (σvInv v) = v := funext fun k ↦ σ.apply_symm_apply _
          rw [← hv']
          refine Submodule.span_induction (p := fun u _ ↦ σv u ∈ _) ?_ ?_ ?_ ?_ hv
          · rintro _ ⟨i, hi, rfl⟩
            exact Submodule.subset_span ⟨i, hi, rfl⟩
          · have h0 : σv 0 = 0 := funext fun _ ↦ map_zero _
            rw [h0]; exact Submodule.zero_mem _
          · intro x y _ _ hx hy
            have ha : σv (x + y) = σv x + σv y := funext fun _ ↦ map_add _ _ _
            rw [ha]; exact Submodule.add_mem _ hx hy
          · intro c x _ hx
            have hs : σv (c • x) = σ c • σv x := funext fun _ ↦ map_mul _ _ _
            rw [hs]; exact Submodule.smul_mem _ _ hx
      · rw [G.l1Norm_eq_sum hadG, (Fstar s).l1Norm_eq_sum hadF]
      · rw [G.l2NormSq_eq_sum hadG, (Fstar s).l2NormSq_eq_sum hadF]
    choose G hGsub hGl1 hGl2 using hmap_ex
    have hGval : IsValidFiltration TK G := by
      intro t ht x hx
      have hx' : ∀ s, (fun i ↦ σ.symm (x s i)) ∈ (Fstar s).sub (t s) := fun s ↦ by
        have h1 := hx s; rwa [hGsub s, mem_mapSubmoduleCoord_iff] at h1
      have hT0 : TK (fun s i ↦ σ.symm (x s i)) = 0 := hFstar.1 t ht _ hx'
      have hcomm : σ.symm (TK x) = TK (fun s i ↦ σ.symm (x s i)) := by
        simp only [TK, baseChangeTensor_apply, map_sum, map_mul, map_prod]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        congr 1
        exact σ.symm.commutes (arrayOfTensor T a)
      exact σ.symm.injective (by rw [hcomm, hT0, map_zero])
    have hGmin : IsLexMinFiltration TK G :=
      ⟨hGval, fun F' hF' ↦ by simp_rw [hGl1]; exact hFstar.2.1 F' hF',
        fun F' hF' heq ↦ by simp_rw [hGl2]; exact hFstar.2.2 F' hF' (by simpa [hGl1] using heq)⟩
    have hEq : G = Fstar := eq_of_isLexMinFiltration TK hGmin hFstar
    intro s t
    rw [← hGsub s t, hEq]
  have hdesc_ex (s : Fin 3) : ∃ G : WeightedFiltration F (Fin (![n₀, n₁, n₂] s) → F),
      (∀ t : ℝ, ∀ u ∈ G.sub t, (ι ∘ u) ∈ (Fstar s).sub t) ∧
      G.l1Norm = (Fstar s).l1Norm := by
    let m := ![n₀, n₁, n₂] s
    obtain ⟨b, w, hw, hsub⟩ := (Fstar s).exists_adapted
    let W₀ (t : ℝ) : Submodule F (Fin m → F) :=
      { carrier := {u | (ι ∘ u) ∈ (Fstar s).sub t}
        add_mem' := fun {u v} hu hv ↦ by
          change ι ∘ (u + v) ∈ (Fstar s).sub t
          have h : ι ∘ (u + v) = (ι ∘ u) + (ι ∘ v) := funext fun _ ↦ map_add _ _ _
          rw [h]; exact ((Fstar s).sub t).add_mem hu hv
        zero_mem' := by
          change ι ∘ (0 : Fin m → F) ∈ (Fstar s).sub t
          have h : ι ∘ (0 : Fin m → F) = 0 := funext fun _ ↦ map_zero _
          rw [h]; exact ((Fstar s).sub t).zero_mem
        smul_mem' := fun c {u} hu ↦ by
          change ι ∘ (c • u) ∈ (Fstar s).sub t
          have h : ι ∘ (c • u) = ι c • (ι ∘ u) := funext fun _ ↦ map_mul _ _ _
          rw [h]; exact ((Fstar s).sub t).smul_mem _ hu }
    have hdimW₀ (t : ℝ) : Module.finrank F (W₀ t) = Module.finrank K ((Fstar s).sub t) :=
      exists_descent_submodule ((Fstar s).sub t) fun σ ↦ hσ_fix σ s t
    have hW₀_mono : Monotone W₀ := fun t₁ t₂ hle u hu ↦ (Fstar s).monotone hle hu
    by_cases hm : m = 0
    · let b0 := Module.finBasis F (Fin m → F)
      have h0 : Module.finrank F (Fin m → F) = 0 := by simp [hm]
      have h0K : Module.finrank K (Fin m → K) = 0 := by simp [hm]
      let G := filtrationOfBasis b0 (fun _ ↦ 0) (fun _ ↦ by norm_num)
      refine ⟨G, fun t u _ ↦ ?_, ?_⟩
      · have hsubK : Subsingleton (Fin m → K) := Module.finrank_zero_iff.mp h0K
        have hmem : (0 : Fin m → K) ∈ (Fstar s).sub t := Submodule.zero_mem _
        rwa [Subsingleton.elim (ι ∘ u) 0]
      · rw [G.l1Norm_eq_sum (isAdaptedBasis_filtrationOfBasis b0 (fun _ ↦ 0) (fun _ ↦ by norm_num)),
          (Fstar s).l1Norm_eq_sum ⟨hw, hsub⟩]
        have hF0 : Finset.univ = (∅ : Finset (Fin (Module.finrank F (Fin m → F)))) := by
          ext i; exact absurd i.isLt (by omega)
        have hK0 : Finset.univ = (∅ : Finset (Fin (Module.finrank K (Fin m → K)))) := by
          ext i; exact absurd i.isLt (by omega)
        simp [hF0, hK0]
    let S : Finset ℝ := Finset.univ.image w
    have hpos_K : 0 < Module.finrank K (Fin m → K) := by
      rw [Module.finrank_fin_fun]; exact Nat.pos_of_ne_zero hm
    have hS_ne : S.Nonempty := ⟨w ⟨0, hpos_K⟩, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
    let p := S.card
    have hp : 0 < p := Finset.card_pos.mpr hS_ne
    let ts : Fin p ↪o ℝ := S.orderEmbOfFin rfl
    have hts_Icc (k : Fin p) : ts k ∈ Set.Icc (0 : ℝ) 1 := by
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (Finset.orderEmbOfFin_mem S rfl k)
      exact hi ▸ hw i
    let A : Fin (p + 1) → Submodule F (Fin m → F) := fun k ↦
      if h : k.val = 0 then ⊥ else W₀ (ts ⟨k.val - 1, by omega⟩)
    have hA_mono : Monotone A := by
      intro a b hab; dsimp only [A]
      split_ifs with ha hb hb
      · exact le_rfl
      · exact bot_le
      · omega
      · exact hW₀_mono (ts.monotone (by simp only [Fin.le_def]; omega))
    have hA_last : A (Fin.last p) = ⊤ := by
      have hne : (Fin.last p).val ≠ 0 := by simp; omega
      have hAeq : A (Fin.last p) = W₀ (ts ⟨p - 1, by omega⟩) := by
        dsimp only [A]; split_ifs with h0
        · exact absurd h0 hne
        · rfl
      rw [hAeq]
      refine Submodule.eq_top_of_finrank_eq ?_
      rw [hdimW₀, Module.finrank_fin_fun]
      have htop : (Fstar s).sub (ts ⟨p - 1, by omega⟩) = ⊤ := by
        rw [hsub]
        have hrange : {v | ∃ i, w i ≤ ts ⟨p - 1, by omega⟩ ∧ b i = v} = Set.range b := by
          ext v; constructor
          · rintro ⟨i, _, rfl⟩; exact ⟨i, rfl⟩
          · rintro ⟨i, rfl⟩
            have hmem : w i ∈ Set.range ts := by
              rw [Finset.range_orderEmbOfFin S rfl]
              exact Finset.mem_image_of_mem w (Finset.mem_univ i)
            obtain ⟨k, hk⟩ := hmem
            exact ⟨i, hk ▸ ts.monotone (by simp only [Fin.le_def]; omega), rfl⟩
        rw [hrange, b.span_eq]
      rw [htop, finrank_top, Module.finrank_fin_fun]
    have hstep_compl (k : Fin p) : ∃ C : Submodule F (Fin m → F),
        C ≤ A k.succ ∧ C ⊔ A k.castSucc = A k.succ ∧ Disjoint C (A k.castSucc) := by
      have hle : A k.castSucc ≤ A k.succ := hA_mono (Fin.castSucc_le_succ k)
      obtain ⟨Csub, hC⟩ := Submodule.exists_isCompl ((A k.castSucc).comap (A k.succ).subtype)
      refine ⟨Csub.map (A k.succ).subtype, Submodule.map_subtype_le _ _, ?_, ?_⟩
      · have h1 : Csub.map (A k.succ).subtype ⊔
            ((A k.castSucc).comap (A k.succ).subtype).map (A k.succ).subtype =
            (Csub ⊔ (A k.castSucc).comap (A k.succ).subtype).map (A k.succ).subtype :=
          (Submodule.map_sup _ _ _).symm
        rw [Submodule.map_comap_eq_of_le
          ((Submodule.range_subtype (A k.succ)).symm ▸ hle)] at h1
        rw [h1, sup_comm, hC.sup_eq_top, Submodule.map_top, Submodule.range_subtype]
      · rw [Submodule.disjoint_def]
        rintro v ⟨⟨x, hxA⟩, hxC, rfl⟩ hvA
        have hbot : (⟨x, hxA⟩ : A k.succ) ∈ (A k.castSucc).comap (A k.succ).subtype ⊓ Csub :=
          ⟨hvA, hxC⟩
        rw [hC.inf_eq_bot, Submodule.mem_bot] at hbot
        exact congrArg Subtype.val hbot
    choose C hCA hCsup hCdisj using hstep_compl
    have hspan_pref : ∀ k : Fin (p + 1),
        (⨆ j ∈ Finset.univ.filter (fun j : Fin p ↦ j.val < k.val), C j) = A k := by
      intro ⟨kv, hkv⟩
      induction kv with
      | zero =>
        have h0 : A ⟨0, hkv⟩ = ⊥ := by dsimp only [A]; simp
        rw [h0]; simp
      | succ kv ih =>
        have hfilt : Finset.univ.filter (fun j : Fin p ↦ j.val < kv + 1) =
            insert ⟨kv, by omega⟩ (Finset.univ.filter fun j : Fin p ↦ j.val < kv) := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Fin.ext_iff]; omega
        rw [hfilt, Finset.iSup_insert, ih (by omega)]
        exact hCsup ⟨kv, by omega⟩
    have hindep : ∀ x : Fin p → (Fin m → F), (∀ k, x k ∈ C k) →
        ∑ k, x k = 0 → ∀ k, x k = 0 := by
      intro x hx hsum k
      by_contra hne
      let Snz := Finset.univ.filter fun j : Fin p ↦ x j ≠ 0
      have hSnz : Snz.Nonempty := ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩⟩
      let k₀ := Snz.max' hSnz
      have hk₀_mem : k₀ ∈ Snz := Finset.max'_mem Snz hSnz
      have hsum_nz : ∑ j ∈ Snz, x j = 0 := by
        rw [← hsum]
        exact Finset.sum_subset (Finset.subset_univ Snz) fun j _ hj ↦ by
          by_contra h0; exact hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩)
      rw [← Finset.add_sum_erase _ _ hk₀_mem] at hsum_nz
      have herase : ∑ j ∈ Snz.erase k₀, x j ∈ A k₀.castSucc := by
        refine Submodule.sum_mem _ fun j hj ↦ ?_
        have hjne : j ≠ k₀ := Finset.ne_of_mem_erase hj
        have hjle : j ≤ k₀ := Finset.le_max' Snz j (Finset.mem_of_mem_erase hj)
        have hjlt : j < k₀ := lt_of_le_of_ne hjle hjne
        exact hA_mono (by simp only [Fin.le_def, Fin.val_succ, Fin.val_castSucc]; exact hjlt)
          (hCA j (hx j))
      have hk₀_in : x k₀ ∈ A k₀.castSucc := by
        have heq : x k₀ = -(∑ j ∈ Snz.erase k₀, x j) :=
          eq_neg_of_add_eq_zero_left hsum_nz
        rw [heq]; exact Submodule.neg_mem _ herase
      exact (Finset.mem_filter.mp hk₀_mem).2
        (Submodule.disjoint_def.mp (hCdisj k₀) _ (hx k₀) hk₀_in)
    let dC (k : Fin p) := Module.finrank F (C k)
    let bc (k : Fin p) : Module.Basis (Fin (dC k)) F (C k) := Module.finBasis F (C k)
    let ιC := Σ k : Fin p, Fin (dC k)
    let vfam : ιC → (Fin m → F) := fun ⟨k, j⟩ ↦ (bc k j : Fin m → F)
    have hli : LinearIndependent F vfam := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      have hsum0 : ∑ k : Fin p, ∑ j : Fin (dC k), c ⟨k, j⟩ • (bc k j : Fin m → F) = 0 := by
        rw [← Fintype.sum_sigma (fun x : ιC ↦ c x • vfam x)]
        exact hc
      have hzero_k := hindep
        (fun k ↦ ∑ j : Fin (dC k), c ⟨k, j⟩ • (bc k j : Fin m → F))
        (fun k ↦ Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (bc k j).2) hsum0
      rintro ⟨k, j⟩
      have hk0 : ∑ j' : Fin (dC k), c ⟨k, j'⟩ • bc k j' = 0 := by
        apply Subtype.ext; rw [Submodule.coe_sum, ZeroMemClass.coe_zero]; exact hzero_k k
      exact Fintype.linearIndependent_iff.mp (bc k).linearIndependent (fun j' ↦ c ⟨k, j'⟩) hk0 j
    have hspan_top : Submodule.span F (Set.range vfam) = ⊤ := by
      have htop := hspan_pref (Fin.last p)
      rw [hA_last] at htop
      rw [← htop]
      have hf : Finset.univ.filter (fun j : Fin p ↦ j.val < (Fin.last p).val) = Finset.univ := by
        ext j; simp
      rw [hf]
      apply le_antisymm
      · rw [Submodule.span_le]
        rintro _ ⟨⟨k, j⟩, rfl⟩
        exact Submodule.mem_iSup_of_mem k
          (Submodule.mem_iSup_of_mem (Finset.mem_univ _) (bc k j).2)
      · refine iSup₂_le fun k _ ↦ ?_
        rw [← Submodule.range_subtype (C k), LinearMap.range_eq_map,
          ← (bc k).span_eq, Submodule.map_span]
        refine Submodule.span_mono ?_
        rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
        exact ⟨⟨k, j⟩, rfl⟩
    let b_sig : Module.Basis ιC F (Fin m → F) := Module.Basis.mk hli hspan_top.ge
    have hcard_ιC : Fintype.card ιC = Module.finrank F (Fin m → F) :=
      (Module.finrank_eq_card_basis b_sig).symm
    let eqv : ιC ≃ Fin (Module.finrank F (Fin m → F)) := Fintype.equivFinOfCardEq hcard_ιC
    let bF := b_sig.reindex eqv
    let wF : Fin (Module.finrank F (Fin m → F)) → ℝ := fun idx ↦ ts (eqv.symm idx).1
    let G := filtrationOfBasis bF wF fun idx ↦ hts_Icc _
    have hadG : IsAdaptedBasis G bF wF :=
      isAdaptedBasis_filtrationOfBasis bF wF fun idx ↦ hts_Icc _
    have hG_eq_W₀ (r : ℝ) : G.sub r = W₀ r := by
      by_cases hlt : r < ts ⟨0, hp⟩
      · have hW0 : W₀ r = ⊥ := by
          have hF0 : (Fstar s).sub r = ⊥ := by
            rw [hsub r]
            have hempty : {v | ∃ i, w i ≤ r ∧ b i = v} = ∅ := by
              ext v; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists,
                not_and]
              intro i hi _
              have hmem : w i ∈ Set.range ts := by
                rw [Finset.range_orderEmbOfFin S rfl]
                exact Finset.mem_image_of_mem w (Finset.mem_univ i)
              obtain ⟨k, hk⟩ := hmem
              have hk0 : ts ⟨0, hp⟩ ≤ ts k :=
                ts.monotone (show (⟨0, hp⟩ : Fin p) ≤ k from Nat.zero_le _)
              linarith
            rw [hempty, Submodule.span_empty]
          ext u
          simp only [W₀, Submodule.mem_mk, AddSubmonoid.mem_mk, AddSubsemigroup.mem_mk,
            Set.mem_ofPred_eq, hF0, Submodule.mem_bot]
          constructor
          · intro hu; funext j; exact ι.injective (by simpa using congrFun hu j)
          · rintro rfl; funext j; exact map_zero ι
        have hG0 : G.sub r = ⊥ := by
          rw [filtrationOfBasis_sub]
          have hempty : {u | ∃ idx, wF idx ≤ r ∧ bF idx = u} = ∅ := by
            ext u; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists,
              not_and]
            intro idx hi _
            have hk0 : ts ⟨0, hp⟩ ≤ ts (eqv.symm idx).1 :=
              ts.monotone (show (⟨0, hp⟩ : Fin p) ≤ _ from Nat.zero_le _)
            linarith
          rw [hempty, Submodule.span_empty]
        rw [hW0, hG0]
      · push Not at hlt
        let K_le := Finset.univ.filter fun k : Fin p ↦ ts k ≤ r
        have hK_ne : K_le.Nonempty := ⟨⟨0, hp⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩⟩
        let k₀ := K_le.max' hK_ne
        have hk₀_le : ts k₀ ≤ r := (Finset.mem_filter.mp (Finset.max'_mem K_le hK_ne)).2
        have hk₀_iff (k : Fin p) : ts k ≤ r ↔ k.val < k₀.succ.val := by
          constructor
          · intro hk
            exact Nat.lt_succ_of_le
              (Finset.le_max' K_le k (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩))
          · intro hk; exact (ts.monotone (Nat.lt_succ_iff.mp hk)).trans hk₀_le
        have hW₀_eq : W₀ r = A k₀.succ := by
          have hAeq : A k₀.succ = W₀ (ts k₀) := by dsimp only [A]; simp
          rw [hAeq]
          ext u
          change (ι ∘ u) ∈ (Fstar s).sub r ↔ (ι ∘ u) ∈ (Fstar s).sub (ts k₀)
          rw [hsub r, hsub (ts k₀)]
          have hset : {v | ∃ i, w i ≤ r ∧ b i = v} = {v | ∃ i, w i ≤ ts k₀ ∧ b i = v} := by
            ext v; constructor
            · rintro ⟨i, hi, rfl⟩
              have hmem : w i ∈ Set.range ts := by
                rw [Finset.range_orderEmbOfFin S rfl]
                exact Finset.mem_image_of_mem w (Finset.mem_univ i)
              obtain ⟨k, hk⟩ := hmem
              exact ⟨i, hk ▸ ts.monotone (Nat.lt_succ_iff.mp ((hk₀_iff k).mp (hk.symm ▸ hi))), rfl⟩
            · rintro ⟨i, hi, rfl⟩; exact ⟨i, hi.trans hk₀_le, rfl⟩
          rw [hset]
        rw [hW₀_eq, ← hspan_pref k₀.succ, filtrationOfBasis_sub]
        change Submodule.span F {u | ∃ idx, ts (eqv.symm idx).1 ≤ r ∧ bF idx = u} = _
        apply le_antisymm
        · rw [Submodule.span_le]
          rintro _ ⟨idx, hidx, rfl⟩
          let q := eqv.symm idx
          have hq : bF idx = vfam q := by simp [bF, b_sig, q]
          rw [hq]
          exact Submodule.mem_iSup_of_mem q.1
            (Submodule.mem_iSup_of_mem
              (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hk₀_iff q.1).mp hidx⟩) (bc q.1 q.2).2)
        · refine iSup₂_le fun k hk ↦ ?_
          rw [← Submodule.range_subtype (C k), LinearMap.range_eq_map,
            ← (bc k).span_eq, Submodule.map_span]
          refine Submodule.span_mono ?_
          rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
          refine ⟨eqv ⟨k, j⟩, ?_, ?_⟩
          · simpa using (hk₀_iff k).mpr (Finset.mem_filter.mp hk).2
          · simp [bF, b_sig, vfam]
    refine ⟨G, fun t u hu ↦ by rw [hG_eq_W₀ t] at hu; exact hu, ?_⟩
    rw [G.l1Norm_eq_sum hadG, (Fstar s).l1Norm_eq_sum ⟨hw, hsub⟩]
    have hdim_eq : Module.finrank F (Fin m → F) = Module.finrank K (Fin m → K) := by
      simp
    let wK' : Fin (Module.finrank F (Fin m → F)) → ℝ := fun i ↦ w (Fin.cast hdim_eq i)
    have hsum_w : ∑ i : Fin (Module.finrank K (Fin m → K)), w i =
        ∑ i : Fin (Module.finrank F (Fin m → F)), wK' i :=
      (Equiv.sum_comp (finCongr hdim_eq) w).symm
    rw [hsum_w]
    refine sum_comp_eq_of_card_le_eq (fun r ↦ ?_) id
    have h1 := finrank_sub_eq_card_le hadG r
    have h2 := finrank_sub_eq_card_le ⟨hw, hsub⟩ r
    have h3 : (Finset.univ.filter fun i ↦ wK' i ≤ r).card =
        (Finset.univ.filter fun i ↦ w i ≤ r).card := by
      have hcard := Fintype.card_congr
        ((finCongr hdim_eq).subtypeEquiv fun _ ↦ Iff.rfl :
          {i // wK' i ≤ r} ≃ {i // w i ≤ r})
      simpa only [Fintype.card_subtype] using hcard
    rw [← h1, h3, ← h2, hG_eq_W₀ r, hdimW₀ r]
  choose G hGmem hGl1 using hdesc_ex
  have hGval : IsValidFiltration T G := by
    intro t ht x hx
    apply ι.injective
    rw [map_zero]
    have hcomm : ι (T x) = TK (fun s ↦ ι ∘ x s) := by
      conv_lhs => rw [← tensorOfArray_arrayOfTensor T]
      simp only [TK, baseChangeTensor_apply, tensorOfArray_apply, map_sum, map_mul, map_prod]
      rfl
    rw [hcomm]
    exact hFstar.1 t ht (fun s ↦ ι ∘ x s) fun s ↦ hGmem s (t s) (x s) (hx s)
  obtain ⟨F_sr, hF_sr_val, hF_sr_l1⟩ := exists_valid_filtration_l1_le_sliceRank TK
  have hreal : 2 * (sliceRank T : ℝ) ≤ 3 * (algClosureSliceRank T : ℝ) := by
    calc 2 * (sliceRank T : ℝ)
        ≤ 3 * ∑ s : Fin 3, (G s).l1Norm := two_mul_sliceRank_le_three_mul_l1Norm T hGval
      _ = 3 * ∑ s : Fin 3, (Fstar s).l1Norm := by simp_rw [hGl1]
      _ ≤ 3 * ∑ s : Fin 3, (F_sr s).l1Norm :=
          mul_le_mul_of_nonneg_left (hFstar.2.1 F_sr hF_sr_val) (by norm_num)
      _ ≤ 3 * (algClosureSliceRank T : ℝ) := by
          rw [algClosureSliceRank_eq]
          exact mul_le_mul_of_nonneg_left hF_sr_l1 (by norm_num)
  exact_mod_cast hreal

end MainDescentTheorem

end Papers.arxiv_2210_01183
