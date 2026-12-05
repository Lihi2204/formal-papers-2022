module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juhi Jaiswal, Thomas Berger, Nutan Kumar
   Tomar, "Partial impulse observability of linear descriptor systems", arXiv:2201.07575v1,
   https://arxiv.org/abs/2201.07575, DOI: https://doi.org/10.1016/j.sysconle.2022.105352.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Matrix.Block
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Papers.arxiv_2201_07575.Defs
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Matrix Rank Lemmas, Second Wong Sequence, and Block-Bidiagonal Equivalences

This module formalizes the linear-algebraic lemmas, the second Wong sequence, the block-bidiagonal
matrices $\mathcal{F}_l$ and $\mathcal{F}_{l,L}$, and the purely algebraic equivalences of
Theorem 2 (`(b) ↔ (c) ↔ (d)`) together with Remarks 5 and 6 from Jaiswal, Berger, and Tomar
(`arXiv:2201.07575v1`), proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2201_07575.rank_map_complex`: Rank invariance under $\mathbb{R} \hookrightarrow
  \mathbb{C}$.
- `Papers.arxiv_2201_07575.rank_fromRows_eq_left_iff_ker_le`: Lemma 2,
  $\mathrm{rank}\,[X^\top, Y^\top]^\top = \mathrm{rank}\,X \iff \ker X \subseteq \ker Y$.
- `rank_fromBlocks_zero_left_of_fullRowRank_or_fullColRank`: Lemma 3, rank additivity for block
  upper-triangular matrices.
- `Papers.arxiv_2201_07575.wongSeq` and `Papers.arxiv_2201_07575.wongLimit`: The second Wong
  sequence $\mathcal{W}^i_{[E,A]}$ and its limit $\mathcal{W}^*_{[E,A]}$ (Definition 3,
  ), with stabilization by step $n$.
- `Papers.arxiv_2201_07575.exists_counterexample_wongSeqLiteral`: Counterexample witnessing the
  typographical swap of $E$ and $A$ in the printed formula of Definition 3 (`main.tex:222`).
- `Papers.arxiv_2201_07575.blockBidiag`, `Papers.arxiv_2201_07575.blockMatF`, and
  `Papers.arxiv_2201_07575.blockMatFL`: The block-bidiagonal matrices $\mathcal{F}_l$ and
  $\mathcal{F}_{l,L}$ (`main.tex:411-435`).
- `Papers.arxiv_2201_07575.rank_blockMatF_eq_rank_blockMatFL_iff_ker`: Equation (28).
- `Papers.arxiv_2201_07575.WongCondition` and
  `Papers.arxiv_2201_07575.rank_blockMatF_forall_iff_succ_iff_wongCondition`: Equivalence of
  statements (b), (c), and (d) of Theorem 2.
- `Papers.arxiv_2201_07575.wongCondition_one_iff`: Remark 5.
- `Papers.arxiv_2201_07575.wongCondition_iff_rank_blockMatF_of_wongSeq_eq` and
  `Papers.arxiv_2201_07575.not_rem7_literal`: Remark 6, sharp $(s + 1)$-block
  characterization and counterexample refuting the literal $s$-block claim.

## Source correspondence

- `main.tex:206-225`: Lemmas 2–3 and
  Definition 3.
- `main.tex:242-250`: Section 3 example used for the literal-Wong counterexample.
- `main.tex:411-439`, `main.tex:540-589`: Block matrices $\mathcal{F}_l, \mathcal{F}_{l,L}$,
  algebraic
  equivalences of Theorem 2, and Remarks 5–6.

## Source notes

1. Definition 3 (`main.tex:222`) prints $\mathcal{W}^{i+1}_{[E,A]} = A^{-1}(E\mathcal{W}^i_{[E,A]})$
   with $E$ and $A$ transposed relative to Berger–Ilchmann–Trenn (2012) and the paper's own proof
   of Theorem 2 (`main.tex:567-575`). We formalize the standard second Wong sequence `wongSeq`
   ($E^{-1}(A\mathcal{W}^i)$) and refute the literal formula in
   `exists_counterexample_wongSeqLiteral`.
2. Remark 6 (`main.tex:588`) states that $n + 1$ in Theorem 2(c) can be replaced by the least
   positive integer $s$ with $\mathcal{W}^{s+1}_{[\bar{E},\bar{A}]} =
   \mathcal{W}^s_{[\bar{E},\bar{A}]}$. The sharp replacement is $s + 1$
   (`wongCondition_iff_rank_blockMatF_of_wongSeq_eq`); the literal $s$-block claim fails
   (`not_rem7_literal`).
-/

public section

namespace Papers.arxiv_2201_07575

open Matrix Submodule
open scoped BigOperators

/-! ### Rank invariance under real-to-complex cast -/

/-- Mapping a real matrix entrywise via `Complex.ofReal : ℝ → ℂ` preserves its rank. -/
theorem rank_map_complex {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) :
    (M.map Complex.ofReal).rank = M.rank :=
  Matrix.rank_map M Complex.ofRealHom

/-! ### Basic matrix rank lemmas (Lemmas 2 and 3) -/

private theorem ker_fromRows_mulVecLin {K : Type*} [Field K] {α β γ : Type*} [Fintype γ]
    (X : Matrix α γ K) (Y : Matrix β γ K) :
    LinearMap.ker (Matrix.fromRows X Y).mulVecLin =
      LinearMap.ker X.mulVecLin ⊓ LinearMap.ker Y.mulVecLin := by
  ext v
  simp only [LinearMap.mem_ker, Submodule.mem_inf, Matrix.mulVecLin_apply]
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · ext i; simpa [Matrix.fromRows_mulVec] using congr_fun h (Sum.inl i)
    · ext j; simpa [Matrix.fromRows_mulVec] using congr_fun h (Sum.inr j)
  · rintro ⟨hX, hY⟩
    ext k
    cases k with
    | inl i => simpa [Matrix.fromRows_mulVec] using congr_fun hX i
    | inr j => simpa [Matrix.fromRows_mulVec] using congr_fun hY j

/-- Lemma 2: Stacking rows `Y` below `X` preserves rank if and only if
$\ker X \subseteq \ker Y$. -/
theorem rank_fromRows_eq_left_iff_ker_le {K : Type*} [Field K] {m₁ m₂ n : ℕ}
    (X : Matrix (Fin m₁) (Fin n) K) (Y : Matrix (Fin m₂) (Fin n) K) :
    (Matrix.fromRows X Y).rank = X.rank ↔
      LinearMap.ker X.mulVecLin ≤ LinearMap.ker Y.mulVecLin := by
  have hker := ker_fromRows_mulVecLin X Y
  have hle : LinearMap.ker (Matrix.fromRows X Y).mulVecLin ≤ LinearMap.ker X.mulVecLin := by
    rw [hker]; exact inf_le_left
  have hrnXY := LinearMap.finrank_range_add_finrank_ker (Matrix.fromRows X Y).mulVecLin
  have hrnX := LinearMap.finrank_range_add_finrank_ker X.mulVecLin
  change (Matrix.fromRows X Y).rank +
      Module.finrank K (LinearMap.ker (Matrix.fromRows X Y).mulVecLin) =
      Module.finrank K (Fin n → K) at hrnXY
  change X.rank + Module.finrank K (LinearMap.ker X.mulVecLin) =
      Module.finrank K (Fin n → K) at hrnX
  constructor
  · intro hrank
    have heq := Submodule.eq_of_le_of_finrank_eq hle (by omega)
    rw [hker] at heq
    exact inf_eq_left.mp heq
  · intro hsub
    have heq : LinearMap.ker (Matrix.fromRows X Y).mulVecLin = LinearMap.ker X.mulVecLin := by
      rw [hker, inf_eq_left.mpr hsub]
    rw [heq] at hrnXY
    omega

/-- Lemma 3: For a block upper-triangular matrix
$\begin{bmatrix} X & W \\ 0 & Y \end{bmatrix}$, if $X$ has full row rank or $Y$ has full column
rank, then its rank equals $\mathrm{rank}\,X + \mathrm{rank}\,Y$. -/
theorem rank_fromBlocks_zero_left_of_fullRowRank_or_fullColRank {K : Type*} [Field K]
    {m₁ m₂ n₁ n₂ : ℕ}
    (X : Matrix (Fin m₁) (Fin n₁) K) (W : Matrix (Fin m₁) (Fin n₂) K)
    (Y : Matrix (Fin m₂) (Fin n₂) K)
    (h : X.rank = m₁ ∨ Y.rank = n₂) :
    (Matrix.fromBlocks X W 0 Y).rank = X.rank + Y.rank := by
  let M := Matrix.fromBlocks X W (0 : Matrix (Fin m₂) (Fin n₁) K) Y
  have hblk : ∀ w : Fin n₁ ⊕ Fin n₂ → K,
      M *ᵥ w = Sum.elim (X *ᵥ (w ∘ Sum.inl) + W *ᵥ (w ∘ Sum.inr)) (Y *ᵥ (w ∘ Sum.inr)) := by
    intro w
    simpa [M] using Matrix.fromBlocks_mulVec X W (0 : Matrix (Fin m₂) (Fin n₁) K) Y w
  change Module.finrank K (LinearMap.range M.mulVecLin) = X.rank + Y.rank
  rcases h with hX | hY
  · have hrangeX : LinearMap.range X.mulVecLin = ⊤ := by
      refine Submodule.eq_top_of_finrank_eq ?_
      change X.rank = Module.finrank K (Fin m₁ → K)
      simp [hX]
    let e : (Fin m₁ ⊕ Fin m₂ → K) ≃ₗ[K] (Fin m₁ → K) × (Fin m₂ → K) :=
      LinearEquiv.sumArrowLequivProdArrow (Fin m₁) (Fin m₂) K K
    have hmap : (LinearMap.range M.mulVecLin).map (e : _ →ₗ[K] _) =
        (⊤ : Submodule K (Fin m₁ → K)).prod (LinearMap.range Y.mulVecLin) := by
      ext ⟨z₁, z₂⟩
      simp only [Submodule.mem_map, LinearMap.mem_range, Submodule.mem_prod, Submodule.mem_top,
        true_and]
      constructor
      · rintro ⟨_, ⟨w, rfl⟩, hz⟩
        refine ⟨w ∘ Sum.inr, ?_⟩
        have h2 : (e (M.mulVecLin w)).2 = z₂ := congr_arg Prod.snd hz
        rw [← h2]
        ext j
        change (Y *ᵥ (w ∘ Sum.inr)) j = (M *ᵥ w) (Sum.inr j)
        rw [hblk w]
        rfl
      · rintro ⟨v, hv⟩
        have hmem : z₁ - W *ᵥ v ∈ LinearMap.range X.mulVecLin := by rw [hrangeX]; trivial
        rcases hmem with ⟨u, hu⟩
        refine ⟨M.mulVecLin (Sum.elim u v), ⟨Sum.elim u v, rfl⟩, ?_⟩
        ext i
        · change (M *ᵥ Sum.elim u v) (Sum.inl i) = z₁ i
          rw [hblk (Sum.elim u v)]
          simp only [Sum.elim_inl, Sum.elim_comp_inl, Sum.elim_comp_inr, Pi.add_apply]
          have hui : (X *ᵥ u) i = z₁ i - (W *ᵥ v) i := congr_fun hu i
          rw [hui, sub_add_cancel]
        · change (M *ᵥ Sum.elim u v) (Sum.inr i) = z₂ i
          rw [hblk (Sum.elim u v)]
          exact congr_fun hv i
    have hfin := LinearEquiv.finrank_map_eq e (LinearMap.range M.mulVecLin)
    let eProd :
        ((⊤ : Submodule K (Fin m₁ → K)).prod (LinearMap.range Y.mulVecLin)) ≃ₗ[K]
          (⊤ : Submodule K (Fin m₁ → K)) × (LinearMap.range Y.mulVecLin) :=
      { toFun := fun x ↦ (⟨x.1.1, x.2.1⟩, ⟨x.1.2, x.2.2⟩)
        invFun := fun x ↦ ⟨(x.1.1, x.2.1), x.1.2, x.2.2⟩
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    rw [hmap, LinearEquiv.finrank_eq eProd, Module.finrank_prod] at hfin
    rw [← hfin, finrank_top, Module.finrank_pi, Fintype.card_fin, hX]
    rfl
  · have hkerY : LinearMap.ker Y.mulVecLin = ⊥ := by
      have hrnY := LinearMap.finrank_range_add_finrank_ker Y.mulVecLin
      have hcard : Module.finrank K (Fin n₂ → K) = n₂ := by simp
      have hfin0 : Module.finrank K (LinearMap.ker Y.mulVecLin) = 0 := by
        change Y.rank + Module.finrank K (LinearMap.ker Y.mulVecLin) =
          Module.finrank K (Fin n₂ → K) at hrnY
        omega
      exact Submodule.finrank_eq_zero.mp hfin0
    have hkerM_iff : ∀ w : Fin n₁ ⊕ Fin n₂ → K,
        w ∈ LinearMap.ker M.mulVecLin ↔
          w ∘ Sum.inl ∈ LinearMap.ker X.mulVecLin ∧ w ∘ Sum.inr = 0 := by
      intro w
      simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply, hblk w]
      constructor
      · intro hw
        have h2 : Y *ᵥ (w ∘ Sum.inr) = 0 := by
          ext j; simpa using congr_fun hw (Sum.inr j)
        have hrin : w ∘ Sum.inr = 0 := by
          have hmem : w ∘ Sum.inr ∈ LinearMap.ker Y.mulVecLin := h2
          rwa [hkerY, Submodule.mem_bot] at hmem
        have h1 : X *ᵥ (w ∘ Sum.inl) = 0 := by
          ext i; simpa [hrin] using congr_fun hw (Sum.inl i)
        exact ⟨h1, hrin⟩
      · rintro ⟨h1, h2⟩
        ext k
        cases k with
        | inl i => simp [h1, h2]
        | inr j => simp [h2]
    let eKer : LinearMap.ker M.mulVecLin ≃ₗ[K] LinearMap.ker X.mulVecLin :=
      { toFun := fun w ↦ ⟨w.1 ∘ Sum.inl, ((hkerM_iff w.1).mp w.2).1⟩
        invFun := fun u ↦ ⟨Sum.elim u.1 0, (hkerM_iff (Sum.elim u.1 0)).mpr ⟨u.2, rfl⟩⟩
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl
        left_inv := fun w ↦ by
          ext k
          cases k with
          | inl i => rfl
          | inr j => exact (congr_fun ((hkerM_iff w.1).mp w.2).2 j).symm
        right_inv := fun _ ↦ rfl }
    have hfinKer := LinearEquiv.finrank_eq eKer
    have hrnM := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
    have hrnX := LinearMap.finrank_range_add_finrank_ker X.mulVecLin
    have hcardM : Module.finrank K (Fin n₁ ⊕ Fin n₂ → K) = n₁ + n₂ := by
      simp [Fintype.card_sum]
    have hcardX : Module.finrank K (Fin n₁ → K) = n₁ := by simp
    rw [hfinKer, hcardM] at hrnM
    rw [hcardX] at hrnX
    change X.rank + Module.finrank K (LinearMap.ker X.mulVecLin) = n₁ at hrnX
    omega

/-! ### Definition 3: Second Wong sequence -/

/-- The second Wong sequence $\mathcal{W}^i_{[E,A]}$ associated with matrices
$E, A \in K^{\alpha \times n}$ (Definition 3, , Berger–Ilchmann–Trenn 2012):
$\mathcal{W}^0_{[E,A]} = \{0\}$ and $\mathcal{W}^{i+1}_{[E,A]} = E^{-1}(A\mathcal{W}^i_{[E,A]})$. -/
def wongSeq {K : Type*} [Field K] {α : Type*} {n : ℕ}
    (E A : Matrix α (Fin n) K) : ℕ → Submodule K (Fin n → K)
  | 0 => ⊥
  | i + 1 => (Submodule.map A.mulVecLin (wongSeq E A i)).comap E.mulVecLin

@[simp]
theorem wongSeq_zero {K : Type*} [Field K] {α : Type*} {n : ℕ}
    (E A : Matrix α (Fin n) K) :
    wongSeq E A 0 = ⊥ := by rfl

@[simp]
theorem wongSeq_succ {K : Type*} [Field K] {α : Type*} {n : ℕ}
    (E A : Matrix α (Fin n) K) (i : ℕ) :
    wongSeq E A (i + 1) = (Submodule.map A.mulVecLin (wongSeq E A i)).comap E.mulVecLin := by rfl

/-- The first Wong subspace is $\mathcal{W}^1_{[E,A]} = \ker E$. -/
theorem wongSeq_one {K : Type*} [Field K] {α : Type*} {n : ℕ}
    (E A : Matrix α (Fin n) K) :
    wongSeq E A 1 = LinearMap.ker E.mulVecLin := by
  simp [wongSeq_succ, Submodule.comap_bot]

/-- The limit $\mathcal{W}^*_{[E,A]} = \bigcup_{i \in \mathbb{N}} \mathcal{W}^i_{[E,A]}$ of the
second Wong sequence (Definition 3, ). -/
def wongLimit {K : Type*} [Field K] {α : Type*} {n : ℕ}
    (E A : Matrix α (Fin n) K) : Submodule K (Fin n → K) :=
  ⨆ i : ℕ, wongSeq E A i

theorem wongLimit_def {K : Type*} [Field K] {α : Type*} {n : ℕ}
    (E A : Matrix α (Fin n) K) :
    wongLimit E A = ⨆ i : ℕ, wongSeq E A i := by rfl

/-- The second Wong sequence is nondecreasing: $\mathcal{W}^i_{[E,A]} \subseteq
\mathcal{W}^j_{[E,A]}$ for $i \le j$. -/
theorem wongSeq_mono {K : Type*} [Field K] {α : Type*} {n : ℕ}
    (E A : Matrix α (Fin n) K) : Monotone (wongSeq E A) := by
  refine monotone_nat_of_le_succ fun i ↦ ?_
  induction i with
  | zero => exact bot_le
  | succ i ih => exact Submodule.comap_mono (Submodule.map_mono ih)

/-- Each step of the Wong sequence is contained in its limit $\mathcal{W}^*_{[E,A]}$. -/
theorem wongSeq_le_wongLimit {K : Type*} [Field K] {α : Type*} {n : ℕ}
    (E A : Matrix α (Fin n) K) (i : ℕ) :
    wongSeq E A i ≤ wongLimit E A :=
  le_iSup (wongSeq E A) i

/-- Once the Wong sequence stabilizes ($\mathcal{W}^{k+1}_{[E,A]} = \mathcal{W}^k_{[E,A]}$), it
remains constant for all subsequent indices. -/
theorem wongSeq_eq_of_eq {K : Type*} [Field K] {α : Type*} {n : ℕ}
    (E A : Matrix α (Fin n) K) {k : ℕ}
    (hk : wongSeq E A (k + 1) = wongSeq E A k) (j : ℕ) :
    wongSeq E A (k + j) = wongSeq E A k := by
  induction j with
  | zero => simp
  | succ j ih => rw [← Nat.add_assoc, wongSeq_succ, ih, ← wongSeq_succ, hk]

/-- If $\mathcal{W}^{k+1}_{[E,A]} = \mathcal{W}^k_{[E,A]}$, then
$\mathcal{W}^*_{[E,A]} = \mathcal{W}^k_{[E,A]}$. -/
theorem wongLimit_eq_wongSeq_of_eq {K : Type*} [Field K] {α : Type*} {n : ℕ}
    (E A : Matrix α (Fin n) K) {k : ℕ}
    (hk : wongSeq E A (k + 1) = wongSeq E A k) :
    wongLimit E A = wongSeq E A k := by
  refine le_antisymm ?_ (wongSeq_le_wongLimit E A k)
  refine iSup_le fun i ↦ ?_
  rcases le_or_gt i k with hik | hik
  · exact wongSeq_mono E A hik
  · have h := wongSeq_eq_of_eq E A hk (i - k)
    rw [Nat.add_sub_of_le (le_of_lt hik)] at h
    rw [h]

/-- In dimension $n$, the second Wong sequence stabilizes by step $n$:
$\mathcal{W}^{n+1}_{[E,A]} = \mathcal{W}^n_{[E,A]}$. -/
theorem wongSeq_stabilizes_le_n {K : Type*} [Field K] {α : Type*} {n : ℕ}
    (E A : Matrix α (Fin n) K) :
    wongSeq E A (n + 1) = wongSeq E A n := by
  by_contra hne
  have hlt : ∀ k ≤ n, wongSeq E A k < wongSeq E A (k + 1) := by
    intro k hk
    refine lt_of_le_of_ne (wongSeq_mono E A (Nat.le_succ k)) fun heq ↦ ?_
    have h1 := wongSeq_eq_of_eq E A heq.symm (n + 1 - k)
    rw [Nat.add_sub_of_le (Nat.le_succ_of_le hk)] at h1
    have h2 := wongSeq_eq_of_eq E A heq.symm (n - k)
    rw [Nat.add_sub_of_le hk] at h2
    exact hne (h1.trans h2.symm)
  have hdim : ∀ k ≤ n + 1, k ≤ Module.finrank K (wongSeq E A k) := by
    intro k
    induction k with
    | zero => intro _; exact Nat.zero_le _
    | succ k ih =>
      intro hk
      have hk' : k ≤ n := Nat.le_of_succ_le_succ hk
      have hstep := Submodule.finrank_lt_finrank_of_lt (hlt k hk')
      have hprev := ih (Nat.le_succ_of_le hk')
      omega
  have hbound : Module.finrank K (wongSeq E A (n + 1)) ≤ n := by
    simpa using Submodule.finrank_le (wongSeq E A (n + 1))
  have hge := hdim (n + 1) (le_refl _)
  omega

/-- The limit of the second Wong sequence equals its $n$-th term:
$\mathcal{W}^*_{[E,A]} = \mathcal{W}^n_{[E,A]}$. -/
theorem wongLimit_eq_wongSeq_n {K : Type*} [Field K] {α : Type*} {n : ℕ}
    (E A : Matrix α (Fin n) K) :
    wongLimit E A = wongSeq E A n :=
  wongLimit_eq_wongSeq_of_eq E A (wongSeq_stabilizes_le_n E A)

/-! ### Augmented matrices and block-bidiagonal matrices $\mathcal{F}_l, \mathcal{F}_{l,L}$ -/

/-- The augmented matrix $\bar{E} = \begin{bmatrix} E \\ 0 \end{bmatrix}$ (`main.tex:234, 412`). -/
def barE {K : Type*} [Zero K] {m n p : ℕ} (E : Matrix (Fin m) (Fin n) K) :
    Matrix (Fin m ⊕ Fin p) (Fin n) K :=
  Matrix.fromRows E 0

theorem barE_def {K : Type*} [Zero K] {m n p : ℕ} (E : Matrix (Fin m) (Fin n) K) :
    barE (p := p) E = Matrix.fromRows E 0 := by rfl

@[simp]
theorem barE_inl {K : Type*} [Zero K] {m n p : ℕ} (E : Matrix (Fin m) (Fin n) K)
    (i : Fin m) (j : Fin n) : barE (p := p) E (Sum.inl i) j = E i j := by rfl

@[simp]
theorem barE_inr {K : Type*} [Zero K] {m n p : ℕ} (E : Matrix (Fin m) (Fin n) K)
    (i : Fin p) (j : Fin n) : barE (p := p) E (Sum.inr i) j = 0 := by rfl

/-- The augmented matrix $\bar{A} = \begin{bmatrix} A \\ C \end{bmatrix}$ (`main.tex:234, 412`). -/
def barA {K : Type*} {m n p : ℕ}
    (A : Matrix (Fin m) (Fin n) K) (C : Matrix (Fin p) (Fin n) K) :
    Matrix (Fin m ⊕ Fin p) (Fin n) K :=
  Matrix.fromRows A C

theorem barA_def {K : Type*} {m n p : ℕ}
    (A : Matrix (Fin m) (Fin n) K) (C : Matrix (Fin p) (Fin n) K) :
    barA A C = Matrix.fromRows A C := by rfl

@[simp]
theorem barA_inl {K : Type*} {m n p : ℕ}
    (A : Matrix (Fin m) (Fin n) K) (C : Matrix (Fin p) (Fin n) K)
    (i : Fin m) (j : Fin n) : barA A C (Sum.inl i) j = A i j := by rfl

@[simp]
theorem barA_inr {K : Type*} {m n p : ℕ}
    (A : Matrix (Fin m) (Fin n) K) (C : Matrix (Fin p) (Fin n) K)
    (i : Fin p) (j : Fin n) : barA A C (Sum.inr i) j = C i j := by rfl

/-- The extended matrix $\bar{E}_1 = \begin{bmatrix} \bar{E} \\ 0 \end{bmatrix}$
(`main.tex:412`). -/
def barE₁ {K : Type*} [Zero K] {m n p r : ℕ} (E : Matrix (Fin m) (Fin n) K) :
    Matrix ((Fin m ⊕ Fin p) ⊕ Fin r) (Fin n) K :=
  Matrix.fromRows (barE (p := p) E) 0

theorem barE₁_def {K : Type*} [Zero K] {m n p r : ℕ} (E : Matrix (Fin m) (Fin n) K) :
    barE₁ (p := p) (r := r) E = Matrix.fromRows (barE (p := p) E) 0 := by rfl

@[simp]
theorem barE₁_inl {K : Type*} [Zero K] {m n p r : ℕ} (E : Matrix (Fin m) (Fin n) K)
    (i : Fin m ⊕ Fin p) (j : Fin n) :
    barE₁ (p := p) (r := r) E (Sum.inl i) j = barE (p := p) E i j := by rfl

@[simp]
theorem barE₁_inr {K : Type*} [Zero K] {m n p r : ℕ} (E : Matrix (Fin m) (Fin n) K)
    (i : Fin r) (j : Fin n) :
    barE₁ (p := p) (r := r) E (Sum.inr i) j = 0 := by rfl

/-- The extended matrix $\bar{A}_1 = \begin{bmatrix} \bar{A} \\ L \end{bmatrix}$
(`main.tex:412`). -/
def barA₁ {K : Type*} {m n p r : ℕ}
    (A : Matrix (Fin m) (Fin n) K) (C : Matrix (Fin p) (Fin n) K)
    (L : Matrix (Fin r) (Fin n) K) :
    Matrix ((Fin m ⊕ Fin p) ⊕ Fin r) (Fin n) K :=
  Matrix.fromRows (barA A C) L

theorem barA₁_def {K : Type*} {m n p r : ℕ}
    (A : Matrix (Fin m) (Fin n) K) (C : Matrix (Fin p) (Fin n) K)
    (L : Matrix (Fin r) (Fin n) K) :
    barA₁ A C L = Matrix.fromRows (barA A C) L := by rfl

@[simp]
theorem barA₁_inl {K : Type*} {m n p r : ℕ}
    (A : Matrix (Fin m) (Fin n) K) (C : Matrix (Fin p) (Fin n) K)
    (L : Matrix (Fin r) (Fin n) K) (i : Fin m ⊕ Fin p) (j : Fin n) :
    barA₁ A C L (Sum.inl i) j = barA A C i j := by rfl

@[simp]
theorem barA₁_inr {K : Type*} {m n p r : ℕ}
    (A : Matrix (Fin m) (Fin n) K) (C : Matrix (Fin p) (Fin n) K)
    (L : Matrix (Fin r) (Fin n) K) (i : Fin r) (j : Fin n) :
    barA₁ A C L (Sum.inr i) j = L i j := by rfl

/-- The $l \times l$ block-bidiagonal matrix with $M_1$ on the block diagonal and $M_2$ on the
first block superdiagonal (`main.tex:413-435`). -/
def blockBidiag {K : Type*} [Zero K] {α β : Type*}
    (M₁ M₂ : Matrix α β K) (l : ℕ) : Matrix (Fin l × α) (Fin l × β) K :=
  fun p q ↦
    if p.1 = q.1 then M₁ p.2 q.2
    else if q.1.1 = p.1.1 + 1 then M₂ p.2 q.2
    else 0

theorem blockBidiag_def {K : Type*} [Zero K] {α β : Type*}
    (M₁ M₂ : Matrix α β K) (l : ℕ) :
    blockBidiag M₁ M₂ l = fun p q ↦
      if p.1 = q.1 then M₁ p.2 q.2
      else if q.1.1 = p.1.1 + 1 then M₂ p.2 q.2
      else 0 := by rfl

@[simp]
theorem blockBidiag_apply {K : Type*} [Zero K] {α β : Type*}
    (M₁ M₂ : Matrix α β K) (l : ℕ) (p : Fin l × α) (q : Fin l × β) :
    blockBidiag M₁ M₂ l p q =
      if p.1 = q.1 then M₁ p.2 q.2
      else if q.1.1 = p.1.1 + 1 then M₂ p.2 q.2
      else 0 := by rfl

/-- The block-bidiagonal matrix $\mathcal{F}_l$ (`main.tex:413-423`). -/
def blockMatF {K : Type*} [Zero K] {m n p : ℕ}
    (E A : Matrix (Fin m) (Fin n) K) (C : Matrix (Fin p) (Fin n) K) (l : ℕ) :
    Matrix (Fin l × (Fin m ⊕ Fin p)) (Fin l × Fin n) K :=
  blockBidiag (barE (p := p) E) (barA A C) l

theorem blockMatF_def {K : Type*} [Zero K] {m n p : ℕ}
    (E A : Matrix (Fin m) (Fin n) K) (C : Matrix (Fin p) (Fin n) K) (l : ℕ) :
    blockMatF E A C l = blockBidiag (barE (p := p) E) (barA A C) l := by rfl

/-- The extended block-bidiagonal matrix $\mathcal{F}_{l,L}$ (`main.tex:424-435`). -/
def blockMatFL {K : Type*} [Zero K] {m n p r : ℕ}
    (E A : Matrix (Fin m) (Fin n) K) (C : Matrix (Fin p) (Fin n) K)
    (L : Matrix (Fin r) (Fin n) K) (l : ℕ) :
    Matrix (Fin l × ((Fin m ⊕ Fin p) ⊕ Fin r)) (Fin l × Fin n) K :=
  blockBidiag (barE₁ (p := p) (r := r) E) (barA₁ A C L) l

theorem blockMatFL_def {K : Type*} [Zero K] {m n p r : ℕ}
    (E A : Matrix (Fin m) (Fin n) K) (C : Matrix (Fin p) (Fin n) K)
    (L : Matrix (Fin r) (Fin n) K) (l : ℕ) :
    blockMatFL E A C L l = blockBidiag (barE₁ (p := p) (r := r) E) (barA₁ A C L) l := by rfl

/-- Action of `blockBidiag M₁ M₂ l` on a block vector `v : Fin l × β → K`. -/
theorem blockBidiag_mulVec {K : Type*} [Semiring K] {α β : Type*} [Fintype β]
    (M₁ M₂ : Matrix α β K) (l : ℕ) (v : Fin l × β → K) (i : Fin l) (a : α) :
    (blockBidiag M₁ M₂ l *ᵥ v) (i, a) =
      if h : i.1 + 1 < l then
        (M₁ *ᵥ (fun b ↦ v (i, b)) + M₂ *ᵥ (fun b ↦ v (⟨i.1 + 1, h⟩, b))) a
      else
        (M₁ *ᵥ (fun b ↦ v (i, b))) a := by
  have hsum : (blockBidiag M₁ M₂ l *ᵥ v) (i, a) =
      ∑ j : Fin l, ∑ b : β, blockBidiag M₁ M₂ l (i, a) (j, b) * v (j, b) := by
    simpa [Matrix.mulVec, dotProduct] using
      (Fintype.sum_prod_type (fun q : Fin l × β ↦ blockBidiag M₁ M₂ l (i, a) q * v q))
  rw [hsum]
  split_ifs with h
  · let i' : Fin l := ⟨i.1 + 1, h⟩
    have hne : i ≠ i' := fun heq ↦ by
      have hval := congr_arg Fin.val heq
      dsimp [i'] at hval
      omega
    have hsplit : ∑ j : Fin l, ∑ b : β, blockBidiag M₁ M₂ l (i, a) (j, b) * v (j, b) =
        (∑ b : β, blockBidiag M₁ M₂ l (i, a) (i, b) * v (i, b)) +
        (∑ b : β, blockBidiag M₁ M₂ l (i, a) (i', b) * v (i', b)) := by
      rw [Finset.sum_eq_add i i' hne]
      · intro j _ ⟨hji, hji'⟩
        apply Finset.sum_eq_zero
        intro b _
        have h1 : i ≠ j := Ne.symm hji
        have h2 : j.1 ≠ i.1 + 1 := fun hval ↦ hji' (Fin.ext hval)
        simp [blockBidiag_apply, h1, h2]
      · intro hi; exact (hi (Finset.mem_univ _)).elim
      · intro hi'; exact (hi' (Finset.mem_univ _)).elim
    rw [hsplit]
    have hdiag : ∑ b : β, blockBidiag M₁ M₂ l (i, a) (i, b) * v (i, b) =
        (M₁ *ᵥ (fun b ↦ v (i, b))) a := by
      simp [blockBidiag_apply, Matrix.mulVec, dotProduct]
    have hsup : ∑ b : β, blockBidiag M₁ M₂ l (i, a) (i', b) * v (i', b) =
        (M₂ *ᵥ (fun b ↦ v (i', b))) a := by
      simp [blockBidiag_apply, hne, i', Matrix.mulVec, dotProduct]
    rw [hdiag, hsup, Pi.add_apply]
  · rw [Finset.sum_eq_single i]
    · simp [blockBidiag_apply, Matrix.mulVec, dotProduct]
    · intro j _ hji
      apply Finset.sum_eq_zero
      intro b _
      have h1 : i ≠ j := Ne.symm hji
      have h2 : j.1 ≠ i.1 + 1 := by omega
      simp [blockBidiag_apply, h1, h2]
    · intro hi; exact (hi (Finset.mem_univ i)).elim

/-- Characterization of the kernel of `blockBidiag M₁ M₂ l`. -/
theorem mem_ker_blockBidiag {K : Type*} [Field K] {α β : Type*} [Fintype β]
    (M₁ M₂ : Matrix α β K) (l : ℕ) (v : Fin l × β → K) :
    v ∈ LinearMap.ker (blockBidiag M₁ M₂ l).mulVecLin ↔
      ∀ i : Fin l,
        if h : i.1 + 1 < l then
          M₁ *ᵥ (fun b ↦ v (i, b)) + M₂ *ᵥ (fun b ↦ v (⟨i.1 + 1, h⟩, b)) = 0
        else
          M₁ *ᵥ (fun b ↦ v (i, b)) = 0 := by
  simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply]
  constructor
  · intro hv i
    split_ifs with h
    · ext a
      have ha := congr_fun hv (i, a)
      rw [blockBidiag_mulVec] at ha
      simpa [h] using ha
    · ext a
      have ha := congr_fun hv (i, a)
      rw [blockBidiag_mulVec] at ha
      simpa [h] using ha
  · intro hv
    ext ⟨i, a⟩
    rw [blockBidiag_mulVec]
    have hi := hv i
    split_ifs with h
    · simp only [h, ↓reduceDIte] at hi
      exact congr_fun hi a
    · simp only [h, ↓reduceDIte] at hi
      exact congr_fun hi a

/-- Mapping entries by `Complex.ofReal` commutes with `blockMatF`. -/
theorem blockMatF_map_complex {m n p : ℕ}
    (E A : Matrix (Fin m) (Fin n) ℝ) (C : Matrix (Fin p) (Fin n) ℝ) (l : ℕ) :
    (blockMatF E A C l).map Complex.ofReal =
      blockMatF (E.map Complex.ofReal) (A.map Complex.ofReal) (C.map Complex.ofReal) l := by
  ext ⟨i, a⟩ ⟨j, b⟩
  simp only [Matrix.map_apply, blockMatF_def, blockBidiag_apply]
  split_ifs
  · cases a <;> simp
  · cases a <;> simp
  · simp

/-- Mapping entries by `Complex.ofReal` commutes with `blockMatFL`. -/
theorem blockMatFL_map_complex {m n p r : ℕ}
    (E A : Matrix (Fin m) (Fin n) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (L : Matrix (Fin r) (Fin n) ℝ) (l : ℕ) :
    (blockMatFL E A C L l).map Complex.ofReal =
      blockMatFL (E.map Complex.ofReal) (A.map Complex.ofReal) (C.map Complex.ofReal)
        (L.map Complex.ofReal) l := by
  ext ⟨i, a⟩ ⟨j, b⟩
  simp only [Matrix.map_apply, blockMatFL_def, blockBidiag_apply]
  split_ifs
  · rcases a with (a | a) | a <;> simp
  · rcases a with (a | a) | a <;> simp
  · simp

/-- Complex rank equals real rank for $\mathcal{F}_l$. -/
theorem rank_blockMatF_map_complex {m n p : ℕ}
    (E A : Matrix (Fin m) (Fin n) ℝ) (C : Matrix (Fin p) (Fin n) ℝ) (l : ℕ) :
    (blockMatF (E.map Complex.ofReal) (A.map Complex.ofReal) (C.map Complex.ofReal) l).rank =
      (blockMatF E A C l).rank := by
  rw [← blockMatF_map_complex]
  exact Matrix.rank_map (blockMatF E A C l) Complex.ofRealHom

/-- Complex rank equals real rank for $\mathcal{F}_{l,L}$. -/
theorem rank_blockMatFL_map_complex {m n p r : ℕ}
    (E A : Matrix (Fin m) (Fin n) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (L : Matrix (Fin r) (Fin n) ℝ) (l : ℕ) :
    (blockMatFL (E.map Complex.ofReal) (A.map Complex.ofReal) (C.map Complex.ofReal)
        (L.map Complex.ofReal) l).rank =
      (blockMatFL E A C L l).rank := by
  rw [← blockMatFL_map_complex]
  exact Matrix.rank_map (blockMatFL E A C L l) Complex.ofRealHom

/-! ### Row-permutation kernel equivalence (Equation 28, ) -/

private theorem mem_ker_blockMatFL_iff {K : Type*} [Field K] {m n p r : ℕ}
    (E A : Matrix (Fin m) (Fin n) K) (C : Matrix (Fin p) (Fin n) K)
    (L : Matrix (Fin r) (Fin n) K) (l : ℕ) (v : Fin l × Fin n → K) :
    v ∈ LinearMap.ker (blockMatFL E A C L l).mulVecLin ↔
      v ∈ LinearMap.ker (blockMatF E A C l).mulVecLin ∧
      ∀ j : Fin l, 0 < j.1 → L *ᵥ (fun b ↦ v (j, b)) = 0 := by
  rw [blockMatFL_def, blockMatF_def, mem_ker_blockBidiag, mem_ker_blockBidiag]
  constructor
  · intro hv
    refine ⟨fun i ↦ ?_, fun j hj ↦ ?_⟩
    · have hi := hv i
      split_ifs with h
      · simp only [h, ↓reduceDIte] at hi
        ext a
        simpa [barE₁_def, barA₁_def, Matrix.fromRows_mulVec] using congr_fun hi (Sum.inl a)
      · simp only [h, ↓reduceDIte] at hi
        ext a
        simpa [barE₁_def, Matrix.fromRows_mulVec] using congr_fun hi (Sum.inl a)
    · let i : Fin l := ⟨j.1 - 1, by omega⟩
      have h : i.1 + 1 < l := by dsimp [i]; omega
      have hij : (⟨i.1 + 1, h⟩ : Fin l) = j := Fin.ext (by dsimp [i]; omega)
      have hi := hv i
      simp only [h, ↓reduceDIte, hij] at hi
      ext a
      simpa [barE₁_def, barA₁_def, Matrix.fromRows_mulVec] using congr_fun hi (Sum.inr a)
  · rintro ⟨hvF, hvL⟩ i
    have hi := hvF i
    split_ifs with h
    · simp only [h, ↓reduceDIte] at hi
      have hL := hvL ⟨i.1 + 1, h⟩ (Nat.succ_pos i.1)
      ext a
      cases a with
      | inl a => simpa [barE₁_def, barA₁_def, Matrix.fromRows_mulVec] using congr_fun hi a
      | inr a => simpa [barE₁_def, barA₁_def, Matrix.fromRows_mulVec] using congr_fun hL a
    · simp only [h, ↓reduceDIte] at hi
      ext a
      cases a with
      | inl a => simpa [barE₁_def, Matrix.fromRows_mulVec] using congr_fun hi a
      | inr a => simp [barE₁_def, Matrix.fromRows_mulVec]

/-- Equation (28): For every $l \in \mathbb{N}$,
$\mathrm{rank}\,\mathcal{F}_l = \mathrm{rank}\,\mathcal{F}_{l,L}$ holds if and only if every
block vector $(v_0, v_1, \dots, v_{l-1}) \in \ker \mathcal{F}_l$ satisfies $L v_i = 0$ for all
$i \ge 1$. -/
theorem rank_blockMatF_eq_rank_blockMatFL_iff_ker {K : Type*} [Field K] {m n p r : ℕ}
    (E A : Matrix (Fin m) (Fin n) K) (C : Matrix (Fin p) (Fin n) K)
    (L : Matrix (Fin r) (Fin n) K) (l : ℕ) :
    (blockMatF E A C l).rank = (blockMatFL E A C L l).rank ↔
      ∀ v ∈ LinearMap.ker (blockMatF E A C l).mulVecLin,
        ∀ i : Fin l, 0 < i.1 → L *ᵥ (fun b ↦ v (i, b)) = 0 := by
  have hle : LinearMap.ker (blockMatFL E A C L l).mulVecLin ≤
      LinearMap.ker (blockMatF E A C l).mulVecLin := fun v hv ↦
    ((mem_ker_blockMatFL_iff E A C L l v).mp hv).1
  have hrnF := LinearMap.finrank_range_add_finrank_ker (blockMatF E A C l).mulVecLin
  have hrnFL := LinearMap.finrank_range_add_finrank_ker (blockMatFL E A C L l).mulVecLin
  change (blockMatF E A C l).rank +
      Module.finrank K (LinearMap.ker (blockMatF E A C l).mulVecLin) =
      Module.finrank K (Fin l × Fin n → K) at hrnF
  change (blockMatFL E A C L l).rank +
      Module.finrank K (LinearMap.ker (blockMatFL E A C L l).mulVecLin) =
      Module.finrank K (Fin l × Fin n → K) at hrnFL
  constructor
  · intro hrank v hvF i hi
    have heq := Submodule.eq_of_le_of_finrank_eq hle (by omega)
    have hvFL : v ∈ LinearMap.ker (blockMatFL E A C L l).mulVecLin := heq.symm ▸ hvF
    exact ((mem_ker_blockMatFL_iff E A C L l v).mp hvFL).2 i hi
  · intro hker
    have heq : LinearMap.ker (blockMatFL E A C L l).mulVecLin =
        LinearMap.ker (blockMatF E A C l).mulVecLin :=
      le_antisymm hle fun v hvF ↦ (mem_ker_blockMatFL_iff E A C L l v).mpr ⟨hvF, hker v hvF⟩
    rw [heq] at hrnFL
    omega

/-! ### Algebraic equivalences of Theorem 2 (`(b) ↔ (c) ↔ (d)`) and Remarks 5–6 -/

/-- The geometric Wong-sequence criterion (statement (d) of Theorem 2, ):
$\mathcal{W}^*_{[\bar{E},\bar{A}]} \cap \bar{A}^{-1}(\mathrm{im}\,\bar{E}) \subseteq \ker L$. -/
def WongCondition {K : Type*} [Field K] {m n p r : ℕ}
    (E A : Matrix (Fin m) (Fin n) K) (C : Matrix (Fin p) (Fin n) K)
    (L : Matrix (Fin r) (Fin n) K) : Prop :=
  wongLimit (barE (p := p) E) (barA A C) ⊓
      (LinearMap.range (barE (p := p) E).mulVecLin).comap (barA A C).mulVecLin ≤
    LinearMap.ker L.mulVecLin

theorem wongCondition_def {K : Type*} [Field K] {m n p r : ℕ}
    (E A : Matrix (Fin m) (Fin n) K) (C : Matrix (Fin p) (Fin n) K)
    (L : Matrix (Fin r) (Fin n) K) :
    WongCondition E A C L =
      (wongLimit (barE (p := p) E) (barA A C) ⊓
          (LinearMap.range (barE (p := p) E).mulVecLin).comap (barA A C).mulVecLin ≤
        LinearMap.ker L.mulVecLin) := by rfl

private theorem exists_wong_chain {K : Type*} [Field K] {α : Type*} {n : ℕ}
    (E A : Matrix α (Fin n) K) :
    ∀ k : ℕ, ∀ w ∈ wongSeq E A (k + 1),
      ∃ u : Fin (k + 1) → (Fin n → K),
        u ⟨0, Nat.succ_pos k⟩ = w ∧
        (∀ i : Fin (k + 1),
          if h : i.1 + 1 < k + 1 then
            E *ᵥ u i + A *ᵥ u ⟨i.1 + 1, h⟩ = 0
          else
            E *ᵥ u i = 0) := by
  intro k
  induction k with
  | zero =>
    intro w hw
    rw [wongSeq_one, LinearMap.mem_ker, Matrix.mulVecLin_apply] at hw
    refine ⟨fun _ ↦ w, rfl, fun i ↦ ?_⟩
    simp [hw]
  | succ k ih =>
    intro w hw
    rw [wongSeq_succ, Submodule.mem_comap, Submodule.mem_map] at hw
    rcases hw with ⟨w', hw', hAw'⟩
    rcases ih (-w') (Submodule.neg_mem _ hw') with ⟨u', hu'0, hu'eq⟩
    refine ⟨Fin.cons w u', rfl, fun i ↦ ?_⟩
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · have h0 : (0 : Fin (k + 2)).1 + 1 < k + 2 := by simp
      simp only [h0, ↓reduceDIte, Fin.cons_zero]
      have h1 : (⟨(0 : Fin (k + 2)).1 + 1, h0⟩ : Fin (k + 2)) =
          (⟨0, Nat.succ_pos k⟩ : Fin (k + 1)).succ := Fin.ext rfl
      rw [h1, Fin.cons_succ, hu'0, Matrix.mulVec_neg]
      have hEq : A *ᵥ w' = E *ᵥ w := hAw'
      rw [hEq, add_neg_cancel]
    · by_cases h2 : j.1 + 1 < k + 1
      · have h1 : j.succ.1 + 1 < k + 2 := by simp [h2]
        have hj := hu'eq j
        simp only [h2, ↓reduceDIte] at hj
        simp only [h1, ↓reduceDIte]
        have hsucc : (⟨j.succ.1 + 1, h1⟩ : Fin (k + 2)) =
            (⟨j.1 + 1, h2⟩ : Fin (k + 1)).succ := Fin.ext (by simp)
        rw [hsucc, Fin.cons_succ, Fin.cons_succ]
        exact hj
      · have h1 : ¬ j.succ.1 + 1 < k + 2 := by simp [h2]
        have hj := hu'eq j
        simp only [h2, ↓reduceDIte] at hj
        simp only [h1, ↓reduceDIte, Fin.cons_succ]
        exact hj

private theorem wongSeq_of_mem_ker_blockBidiag {K : Type*} [Field K] {α : Type*} {n : ℕ}
    (E A : Matrix α (Fin n) K) {l : ℕ} {v : Fin l × Fin n → K}
    (hv : v ∈ LinearMap.ker (blockBidiag E A l).mulVecLin) :
    ∀ k : ℕ, ∀ hk : k < l,
      (fun b ↦ v (⟨l - 1 - k, by omega⟩, b)) ∈ wongSeq E A (k + 1) := by
  intro k
  induction k with
  | zero =>
    intro hk
    have hker := (mem_ker_blockBidiag E A l v).mp hv ⟨l - 1, by omega⟩
    have hnot : ¬ (l - 1) + 1 < l := by omega
    simp only [hnot, ↓reduceDIte] at hker
    rw [wongSeq_one, LinearMap.mem_ker, Matrix.mulVecLin_apply]
    simpa using hker
  | succ k ih =>
    intro hk
    have hlt : l - 1 - (k + 1) + 1 < l := by omega
    have hker := (mem_ker_blockBidiag E A l v).mp hv ⟨l - 1 - (k + 1), by omega⟩
    simp only [hlt, ↓reduceDIte] at hker
    have hidx : (⟨l - 1 - (k + 1) + 1, hlt⟩ : Fin l) = ⟨l - 1 - k, by omega⟩ :=
      Fin.ext (by dsimp; omega)
    rw [hidx] at hker
    rw [wongSeq_succ, Submodule.mem_comap, Submodule.mem_map]
    refine ⟨-(fun b ↦ v (⟨l - 1 - k, by omega⟩, b)),
      Submodule.neg_mem _ (ih (by omega)), ?_⟩
    change A *ᵥ (-(fun b ↦ v (⟨l - 1 - k, by omega⟩, b))) =
      E *ᵥ (fun b ↦ v (⟨l - 1 - (k + 1), by omega⟩, b))
    rw [Matrix.mulVec_neg]
    exact (eq_neg_of_add_eq_zero_left hker).symm

/-- Theorem 2 `(d) ⇒ (b)` (`main.tex:569-580`), generalized to every $l \in \mathbb{N}$:
the Wong-sequence criterion implies
$\mathrm{rank}\,\mathcal{F}_l = \mathrm{rank}\,\mathcal{F}_{l,L}$ for every $l \in \mathbb{N}$. -/
theorem rank_blockMatF_eq_of_wongCondition {K : Type*} [Field K] {m n p r : ℕ}
    {E A : Matrix (Fin m) (Fin n) K} {C : Matrix (Fin p) (Fin n) K}
    {L : Matrix (Fin r) (Fin n) K}
    (hW : WongCondition E A C L) (l : ℕ) :
    (blockMatF E A C l).rank = (blockMatFL E A C L l).rank := by
  rw [rank_blockMatF_eq_rank_blockMatFL_iff_ker]
  intro v hv j hj
  let k : ℕ := l - 1 - j.1
  have hk : k < l := by dsimp [k]; omega
  have hmemSeq : (fun b ↦ v (j, b)) ∈ wongSeq (barE (p := p) E) (barA A C) (k + 1) := by
    have h := wongSeq_of_mem_ker_blockBidiag (barE (p := p) E) (barA A C) hv k hk
    have hjEq : (⟨l - 1 - k, by omega⟩ : Fin l) = j := Fin.ext (by dsimp [k]; omega)
    simpa [hjEq] using h
  have hmemLim := wongSeq_le_wongLimit (barE (p := p) E) (barA A C) (k + 1) hmemSeq
  have hmemImg : (fun b ↦ v (j, b)) ∈
      (LinearMap.range (barE (p := p) E).mulVecLin).comap (barA A C).mulVecLin := by
    let i : Fin l := ⟨j.1 - 1, by omega⟩
    have hilt : i.1 + 1 < l := by dsimp [i]; omega
    have hker := (mem_ker_blockBidiag (barE (p := p) E) (barA A C) l v).mp hv i
    simp only [hilt, ↓reduceDIte] at hker
    have hij : (⟨i.1 + 1, hilt⟩ : Fin l) = j := Fin.ext (by dsimp [i]; omega)
    rw [hij] at hker
    rw [Submodule.mem_comap, LinearMap.mem_range]
    refine ⟨-(fun b ↦ v (i, b)), ?_⟩
    change barE (p := p) E *ᵥ (-(fun b ↦ v (i, b))) = barA A C *ᵥ (fun b ↦ v (j, b))
    rw [Matrix.mulVec_neg]
    exact (eq_neg_of_add_eq_zero_right hker).symm
  exact hW ⟨hmemLim, hmemImg⟩

/-- Sharp repair of Remark 6: if the Wong sequence stabilizes at step $s$, i.e.,
$\mathcal{W}^{s+1}_{[\bar{E},\bar{A}]} = \mathcal{W}^s_{[\bar{E},\bar{A}]}$, then
$\mathrm{rank}\,\mathcal{F}_{s+1} = \mathrm{rank}\,\mathcal{F}_{s+1,L}$ is equivalent to the
Wong-sequence condition `WongCondition E A C L`. -/
theorem wongCondition_iff_rank_blockMatF_of_wongSeq_eq {K : Type*} [Field K] {m n p r : ℕ}
    (E A : Matrix (Fin m) (Fin n) K) (C : Matrix (Fin p) (Fin n) K)
    (L : Matrix (Fin r) (Fin n) K) {s : ℕ}
    (hs : wongSeq (barE (p := p) E) (barA A C) (s + 1) =
      wongSeq (barE (p := p) E) (barA A C) s) :
    (blockMatF E A C (s + 1)).rank = (blockMatFL E A C L (s + 1)).rank ↔
      WongCondition E A C L := by
  constructor
  · intro hrank w ⟨hwLim, hwImg⟩
    rw [SetLike.mem_coe, wongLimit_eq_wongSeq_of_eq _ _ hs] at hwLim
    rw [SetLike.mem_coe] at hwImg
    cases s with
    | zero =>
      rw [wongSeq_zero, Submodule.mem_bot] at hwLim
      subst hwLim
      exact Submodule.zero_mem _
    | succ k =>
      rcases exists_wong_chain (barE (p := p) E) (barA A C) k w hwLim with ⟨u, hu0, hueq⟩
      rw [Submodule.mem_comap, LinearMap.mem_range] at hwImg
      rcases hwImg with ⟨v₀, hv₀⟩
      let x : Fin (k + 2) → (Fin n → K) := Fin.cons (-v₀) u
      let v : Fin (k + 2) × Fin n → K := fun q ↦ x q.1 q.2
      have hvF : v ∈ LinearMap.ker (blockMatF E A C (k + 2)).mulVecLin := by
        rw [blockMatF_def, mem_ker_blockBidiag]
        intro i
        refine Fin.cases ?_ (fun j ↦ ?_) i
        · have h0 : (0 : Fin (k + 2)).1 + 1 < k + 2 := by simp
          simp only [h0, ↓reduceDIte]
          have h1 : (⟨(0 : Fin (k + 2)).1 + 1, h0⟩ : Fin (k + 2)) =
              (⟨0, Nat.succ_pos k⟩ : Fin (k + 1)).succ := Fin.ext rfl
          change barE (p := p) E *ᵥ x 0 + barA A C *ᵥ x ⟨(0 : Fin (k + 2)).1 + 1, h0⟩ = 0
          rw [h1]
          simp only [x, Fin.cons_zero, Fin.cons_succ, hu0, Matrix.mulVec_neg]
          have hEq : barE (p := p) E *ᵥ v₀ = barA A C *ᵥ w := hv₀
          rw [hEq, neg_add_cancel]
        · by_cases h2 : j.1 + 1 < k + 1
          · have h1 : j.succ.1 + 1 < k + 2 := by simp [h2]
            have hj := hueq j
            simp only [h2, ↓reduceDIte] at hj
            simp only [h1, ↓reduceDIte]
            have hsucc : (⟨j.succ.1 + 1, h1⟩ : Fin (k + 2)) =
                (⟨j.1 + 1, h2⟩ : Fin (k + 1)).succ := Fin.ext (by simp)
            change barE (p := p) E *ᵥ x j.succ + barA A C *ᵥ x ⟨j.succ.1 + 1, h1⟩ = 0
            rw [hsucc]
            simp only [x, Fin.cons_succ]
            exact hj
          · have h1 : ¬ j.succ.1 + 1 < k + 2 := by simp [h2]
            have hj := hueq j
            simp only [h2, ↓reduceDIte] at hj
            simp only [h1, ↓reduceDIte]
            change barE (p := p) E *ᵥ x j.succ = 0
            simp only [x, Fin.cons_succ]
            exact hj
      have hker := (rank_blockMatF_eq_rank_blockMatFL_iff_ker E A C L (k + 2)).mp hrank
      have hLw := hker v hvF ⟨1, by omega⟩ (by simp)
      have hv1 : (fun b ↦ v (⟨1, by omega⟩, b)) = w := by
        have hidx : (⟨1, by omega⟩ : Fin (k + 2)) =
            (⟨0, Nat.succ_pos k⟩ : Fin (k + 1)).succ := Fin.ext rfl
        change x ⟨1, by omega⟩ = w
        rw [hidx]
        simpa [x] using hu0
      rw [hv1] at hLw
      exact hLw
  · intro hW
    exact rank_blockMatF_eq_of_wongCondition hW (s + 1)

/-- Theorem 2 `(c) ⇒ (d)` (`main.tex:567-568`): $\mathrm{rank}\,\mathcal{F}_{n+1} =
\mathrm{rank}\,\mathcal{F}_{n+1,L}$ implies `WongCondition E A C L`. -/
theorem wongCondition_of_rank_blockMatF_eq_succ {K : Type*} [Field K] {m n p r : ℕ}
    {E A : Matrix (Fin m) (Fin n) K} {C : Matrix (Fin p) (Fin n) K}
    {L : Matrix (Fin r) (Fin n) K}
    (hrank : (blockMatF E A C (n + 1)).rank = (blockMatFL E A C L (n + 1)).rank) :
    WongCondition E A C L :=
  (wongCondition_iff_rank_blockMatF_of_wongSeq_eq E A C L
    (wongSeq_stabilizes_le_n (barE (p := p) E) (barA A C))).mp hrank

/-- Theorem 2, algebraic equivalences `(b) ↔ (c) ↔ (d)` (, `main.tex:540-581`). -/
theorem rank_blockMatF_forall_iff_succ_iff_wongCondition {K : Type*} [Field K] {m n p r : ℕ}
    (E A : Matrix (Fin m) (Fin n) K) (C : Matrix (Fin p) (Fin n) K)
    (L : Matrix (Fin r) (Fin n) K) :
    ((∀ l ≥ n + 1, (blockMatF E A C l).rank = (blockMatFL E A C L l).rank) ↔
      (blockMatF E A C (n + 1)).rank = (blockMatFL E A C L (n + 1)).rank) ∧
    ((blockMatF E A C (n + 1)).rank = (blockMatFL E A C L (n + 1)).rank ↔
      WongCondition E A C L) := by
  have hcd := wongCondition_iff_rank_blockMatF_of_wongSeq_eq E A C L
    (wongSeq_stabilizes_le_n (barE (p := p) E) (barA A C))
  refine ⟨⟨fun h ↦ h (n + 1) (le_refl _), fun h l _ ↦
    rank_blockMatF_eq_of_wongCondition (hcd.mp h) l⟩, hcd⟩

/-- Remark 5 (, `main.tex:583-585`): When $L = I_n$, the Wong-sequence condition
in Theorem 2(d) reduces to $\mathcal{W}^*_{[\bar{E},\bar{A}]} \cap
\bar{A}^{-1}(\mathrm{im}\,\bar{E}) = \{0\}$ (the impulse-observability criterion of Lemma 4). -/
theorem wongCondition_one_iff {K : Type*} [Field K] {m n p : ℕ}
    (E A : Matrix (Fin m) (Fin n) K) (C : Matrix (Fin p) (Fin n) K) :
    WongCondition E A C (1 : Matrix (Fin n) (Fin n) K) ↔
      wongLimit (barE (p := p) E) (barA A C) ⊓
        (LinearMap.range (barE (p := p) E).mulVecLin).comap (barA A C).mulVecLin = ⊥ := by
  have hker : LinearMap.ker (1 : Matrix (Fin n) (Fin n) K).mulVecLin = ⊥ := by
    ext v; simp
  rw [wongCondition_def, hker, le_bot_iff]

/-! ### Source discrepancy witnesses (Definition 3 typo and Remark 6 literal $s$-block claim) -/

/-- The literal formula printed in Definition 3 (`main.tex:222`), with $E$ and $A$ transposed:
$\mathcal{W}^0 = \{0\}$, $\mathcal{W}^{i+1} = A^{-1}(E\mathcal{W}^i)$. -/
def wongSeqLiteral {K : Type*} [Field K] {α : Type*} {n : ℕ}
    (E A : Matrix α (Fin n) K) : ℕ → Submodule K (Fin n → K)
  | 0 => ⊥
  | i + 1 => (Submodule.map E.mulVecLin (wongSeqLiteral E A i)).comap A.mulVecLin

@[simp]
theorem wongSeqLiteral_zero {K : Type*} [Field K] {α : Type*} {n : ℕ}
    (E A : Matrix α (Fin n) K) : wongSeqLiteral E A 0 = ⊥ := by rfl

@[simp]
theorem wongSeqLiteral_succ {K : Type*} [Field K] {α : Type*} {n : ℕ}
    (E A : Matrix α (Fin n) K) (i : ℕ) :
    wongSeqLiteral E A (i + 1) =
      (Submodule.map E.mulVecLin (wongSeqLiteral E A i)).comap A.mulVecLin := by rfl

/-- The limit of the literal printed Wong sequence `wongSeqLiteral`. -/
def wongLimitLiteral {K : Type*} [Field K] {α : Type*} {n : ℕ}
    (E A : Matrix α (Fin n) K) : Submodule K (Fin n → K) :=
  ⨆ i : ℕ, wongSeqLiteral E A i

theorem wongLimitLiteral_def {K : Type*} [Field K] {α : Type*} {n : ℕ}
    (E A : Matrix α (Fin n) K) :
    wongLimitLiteral E A = ⨆ i : ℕ, wongSeqLiteral E A i := by rfl

/-- Counterexample witnessing the typographical swap in Definition 3 (`main.tex:222`):
on the Section 3 matrices $E = \begin{bmatrix}0&1&0\\0&0&1\\0&0&0\end{bmatrix}$, $A = I_3$,
$C = [0, 0, 1]$, $L = [0, 1, 0]$, the literal sequence gives
$\mathcal{W}^{*,\mathrm{lit}}_{[\bar{E},\bar{A}]} = \{0\}$ (so the literal criterion of
Theorem 2(d) holds), even though `¬ WongCondition E A C L` and the system is not partially
impulse observable with respect to $L$. -/
theorem exists_counterexample_wongSeqLiteral :
    ∃ (E A : Matrix (Fin 3) (Fin 3) ℝ) (C L : Matrix (Fin 1) (Fin 3) ℝ),
      wongLimitLiteral (barE (p := 1) E) (barA A C) = ⊥ ∧
      wongLimitLiteral (barE (p := 1) E) (barA A C) ⊓
          (LinearMap.range (barE (p := 1) E).mulVecLin).comap (barA A C).mulVecLin ≤
        LinearMap.ker L.mulVecLin ∧
      ¬ WongCondition E A C L ∧
      ¬ IsPartiallyImpulseObservable E A C L := by
  let E : Matrix (Fin 3) (Fin 3) ℝ := !![0, 1, 0; 0, 0, 1; 0, 0, 0]
  let A : Matrix (Fin 3) (Fin 3) ℝ := 1
  let C : Matrix (Fin 1) (Fin 3) ℝ := !![0, 0, 1]
  let L : Matrix (Fin 1) (Fin 3) ℝ := !![0, 1, 0]
  have hbot : wongLimitLiteral (barE (p := 1) E) (barA A C) = ⊥ := by
    rw [wongLimitLiteral_def]
    refine iSup_eq_bot.mpr fun i ↦ ?_
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [wongSeqLiteral_succ, ih, Submodule.map_bot, Submodule.comap_bot]
      ext v
      simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply, Submodule.mem_bot]
      constructor
      · intro hv
        ext j
        simpa [barA_def, Matrix.fromRows_mulVec, A] using congr_fun hv (Sum.inl j)
      · intro hv; subst hv; simp
  refine ⟨E, A, C, L, hbot, by rw [hbot, bot_inf_eq]; exact bot_le, ?_, ?_⟩
  · intro hW
    let e0 : Fin 3 → ℝ := ![1, 0, 0]
    let e1 : Fin 3 → ℝ := ![0, 1, 0]
    let e2 : Fin 3 → ℝ := ![0, 0, 1]
    have he0 : e0 ∈ wongSeq (barE (p := 1) E) (barA A C) 1 := by
      rw [wongSeq_one, LinearMap.mem_ker, Matrix.mulVecLin_apply]
      ext k
      cases k with
      | inl i => fin_cases i <;> simp [E, e0, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      | inr i => fin_cases i; simp [Matrix.mulVec, dotProduct]
    have he1 : e1 ∈ wongSeq (barE (p := 1) E) (barA A C) 2 := by
      rw [wongSeq_succ, Submodule.mem_comap, Submodule.mem_map]
      refine ⟨e0, he0, ?_⟩
      ext k
      cases k with
      | inl i =>
        fin_cases i <;>
          simp [E, A, e0, e1, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      | inr i =>
        fin_cases i
        simp [C, e0, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    have he1Img :
        e1 ∈ (LinearMap.range (barE (p := 1) E).mulVecLin).comap (barA A C).mulVecLin := by
      rw [Submodule.mem_comap, LinearMap.mem_range]
      refine ⟨e2, ?_⟩
      ext k
      cases k with
      | inl i =>
        fin_cases i <;>
          simp [E, A, e1, e2, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      | inr i =>
        fin_cases i
        simp [C, e1, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    have hL : L *ᵥ e1 = 0 := hW ⟨wongSeq_le_wongLimit _ _ 2 he1, he1Img⟩
    have h0 := congr_fun hL 0
    norm_num [L, e1, Matrix.mulVec, dotProduct, Fin.sum_univ_three] at h0
  · intro hobs
    rw [isPartiallyImpulseObservable_iff_forall_sol] at hobs
    let c1 : PwSmoothDist := PwSmoothDist.ofPwSmooth (fun _ ↦ 1) (isPwSmooth_const 1)
    have hc1_deriv : c1.deriv = 0 := by
      ext t k
      · simp only [c1, PwSmoothDist.deriv_reg, PwSmoothDist.ofPwSmooth_reg, PwSmoothDist.zero_reg,
          Pi.zero_apply]
        rw [pwDeriv_eq_of_eqOn_Ico (lt_add_one t) (differentiableAt_const (1 : ℝ)) (fun _ _ ↦ rfl)]
        exact deriv_const t (1 : ℝ)
      · cases k with
        | zero =>
          simp only [c1, PwSmoothDist.deriv_impulse_zero, PwSmoothDist.ofPwSmooth_reg,
            PwSmoothDist.zero_impulse, Pi.zero_apply, Finsupp.zero_apply]
          rw [leftLim_eq_of_eqOn_Ioo zero_lt_one continuousAt_const (fun _ _ ↦ rfl)]
          ring
        | succ k => simp [c1]
    let x : Fin 3 → PwSmoothDist :=
      ![-diracImpulse 0 1, -diracImpulse 0 0, c1 - heavisideDist 0]
    have hx : SatisfiesDescriptorSysOnIciZero E A x := by
      rw [satisfiesDescriptorSysOnIciZero_iff]
      intro i
      rw [PwSmoothDist.eqOnIciZero_iff]
      fin_cases i
      · refine ⟨fun t _ ↦ ?_, fun t _ ↦ ?_⟩
        · simp [distVec_def, E, A, x, Fin.sum_univ_three]
        · ext k; simp [distVec_def, E, A, x, Fin.sum_univ_three]
      · refine ⟨fun t _ ↦ ?_, fun t _ ↦ ?_⟩
        · simp [distVec_def, E, A, x, hc1_deriv, Fin.sum_univ_three]
        · ext k; simp [distVec_def, E, A, x, hc1_deriv, Fin.sum_univ_three]
      · refine ⟨fun t ht ↦ ?_, fun t _ ↦ ?_⟩
        · have hnot : ¬ t < 0 := not_lt.mpr ht
          simp [distVec_def, E, A, x, c1, hnot, Fin.sum_univ_three]
        · ext k; simp [distVec_def, E, A, x, c1, Fin.sum_univ_three]
    have hy : ∀ t ≥ 0, ∀ i : Fin 1, (distVec C x i).impulse t = 0 := by
      intro t _ i
      fin_cases i
      ext k
      simp [distVec_def, C, x, c1, Fin.sum_univ_three]
    have hz := hobs x hx hy 0 (le_refl 0) 0
    have hz0 := congr_fun (congr_arg DFunLike.coe hz) 0
    simp [distVec_def, L, x, Fin.sum_univ_three] at hz0

/-- Disproof of the literal $s$-block claim in Remark 6 (, `main.tex:588`):
for $E = \begin{bmatrix}0&1\\0&0\end{bmatrix}$, $A = \begin{bmatrix}1&0\\0&0\end{bmatrix}$,
$C = [0, 0]$, $L = [0, 1]$, the least positive integer $s$ with
$\mathcal{W}^{s+1}_{[\bar{E},\bar{A}]} = \mathcal{W}^s_{[\bar{E},\bar{A}]}$ is $s = 2$, and
$\mathrm{rank}\,\mathcal{F}_2 = \mathrm{rank}\,\mathcal{F}_{2,L}$, yet both `WongCondition E A C L`
and `IsPartiallyImpulseObservable E A C L` fail. -/
theorem not_rem7_literal :
    ∃ (E A : Matrix (Fin 2) (Fin 2) ℝ) (C L : Matrix (Fin 1) (Fin 2) ℝ) (s : ℕ),
      0 < s ∧
      wongSeq (barE (p := 1) E) (barA A C) (s + 1) = wongSeq (barE (p := 1) E) (barA A C) s ∧
      (∀ t : ℕ, 0 < t →
        wongSeq (barE (p := 1) E) (barA A C) (t + 1) = wongSeq (barE (p := 1) E) (barA A C) t →
        s ≤ t) ∧
      (blockMatF E A C s).rank = (blockMatFL E A C L s).rank ∧
      ¬ WongCondition E A C L ∧
      ¬ IsPartiallyImpulseObservable E A C L := by
  let E : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 0, 0]
  let A : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, 0]
  let C : Matrix (Fin 1) (Fin 2) ℝ := !![0, 0]
  let L : Matrix (Fin 1) (Fin 2) ℝ := !![0, 1]
  have hW1 : ∀ v : Fin 2 → ℝ, v ∈ wongSeq (barE (p := 1) E) (barA A C) 1 ↔ v 1 = 0 := by
    intro v
    rw [wongSeq_one, LinearMap.mem_ker, Matrix.mulVecLin_apply]
    constructor
    · intro hv
      simpa [E, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congr_fun hv (Sum.inl 0)
    · intro hv1
      ext k
      cases k with
      | inl i => fin_cases i <;> simp [E, hv1, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      | inr i => fin_cases i; simp [Matrix.mulVec, dotProduct]
  have hW2 : wongSeq (barE (p := 1) E) (barA A C) 2 = ⊤ := by
    rw [eq_top_iff]
    intro v _
    rw [wongSeq_succ, Submodule.mem_comap, Submodule.mem_map]
    refine ⟨![v 1, 0], (hW1 ![v 1, 0]).mpr rfl, ?_⟩
    ext k
    cases k with
    | inl i => fin_cases i <;> simp [E, A, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    | inr i => fin_cases i; simp [C, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hW3 : wongSeq (barE (p := 1) E) (barA A C) 3 = wongSeq (barE (p := 1) E) (barA A C) 2 :=
    wongSeq_stabilizes_le_n (barE (p := 1) E) (barA A C)
  refine ⟨E, A, C, L, 2, by decide, hW3, ?_, ?_, ?_, ?_⟩
  · intro t ht hstab
    by_contra hlt
    have ht1 : t = 1 := by omega
    subst ht1
    have he1_mem : (![0, 1] : Fin 2 → ℝ) ∈ wongSeq (barE (p := 1) E) (barA A C) 2 := by
      rw [hW2]; trivial
    rw [hstab, hW1] at he1_mem
    norm_num at he1_mem
  · rw [rank_blockMatF_eq_rank_blockMatFL_iff_ker]
    intro v hv i hi
    have hi1 : i = (1 : Fin 2) := Fin.ext (by
      change i.1 = 1
      have hlt : i.1 < 2 := i.2
      omega)
    subst hi1
    have hker := (mem_ker_blockBidiag (barE (p := 1) E) (barA A C) 2 v).mp hv 1
    have hnot : ¬ (1 : Fin 2).1 + 1 < 2 := by decide
    simp only [hnot, ↓reduceDIte] at hker
    have hv1 : v (1, 1) = 0 := by
      simpa [E, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congr_fun hker (Sum.inl 0)
    ext a
    fin_cases a
    simp [L, hv1, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · intro hW
    let e1 : Fin 2 → ℝ := ![0, 1]
    have he1Lim : e1 ∈ wongLimit (barE (p := 1) E) (barA A C) := by
      rw [wongLimit_eq_wongSeq_n, hW2]; trivial
    have he1Img :
        e1 ∈ (LinearMap.range (barE (p := 1) E).mulVecLin).comap (barA A C).mulVecLin := by
      rw [Submodule.mem_comap, LinearMap.mem_range]
      refine ⟨0, ?_⟩
      ext k
      cases k with
      | inl i => fin_cases i <;> simp [A, e1, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      | inr i => fin_cases i; simp [C, e1, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    have hL : L *ᵥ e1 = 0 := hW ⟨he1Lim, he1Img⟩
    have h0 := congr_fun hL 0
    norm_num [L, e1, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h0
  · intro hobs
    rw [isPartiallyImpulseObservable_iff_forall_sol] at hobs
    let x : Fin 2 → PwSmoothDist := ![diracImpulse 0 1, diracImpulse 0 0]
    have hx : SatisfiesDescriptorSysOnIciZero E A x := by
      rw [satisfiesDescriptorSysOnIciZero_iff]
      intro i
      rw [PwSmoothDist.eqOnIciZero_iff]
      fin_cases i
      · refine ⟨fun t _ ↦ ?_, fun t _ ↦ ?_⟩
        · simp [distVec_def, E, A, x, Fin.sum_univ_two]
        · ext k; simp [distVec_def, E, A, x, Fin.sum_univ_two]
      · refine ⟨fun t _ ↦ ?_, fun t _ ↦ ?_⟩
        · simp [distVec_def, E, A, x, Fin.sum_univ_two]
        · ext k; simp [distVec_def, E, A, x, Fin.sum_univ_two]
    have hy : ∀ t ≥ 0, ∀ i : Fin 1, (distVec C x i).impulse t = 0 := by
      intro t _ i
      fin_cases i
      ext k
      simp [distVec_def, C, x, Fin.sum_univ_two]
    have hz := hobs x hx hy 0 (le_refl 0) 0
    have hz0 := congr_fun (congr_arg DFunLike.coe hz) 0
    simp [distVec_def, L, x, Fin.sum_univ_two] at hz0

end Papers.arxiv_2201_07575
