module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. A. Bovdi, V. P. Shchedryk, "Generating
   solutions of a linear equation and structure of elements of the Zelisko group II",
   arXiv:2201.02817, https://arxiv.org/abs/2201.02817. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Matrix.Block
public import Papers.arxiv_2201_02817.GeneratingSolutions

import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# Structure of Elements of the Zelisko Group

This module formalizes Section 3 (Theorem 1, Equations (5)–(9), and Cases 1–4 of the sufficiency
proof) of V. A. Bovdi and V. P. Shchedryk (`arXiv:2201.02817v1`, lines 426–610).

## Main declarations

- `zeliskoDiag`, `zeliskoUnitZeroDiag`, `zeliskoFormMatrix`: canonical diagonal and full-matrix
  carriers representing $\Phi = \mathrm{diag}(1, \ldots, 1, \varphi_t, \ldots, \varphi_k, 0,
  \ldots, 0)$, the $(1, 0)$-diagonal of Theorem 1(v), and the structured block matrix $H$ of
  Equations (6)–(8) with $H_{31} = 0$.
- `eq_zeliskoFormMatrix_iff`: algebraic equivalence between the parametric matrix representation
  `zeliskoFormMatrix` and the four entrywise zero/divisibility conditions on $H_{31}$, $H_{21}$,
  strictly lower $H_{22}$, and $H_{32}$.
- `exists_zeliskoChainData`: existence of step generating solutions $\delta_r$ and annihilator
  generators $\alpha_j$ for any divisibility chain $\varphi_p \mid \varphi_{p+1} \mid \cdots \mid
  \varphi_{k-1}$ in $R / (m)$.
- `mem_zeliskoGroup_zeliskoDiag_iff`, `mem_zeliskoGroup_zeliskoDiag_entrywise_iff`: master
  necessary and sufficient characterization of $H \in \mathbf{G}_\Phi$ over the quotient $R / (m)$
  of a Bézout domain $R$ of almost stable range one ($m \neq 0$).
- `mem_zeliskoGroup_zeliskoUnitZeroDiag_iff`, `mem_zeliskoGroup_fromBlocks_one_zero_iff`: general
  commutative-ring characterizations of the Zelisko group of $\mathrm{diag}(1, \ldots, 1, 0,
  \ldots, 0)$ (Theorem 1(v)), both in `Fin n` coordinates and in `Matrix.fromBlocks` form.

All theorems are proved under standard Lean axioms.
-/

namespace Papers.arxiv_2201_02817

public section

/-! ### Canonical diagonal and form-matrix carriers -/

section Carriers

/-- Diagonal vector with $1$ on indices $i < p$, $\varphi_i$ on indices $p \le i < k$, and $0$ on
indices $k \le i$. -/
def zeliskoDiag {S : Type*} [Zero S] [One S] {n : ℕ} (p k : ℕ) (φ : ℕ → S) : Fin n → S :=
  fun i ↦ if i.1 < p then 1 else if i.1 < k then φ i.1 else 0

/-- Unapplied unfolding identity for `zeliskoDiag`. -/
theorem zeliskoDiag_def {S : Type*} [Zero S] [One S] {n : ℕ} (p k : ℕ) (φ : ℕ → S) :
    zeliskoDiag (n := n) p k φ =
      fun i ↦ if i.1 < p then 1 else if i.1 < k then φ i.1 else 0 := by
  rfl

/-- Entrywise evaluation of `zeliskoDiag`. -/
@[simp, grind =]
theorem zeliskoDiag_apply {S : Type*} [Zero S] [One S] {n : ℕ} (p k : ℕ) (φ : ℕ → S)
    (i : Fin n) :
    zeliskoDiag p k φ i = if i.1 < p then 1 else if i.1 < k then φ i.1 else 0 := by
  rfl

/-- Evaluation of `zeliskoDiag` on the initial unit block $i < p$. -/
theorem zeliskoDiag_of_lt_left {S : Type*} [Zero S] [One S] {n p k : ℕ} (φ : ℕ → S)
    {i : Fin n} (hi : i.1 < p) :
    zeliskoDiag p k φ i = 1 := by
  rw [zeliskoDiag_apply, ite_eq_left_iff.mpr fun h ↦ absurd hi h]

/-- Evaluation of `zeliskoDiag` on the middle divisibility-chain block $p \le i < k$. -/
theorem zeliskoDiag_of_mem {S : Type*} [Zero S] [One S] {n p k : ℕ} (φ : ℕ → S)
    {i : Fin n} (hpi : p ≤ i.1) (hik : i.1 < k) :
    zeliskoDiag p k φ i = φ i.1 := by
  rw [zeliskoDiag_apply]
  split_ifs <;> first | rfl | omega

/-- Evaluation of `zeliskoDiag` on the trailing zero block $p \le i$ and $k \le i$. -/
theorem zeliskoDiag_of_le_right {S : Type*} [Zero S] [One S] {n p k : ℕ} (φ : ℕ → S)
    {i : Fin n} (hpi : p ≤ i.1) (hki : k ≤ i.1) :
    zeliskoDiag p k φ i = 0 := by
  rw [zeliskoDiag_apply]
  split_ifs <;> first | rfl | omega

/-- Diagonal vector with $1$ on the first $s$ indices and $0$ on the remaining $n - s$ indices. -/
def zeliskoUnitZeroDiag {S : Type*} [Zero S] [One S] (n s : ℕ) : Fin n → S :=
  fun i ↦ if i.1 < s then 1 else 0

/-- Unapplied unfolding identity for `zeliskoUnitZeroDiag`. -/
theorem zeliskoUnitZeroDiag_def {S : Type*} [Zero S] [One S] (n s : ℕ) :
    zeliskoUnitZeroDiag (S := S) n s = fun i ↦ if i.1 < s then 1 else 0 := by
  rfl

/-- Entrywise evaluation of `zeliskoUnitZeroDiag`. -/
@[simp, grind =]
theorem zeliskoUnitZeroDiag_apply {S : Type*} [Zero S] [One S] (n s : ℕ) (i : Fin n) :
    zeliskoUnitZeroDiag (S := S) n s i = if i.1 < s then 1 else 0 := by
  rfl

/-- Evaluation of `zeliskoUnitZeroDiag` on the unit block $i < s$. -/
theorem zeliskoUnitZeroDiag_of_lt {S : Type*} [Zero S] [One S] {n s : ℕ} {i : Fin n}
    (hi : i.1 < s) :
    zeliskoUnitZeroDiag (S := S) n s i = 1 := by
  rw [zeliskoUnitZeroDiag_apply, ite_eq_left_iff.mpr fun h ↦ absurd hi h]

/-- Evaluation of `zeliskoUnitZeroDiag` on the zero block $s \le i$. -/
theorem zeliskoUnitZeroDiag_of_le {S : Type*} [Zero S] [One S] {n s : ℕ} {i : Fin n}
    (hi : s ≤ i.1) :
    zeliskoUnitZeroDiag (S := S) n s i = 0 := by
  rw [zeliskoUnitZeroDiag_apply, ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hi)]

/-- When $p = k = s$, `zeliskoDiag` specializes directly to `zeliskoUnitZeroDiag`. -/
theorem zeliskoDiag_self_eq_zeliskoUnitZeroDiag {S : Type*} [Zero S] [One S] {n : ℕ} (s : ℕ)
    (φ : ℕ → S) :
    zeliskoDiag (n := n) s s φ = zeliskoUnitZeroDiag n s := by
  ext i
  rw [zeliskoDiag_apply, zeliskoUnitZeroDiag_apply]
  split_ifs <;> rfl

/-- Unified $n \times n$ matrix carrier parameterizing the elements of the Zelisko group of
`Matrix.diagonal (zeliskoDiag p k φ)`: unrestricted on the diagonal, above the diagonal, in the
first block-row, and in the third block-column; zero on the lower-left block $(k \le i, j < p)$;
scaled by $\varphi_i$ on $(p \le i < k, j < p)$; scaled by `telescopingWeight δ i j` on
$(p \le j \le i < k)$; and scaled by $\alpha_j$ on $(k \le i, p \le j < k)$. -/
def zeliskoFormMatrix {S : Type*} [CommRing S] {n : ℕ} (p k : ℕ) (φ δ α : ℕ → S)
    (h : Matrix (Fin n) (Fin n) S) : Matrix (Fin n) (Fin n) S :=
  Matrix.of fun i j ↦
    if j.1 < p then
      if i.1 < p then h i j
      else if i.1 < k then φ i.1 * h i j
      else 0
    else if j.1 < k then
      if i.1 < p then h i j
      else if i.1 < k then telescopingWeight δ i.1 j.1 * h i j
      else α j.1 * h i j
    else h i j

/-- Unapplied unfolding identity for `zeliskoFormMatrix`. -/
theorem zeliskoFormMatrix_def {S : Type*} [CommRing S] {n : ℕ} (p k : ℕ) (φ δ α : ℕ → S)
    (h : Matrix (Fin n) (Fin n) S) :
    zeliskoFormMatrix p k φ δ α h =
      Matrix.of fun i j ↦
        if j.1 < p then
          if i.1 < p then h i j
          else if i.1 < k then φ i.1 * h i j
          else 0
        else if j.1 < k then
          if i.1 < p then h i j
          else if i.1 < k then telescopingWeight δ i.1 j.1 * h i j
          else α j.1 * h i j
        else h i j := by
  rfl

/-- Entrywise evaluation of `zeliskoFormMatrix`. -/
@[simp, grind =]
theorem zeliskoFormMatrix_apply {S : Type*} [CommRing S] {n : ℕ} (p k : ℕ) (φ δ α : ℕ → S)
    (h : Matrix (Fin n) (Fin n) S) (i j : Fin n) :
    zeliskoFormMatrix p k φ δ α h i j =
      if j.1 < p then
        if i.1 < p then h i j
        else if i.1 < k then φ i.1 * h i j
        else 0
      else if j.1 < k then
        if i.1 < p then h i j
        else if i.1 < k then telescopingWeight δ i.1 j.1 * h i j
        else α j.1 * h i j
      else h i j := by
  rfl

/-- On and above the main diagonal ($i \le j$), `zeliskoFormMatrix` coincides with `h`. -/
theorem zeliskoFormMatrix_of_le {S : Type*} [CommRing S] {n p k : ℕ} (φ δ α : ℕ → S)
    (h : Matrix (Fin n) (Fin n) S) {i j : Fin n} (hij : i.1 ≤ j.1) :
    zeliskoFormMatrix p k φ δ α h i j = h i j := by
  rw [zeliskoFormMatrix_apply]
  split_ifs <;> first | rfl | omega | rw [telescopingWeight_of_le δ hij, one_mul]

/-- On the entire first block-row ($i < p$, covering blocks $(1,1)$, $(1,2)$, and $(1,3)$),
`zeliskoFormMatrix` coincides with `h`. -/
theorem zeliskoFormMatrix_of_row_lt {S : Type*} [CommRing S] {n p k : ℕ} (φ δ α : ℕ → S)
    (h : Matrix (Fin n) (Fin n) S) {i : Fin n} (hi : i.1 < p) (j : Fin n) :
    zeliskoFormMatrix p k φ δ α h i j = h i j := by
  rw [zeliskoFormMatrix_apply]
  split_ifs <;> rfl

/-- On the entire third block-column ($p \le j$ and $k \le j$, covering blocks $(1,3)$, $(2,3)$,
and $(3,3)$), `zeliskoFormMatrix` coincides with `h`. -/
theorem zeliskoFormMatrix_of_col_ge {S : Type*} [CommRing S] {n p k : ℕ} (φ δ α : ℕ → S)
    (h : Matrix (Fin n) (Fin n) S) (i : Fin n) {j : Fin n} (hpj : p ≤ j.1) (hkj : k ≤ j.1) :
    zeliskoFormMatrix p k φ δ α h i j = h i j := by
  rw [zeliskoFormMatrix_apply]
  split_ifs <;> first | rfl | omega

/-- Evaluation of `zeliskoFormMatrix` on block $(2, 1)$ ($p \le i < k$, $j < p$). -/
theorem zeliskoFormMatrix_block21 {S : Type*} [CommRing S] {n p k : ℕ} (φ δ α : ℕ → S)
    (h : Matrix (Fin n) (Fin n) S) {i j : Fin n} (hpi : p ≤ i.1) (hik : i.1 < k)
    (hjp : j.1 < p) :
    zeliskoFormMatrix p k φ δ α h i j = φ i.1 * h i j := by
  rw [zeliskoFormMatrix_apply]
  split_ifs <;> first | rfl | omega

/-- Evaluation of `zeliskoFormMatrix` on block $(2, 2)$ (and all entries with $i < k$ and
$p \le j$). -/
theorem zeliskoFormMatrix_block22 {S : Type*} [CommRing S] {n p k : ℕ} (φ δ α : ℕ → S)
    (h : Matrix (Fin n) (Fin n) S) {i j : Fin n} (hik : i.1 < k) (hpj : p ≤ j.1) :
    zeliskoFormMatrix p k φ δ α h i j = telescopingWeight δ i.1 j.1 * h i j := by
  by_cases hij : i.1 ≤ j.1
  · rw [zeliskoFormMatrix_of_le φ δ α h hij, telescopingWeight_of_le δ hij, one_mul]
  · rw [zeliskoFormMatrix_apply]
    split_ifs <;> first | rfl | omega

/-- Evaluation of `zeliskoFormMatrix` on block $(3, 1)$ ($p \le i$, $k \le i$, $j < p$). -/
theorem zeliskoFormMatrix_block31 {S : Type*} [CommRing S] {n p k : ℕ} (φ δ α : ℕ → S)
    (h : Matrix (Fin n) (Fin n) S) {i j : Fin n} (hpi : p ≤ i.1) (hki : k ≤ i.1)
    (hjp : j.1 < p) :
    zeliskoFormMatrix p k φ δ α h i j = 0 := by
  rw [zeliskoFormMatrix_apply]
  split_ifs <;> first | rfl | omega

/-- Evaluation of `zeliskoFormMatrix` on block $(3, 2)$ ($k \le i$, $p \le j < k$). -/
theorem zeliskoFormMatrix_block32 {S : Type*} [CommRing S] {n p k : ℕ} (φ δ α : ℕ → S)
    (h : Matrix (Fin n) (Fin n) S) {i j : Fin n} (hki : k ≤ i.1) (hpj : p ≤ j.1)
    (hjk : j.1 < k) :
    zeliskoFormMatrix p k φ δ α h i j = α j.1 * h i j := by
  rw [zeliskoFormMatrix_apply]
  split_ifs <;> first | rfl | omega

/-- Over any commutative ring with $p \le k$, a matrix $M$ admits a representation
$M = \mathrm{zeliskoFormMatrix}\; p\; k\; \varphi\; \delta\; \alpha\; h$ if and only if its
strictly lower blocks satisfy the four entrywise zero/divisibility conditions. -/
theorem eq_zeliskoFormMatrix_iff {S : Type*} [CommRing S] {n p k : ℕ} (hpk : p ≤ k)
    (φ δ α : ℕ → S) (M : Matrix (Fin n) (Fin n) S) :
    (∃ h : Matrix (Fin n) (Fin n) S, M = zeliskoFormMatrix p k φ δ α h) ↔
      (∀ i j : Fin n, k ≤ i.1 → j.1 < p → M i j = 0) ∧
      (∀ i j : Fin n, p ≤ i.1 → i.1 < k → j.1 < p → φ i.1 ∣ M i j) ∧
      (∀ i j : Fin n, p ≤ j.1 → j.1 < i.1 → i.1 < k → telescopingWeight δ i.1 j.1 ∣ M i j) ∧
      (∀ i j : Fin n, k ≤ i.1 → p ≤ j.1 → j.1 < k → α j.1 ∣ M i j) := by
  classical
  refine ⟨?_, ?_⟩
  · rintro ⟨h, rfl⟩
    exact ⟨fun i j hki hjp ↦ zeliskoFormMatrix_block31 φ δ α h (hpk.trans hki) hki hjp,
      fun i j hpi hik hjp ↦ ⟨h i j, zeliskoFormMatrix_block21 φ δ α h hpi hik hjp⟩,
      fun i j hpj _ hik ↦ ⟨h i j, zeliskoFormMatrix_block22 φ δ α h hik hpj⟩,
      fun i j hki hpj hjk ↦ ⟨h i j, zeliskoFormMatrix_block32 φ δ α h hki hpj hjk⟩⟩
  · rintro ⟨h31, h21, h22, h32⟩
    let cMat : S → Matrix (Fin n) (Fin n) S := fun x ↦ Matrix.of fun _ _ ↦ x
    have hex : ∀ i j : Fin n, ∃ x : S, zeliskoFormMatrix p k φ δ α (cMat x) i j = M i j := by
      intro i j
      by_cases hij : i.1 ≤ j.1
      · exact ⟨M i j, zeliskoFormMatrix_of_le φ δ α _ hij⟩
      · by_cases hip : i.1 < p
        · exact ⟨M i j, zeliskoFormMatrix_of_row_lt φ δ α _ hip j⟩
        · by_cases hik : i.1 < k
          · by_cases hjp : j.1 < p
            · rcases h21 i j (not_lt.mp hip) hik hjp with ⟨x, hx⟩
              exact ⟨x, (zeliskoFormMatrix_block21 φ δ α _ (not_lt.mp hip) hik hjp).trans hx.symm⟩
            · rcases h22 i j (not_lt.mp hjp) (not_le.mp hij) hik with ⟨x, hx⟩
              exact ⟨x, (zeliskoFormMatrix_block22 φ δ α _ hik (not_lt.mp hjp)).trans hx.symm⟩
          · by_cases hjp : j.1 < p
            · exact ⟨0, (zeliskoFormMatrix_block31 φ δ α _ (not_lt.mp hip)
                (not_lt.mp hik) hjp).trans (h31 i j (not_lt.mp hik) hjp).symm⟩
            · by_cases hjk : j.1 < k
              · rcases h32 i j (not_lt.mp hik) (not_lt.mp hjp) hjk with ⟨x, hx⟩
                exact ⟨x, (zeliskoFormMatrix_block32 φ δ α _ (not_lt.mp hik)
                  (not_lt.mp hjp) hjk).trans hx.symm⟩
              · exact ⟨M i j, zeliskoFormMatrix_of_col_ge φ δ α _ i (not_lt.mp hjp) (not_lt.mp hjk)⟩
    refine ⟨Matrix.of fun i j ↦ (hex i j).choose, ?_⟩
    ext i j
    exact (hex i j).choose_spec.symm

end Carriers

/-! ### Master characterization of the Zelisko group over Bézout quotients -/

section MasterTheorem

/-- Existence of step generating solutions $\delta_r$ and annihilator generators $\alpha_j$ along
any finite divisibility chain $\varphi_p \mid \varphi_{p+1} \mid \cdots \mid \varphi_{k-1}$ in
$R / (m)$ over a Bézout domain $R$ of almost stable range one ($m \neq 0$). -/
theorem exists_zeliskoChainData {R : Type*} [CommRing R] [IsDomain R] [IsBezout R]
    [Ring.HasAlmostStableRangeOne R] {m : R} (hm0 : m ≠ 0) {p k : ℕ}
    (φ : ℕ → R ⧸ Ideal.span {m})
    (hφ_dvd : ∀ r, p ≤ r → r + 1 < k → φ r ∣ φ (r + 1)) :
    ∃ δ α : ℕ → R ⧸ Ideal.span {m},
      (∀ r, p ≤ r → r + 1 < k → IsGeneratingSolution (φ r) (φ (r + 1)) (δ r)) ∧
      (∀ j, p ≤ j → j < k →
        (⊥ : Ideal (R ⧸ Ideal.span {m})).colon {φ j} = Ideal.span {α j}) := by
  classical
  have hδ_ex : ∀ r : ℕ, ∃ x : R ⧸ Ideal.span {m},
      p ≤ r → r + 1 < k → IsGeneratingSolution (φ r) (φ (r + 1)) x := by
    intro r
    by_cases hr : p ≤ r ∧ r + 1 < k
    · rcases hφ_dvd r hr.1 hr.2 with ⟨y, hy⟩
      obtain ⟨x₀, hx₀⟩ := exists_isGeneratingSolution hm0 ⟨y, hy.symm⟩
      exact ⟨x₀, fun _ _ ↦ hx₀⟩
    · exact ⟨0, fun hpr hrk ↦ False.elim (hr ⟨hpr, hrk⟩)⟩
  let δ : ℕ → R ⧸ Ideal.span {m} := fun r ↦ (hδ_ex r).choose
  have hδ : ∀ r, p ≤ r → r + 1 < k → IsGeneratingSolution (φ r) (φ (r + 1)) (δ r) :=
    fun r ↦ (hδ_ex r).choose_spec
  obtain ⟨α, hα, _, _⟩ := exists_coherent_annihilators_of_chain hm0 hδ
  exact ⟨δ, α, hδ, hα⟩

private def zeliskoStepWeight {S : Type*} [One S] (p k : ℕ) (φ δ α : ℕ → S) (r : ℕ) : S :=
  if r + 1 < p then 1
  else if r + 1 = p then φ p
  else if r + 1 < k then δ r
  else if r + 1 = k then α (k - 1)
  else 1

private theorem zeliskoStepWeight_of_lt_left {S : Type*} [One S] {p k r : ℕ}
    (φ δ α : ℕ → S) (hr : r + 1 < p) : zeliskoStepWeight p k φ δ α r = 1 := by
  dsimp [zeliskoStepWeight]; rw [ite_eq_left_iff.mpr fun h ↦ absurd hr h]

private theorem zeliskoStepWeight_of_eq_left {S : Type*} [One S] {p k r : ℕ}
    (φ δ α : ℕ → S) (hr : r + 1 = p) : zeliskoStepWeight p k φ δ α r = φ p := by
  dsimp [zeliskoStepWeight]; split_ifs <;> first | rfl | omega

private theorem zeliskoStepWeight_of_mem {S : Type*} [One S] {p k r : ℕ}
    (φ δ α : ℕ → S) (hpr : p ≤ r) (hrk : r + 1 < k) : zeliskoStepWeight p k φ δ α r = δ r := by
  dsimp [zeliskoStepWeight]; split_ifs <;> first | rfl | omega

private theorem zeliskoStepWeight_of_eq_right {S : Type*} [One S] {p k r : ℕ}
    (hpk : p < k) (φ δ α : ℕ → S) (hr : r + 1 = k) :
    zeliskoStepWeight p k φ δ α r = α (k - 1) := by
  dsimp [zeliskoStepWeight]; split_ifs <;> first | rfl | omega

private theorem zeliskoStepWeight_of_le_right {S : Type*} [One S] {p k r : ℕ}
    (hpk : p ≤ k) (φ δ α : ℕ → S) (hkr : k ≤ r) : zeliskoStepWeight p k φ δ α r = 1 := by
  dsimp [zeliskoStepWeight]; split_ifs <;> first | rfl | omega

private theorem telescopingWeight_zeliskoStepWeight_lt_left {S : Type*} [CommRing S] {p k a b : ℕ}
    (φ δ α : ℕ → S) (hb : b < p) :
    telescopingWeight (zeliskoStepWeight p k φ δ α) b a = 1 := by
  rw [telescopingWeight_eq_prod_Ico]
  exact Finset.prod_eq_one fun r hr ↦
    zeliskoStepWeight_of_lt_left φ δ α (by rw [Finset.mem_Ico] at hr; omega)

private theorem telescopingWeight_zeliskoStepWeight_mem {S : Type*} [CommRing S] {p k a b : ℕ}
    (φ δ α : ℕ → S) (hpa : p ≤ a) (hbk : b < k) :
    telescopingWeight (zeliskoStepWeight p k φ δ α) b a = telescopingWeight δ b a := by
  rw [telescopingWeight_eq_prod_Ico, telescopingWeight_eq_prod_Ico]
  exact Finset.prod_congr rfl fun r hr ↦ by
    rw [Finset.mem_Ico] at hr; exact zeliskoStepWeight_of_mem φ δ α (by omega) (by omega)

private theorem telescopingWeight_zeliskoStepWeight_le_right {S : Type*} [CommRing S]
    {p k a b : ℕ} (hpk : p ≤ k) (φ δ α : ℕ → S) (hka : k ≤ a) :
    telescopingWeight (zeliskoStepWeight p k φ δ α) b a = 1 := by
  rw [telescopingWeight_eq_prod_Ico]
  exact Finset.prod_eq_one fun r hr ↦
    zeliskoStepWeight_of_le_right hpk φ δ α (by rw [Finset.mem_Ico] at hr; omega)

private theorem telescopingWeight_zeliskoStepWeight_lt_mem {S : Type*} [CommRing S] {p k a b : ℕ}
    {φ δ α : ℕ → S} (hδ_mul : ∀ r, p ≤ r → r + 1 < k → φ r * δ r = φ (r + 1))
    (ha : a < p) (hpb : p ≤ b) (hbk : b < k) :
    telescopingWeight (zeliskoStepWeight p k φ δ α) b a = φ b := by
  have hp1 : a ≤ p - 1 := by omega
  have hp2 : p - 1 ≤ p := Nat.sub_le p 1
  have hp_eq : p - 1 + 1 = p := by omega
  have hstep : telescopingWeight (zeliskoStepWeight p k φ δ α) p (p - 1) = φ p := by
    have hs := telescopingWeight_succ_self (zeliskoStepWeight p k φ δ α) (p - 1)
    rwa [hp_eq, zeliskoStepWeight_of_eq_left φ δ α hp_eq] at hs
  have hleft : telescopingWeight (zeliskoStepWeight p k φ δ α) (p - 1) a = 1 :=
    telescopingWeight_zeliskoStepWeight_lt_left φ δ α (by omega)
  rw [← telescopingWeight_mul_telescopingWeight (zeliskoStepWeight p k φ δ α) (hp1.trans hp2) hpb,
    ← telescopingWeight_mul_telescopingWeight (zeliskoStepWeight p k φ δ α) hp1 hp2,
    hleft, mul_one, hstep, telescopingWeight_zeliskoStepWeight_mem φ δ α (le_refl p) hbk,
    mul_comm]
  exact mul_telescopingWeight_eq φ δ hpb fun r hpr hrb ↦ hδ_mul r hpr (by omega)

private theorem telescopingWeight_zeliskoStepWeight_mem_ge {S : Type*} [CommRing S] {p k a b : ℕ}
    (hpk : p < k) {φ δ α : ℕ → S}
    (hα_mul : ∀ j₁ j₂, p ≤ j₁ → j₁ ≤ j₂ → j₂ < k → telescopingWeight δ j₂ j₁ * α j₂ = α j₁)
    (hpa : p ≤ a) (hak : a < k) (hkb : k ≤ b) :
    telescopingWeight (zeliskoStepWeight p k φ δ α) b a = α a := by
  have hk1 : a ≤ k - 1 := by omega
  have hk2 : k - 1 ≤ k := Nat.sub_le k 1
  have hk_eq : k - 1 + 1 = k := by omega
  have hstep : telescopingWeight (zeliskoStepWeight p k φ δ α) k (k - 1) = α (k - 1) := by
    have hs := telescopingWeight_succ_self (zeliskoStepWeight p k φ δ α) (k - 1)
    rwa [hk_eq, zeliskoStepWeight_of_eq_right hpk φ δ α hk_eq] at hs
  have hmid : telescopingWeight (zeliskoStepWeight p k φ δ α) (k - 1) a =
      telescopingWeight δ (k - 1) a :=
    telescopingWeight_zeliskoStepWeight_mem φ δ α hpa (by omega)
  rw [← telescopingWeight_mul_telescopingWeight (zeliskoStepWeight p k φ δ α) (hk1.trans hk2) hkb,
    ← telescopingWeight_mul_telescopingWeight (zeliskoStepWeight p k φ δ α) hk1 hk2,
    telescopingWeight_zeliskoStepWeight_le_right hpk.le φ δ α (le_refl k), one_mul,
    hstep, hmid, mul_comm]
  exact hα_mul a (k - 1) hpa hk1 (by omega)

private theorem telescopingWeight_zeliskoStepWeight_lt_ge {S : Type*} [CommRing S] {p k a b : ℕ}
    (hpk : p < k) {φ δ α : ℕ → S}
    (hδ_mul : ∀ r, p ≤ r → r + 1 < k → φ r * δ r = φ (r + 1))
    (hα_mul : ∀ j₁ j₂, p ≤ j₁ → j₁ ≤ j₂ → j₂ < k → telescopingWeight δ j₂ j₁ * α j₂ = α j₁)
    (hα_zero : φ p * α p = 0) (ha : a < p) (hkb : k ≤ b) :
    telescopingWeight (zeliskoStepWeight p k φ δ α) b a = 0 := by
  rw [← telescopingWeight_mul_telescopingWeight (zeliskoStepWeight p k φ δ α)
      ha.le (hpk.le.trans hkb),
    telescopingWeight_zeliskoStepWeight_mem_ge hpk hα_mul (le_refl p) hpk hkb,
    telescopingWeight_zeliskoStepWeight_lt_mem hδ_mul ha (le_refl p) hpk,
    mul_comm, hα_zero]

private theorem leftWeightedMatrix_zeliskoStepWeight_eq {S : Type*} [CommRing S] {n p k : ℕ}
    (hpk : p < k) {φ δ α : ℕ → S}
    (hδ_mul : ∀ r, p ≤ r → r + 1 < k → φ r * δ r = φ (r + 1))
    (hα_mul : ∀ j₁ j₂, p ≤ j₁ → j₁ ≤ j₂ → j₂ < k → telescopingWeight δ j₂ j₁ * α j₂ = α j₁)
    (hα_zero : φ p * α p = 0) (h : Matrix (Fin n) (Fin n) S) :
    leftWeightedMatrix (zeliskoStepWeight p k φ δ α) h = zeliskoFormMatrix p k φ δ α h := by
  ext i j
  rw [leftWeightedMatrix_apply]
  by_cases hij : i.1 ≤ j.1
  · rw [telescopingWeight_of_le _ hij, one_mul, zeliskoFormMatrix_of_le φ δ α h hij]
  · have hji : j.1 < i.1 := not_le.mp hij
    by_cases hip : i.1 < p
    · rw [telescopingWeight_zeliskoStepWeight_lt_left φ δ α hip, one_mul,
        zeliskoFormMatrix_of_row_lt φ δ α h hip]
    · have hpi : p ≤ i.1 := not_lt.mp hip
      by_cases hik : i.1 < k
      · by_cases hjp : j.1 < p
        · rw [telescopingWeight_zeliskoStepWeight_lt_mem hδ_mul hjp hpi hik,
            zeliskoFormMatrix_block21 φ δ α h hpi hik hjp]
        · rw [telescopingWeight_zeliskoStepWeight_mem φ δ α (not_lt.mp hjp) hik,
            zeliskoFormMatrix_block22 φ δ α h hik (not_lt.mp hjp)]
      · have hki : k ≤ i.1 := not_lt.mp hik
        by_cases hjp : j.1 < p
        · rw [telescopingWeight_zeliskoStepWeight_lt_ge hpk hδ_mul hα_mul hα_zero hjp hki,
            zero_mul, zeliskoFormMatrix_block31 φ δ α h hpi hki hjp]
        · have hpj : p ≤ j.1 := not_lt.mp hjp
          by_cases hjk : j.1 < k
          · rw [telescopingWeight_zeliskoStepWeight_mem_ge hpk hα_mul hpj hjk hki,
              zeliskoFormMatrix_block32 φ δ α h hki hpj hjk]
          · rw [telescopingWeight_zeliskoStepWeight_le_right hpk.le φ δ α (not_lt.mp hjk),
              one_mul, zeliskoFormMatrix_of_col_ge φ δ α h i hpj (not_lt.mp hjk)]

private theorem zeliskoDiag_eq_mul_telescopingWeight {S : Type*} [CommRing S] {n p k : ℕ}
    (hpk : p < k) {φ δ α : ℕ → S}
    (hδ_mul : ∀ r, p ≤ r → r + 1 < k → φ r * δ r = φ (r + 1))
    (hα_mul : ∀ j₁ j₂, p ≤ j₁ → j₁ ≤ j₂ → j₂ < k → telescopingWeight δ j₂ j₁ * α j₂ = α j₁)
    (hα_ann : ∀ j, p ≤ j → j < k → φ j * α j = 0)
    {i j : Fin n} (hij : i.1 < j.1) :
    zeliskoDiag p k φ j =
      zeliskoDiag p k φ i * telescopingWeight (zeliskoStepWeight p k φ δ α) j.1 i.1 := by
  by_cases hjp : j.1 < p
  · rw [zeliskoDiag_of_lt_left φ hjp, zeliskoDiag_of_lt_left φ (hij.trans hjp),
      telescopingWeight_zeliskoStepWeight_lt_left φ δ α hjp, mul_one]
  · have hpj : p ≤ j.1 := not_lt.mp hjp
    by_cases hjk : j.1 < k
    · rw [zeliskoDiag_of_mem φ hpj hjk]
      by_cases hip : i.1 < p
      · rw [zeliskoDiag_of_lt_left φ hip, one_mul,
          (telescopingWeight_zeliskoStepWeight_lt_mem hδ_mul hip hpj hjk).symm]
      · have hpi : p ≤ i.1 := not_lt.mp hip
        rw [zeliskoDiag_of_mem φ hpi (hij.trans hjk),
          telescopingWeight_zeliskoStepWeight_mem φ δ α hpi hjk,
          mul_telescopingWeight_eq φ δ hij.le fun r hri hrj ↦
            hδ_mul r (hpi.trans hri) (by omega)]
    · have hkj : k ≤ j.1 := not_lt.mp hjk
      rw [zeliskoDiag_of_le_right φ hpj hkj]
      by_cases hip : i.1 < p
      · rw [zeliskoDiag_of_lt_left φ hip, one_mul,
          (telescopingWeight_zeliskoStepWeight_lt_ge hpk hδ_mul hα_mul
            (hα_ann p (le_refl p) hpk) hip hkj).symm]
      · have hpi : p ≤ i.1 := not_lt.mp hip
        by_cases hik : i.1 < k
        · rw [zeliskoDiag_of_mem φ hpi hik,
            telescopingWeight_zeliskoStepWeight_mem_ge hpk hα_mul hpi hik hkj,
            hα_ann i.1 hpi hik]
        · rw [zeliskoDiag_of_le_right φ hpi (not_lt.mp hik), zero_mul]

private theorem telescopingWeight_zeliskoStepWeight_comm_zeliskoDiag {S : Type*} [CommRing S]
    {n p k : ℕ} (hpk : p < k) {φ δ α : ℕ → S}
    (hδ_mul : ∀ r, p ≤ r → r + 1 < k → φ r * δ r = φ (r + 1))
    (hα_mul : ∀ j₁ j₂, p ≤ j₁ → j₁ ≤ j₂ → j₂ < k → telescopingWeight δ j₂ j₁ * α j₂ = α j₁)
    (hα_ann : ∀ j, p ≤ j → j < k → φ j * α j = 0)
    (i j : Fin n) :
    telescopingWeight (zeliskoStepWeight p k φ δ α) i.1 j.1 * zeliskoDiag p k φ j =
      zeliskoDiag p k φ i * telescopingWeight (zeliskoStepWeight p k φ δ α) j.1 i.1 := by
  rcases lt_trichotomy i.1 j.1 with hij | hij | hji
  · rw [telescopingWeight_of_le _ hij.le, one_mul]
    exact zeliskoDiag_eq_mul_telescopingWeight hpk hδ_mul hα_mul hα_ann hij
  · have h_eq : i = j := Fin.ext hij
    subst h_eq
    rw [telescopingWeight_self, one_mul, mul_one]
  · rw [telescopingWeight_of_le _ hji.le, mul_one,
      zeliskoDiag_eq_mul_telescopingWeight hpk hδ_mul hα_mul hα_ann hji, mul_comm]

/-- **Master Zelisko group characterization**: over the quotient $R / (m)$ ($m \neq 0$) of a
Bézout domain $R$ of almost stable range one, for $p < k$, step generating solutions $\delta_r$ of
$\varphi_r x = \varphi_{r+1}$ ($p \le r$, $r + 1 < k$), and generators $\alpha_j$ of the
annihilator ideals $\mathrm{Ann}(\varphi_j)$ ($p \le j < k$), an invertible matrix
$H \in \mathrm{GL}_n(R / (m))$ belongs to the Zelisko group of
$\mathrm{diag}(\mathrm{zeliskoDiag}\; p\; k\; \varphi)$ if and only if $H$ is of the form
`zeliskoFormMatrix p k φ δ α h` for some matrix $h$. -/
theorem mem_zeliskoGroup_zeliskoDiag_iff {R : Type*} [CommRing R] [IsDomain R] [IsBezout R]
    [Ring.HasAlmostStableRangeOne R] {m : R} (hm0 : m ≠ 0) {n p k : ℕ} (hpk : p < k)
    {φ δ α : ℕ → R ⧸ Ideal.span {m}}
    (hδ : ∀ r, p ≤ r → r + 1 < k → IsGeneratingSolution (φ r) (φ (r + 1)) (δ r))
    (hα : ∀ j, p ≤ j → j < k →
      (⊥ : Ideal (R ⧸ Ideal.span {m})).colon {φ j} = Ideal.span {α j})
    (H : Matrix.GeneralLinearGroup (Fin n) (R ⧸ Ideal.span {m})) :
    H ∈ zeliskoGroup (Matrix.diagonal (zeliskoDiag p k φ)) ↔
      ∃ h : Matrix (Fin n) (Fin n) (R ⧸ Ideal.span {m}),
        (H : Matrix (Fin n) (Fin n) (R ⧸ Ideal.span {m})) = zeliskoFormMatrix p k φ δ α h := by
  classical
  refine ⟨?_, ?_⟩
  · rw [mem_zeliskoGroup_iff, eq_zeliskoFormMatrix_iff hpk.le]
    rintro ⟨S, hHS⟩
    have hEq9 : ∀ i j : Fin n,
        (H : Matrix (Fin n) (Fin n) (R ⧸ Ideal.span {m})) i j * zeliskoDiag p k φ j =
          zeliskoDiag p k φ i * (S : Matrix (Fin n) (Fin n) (R ⧸ Ideal.span {m})) i j := by
      intro i j
      have hij := congr_arg (fun M ↦ M i j) hHS
      rwa [Matrix.mul_diagonal, Matrix.diagonal_mul] at hij
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro i j hki hjp
      have h := hEq9 i j
      rw [zeliskoDiag_of_lt_left φ hjp, mul_one,
        zeliskoDiag_of_le_right φ (hpk.le.trans hki) hki, zero_mul] at h
      exact h
    · intro i j hpi hik hjp
      have h := hEq9 i j
      rw [zeliskoDiag_of_lt_left φ hjp, mul_one, zeliskoDiag_of_mem φ hpi hik] at h
      exact ⟨(S : Matrix (Fin n) (Fin n) (R ⧸ Ideal.span {m})) i j, h⟩
    · intro i j hpj hji hik
      have h := hEq9 i j
      rw [zeliskoDiag_of_mem φ hpj (hji.trans hik),
        zeliskoDiag_of_mem φ (hpj.trans hji.le) hik, mul_comm] at h
      have hgen := isGeneratingSolution_telescopingWeight hm0 φ δ hji.le fun r hjr hri ↦
        hδ r (hpj.trans hjr) (by omega)
      exact dvd_of_mul_eq_mul_of_isGeneratingSolution hgen h
    · intro i j hki hpj hjk
      have h := hEq9 i j
      rw [zeliskoDiag_of_mem φ hpj hjk,
        zeliskoDiag_of_le_right φ (hpk.le.trans hki) hki, zero_mul] at h
      have hmem : (H : Matrix (Fin n) (Fin n) (R ⧸ Ideal.span {m})) i j ∈
          (⊥ : Ideal (R ⧸ Ideal.span {m})).colon {φ j.1} := by
        rw [Submodule.mem_colon_singleton, smul_eq_mul, Submodule.mem_bot]
        exact h
      rw [hα j.1 hpj hjk, Ideal.mem_span_singleton] at hmem
      exact hmem
  · rintro ⟨h, hH_eq⟩
    obtain ⟨αTilde, hαTilde_colon, _, hαTilde_mul⟩ :=
      exists_coherent_annihilators_of_chain hm0 hδ
    have hc_ex : ∀ j : ℕ, ∃ c : R ⧸ Ideal.span {m},
        p ≤ j → j < k → α j = αTilde j * c := by
      intro j
      by_cases hj : p ≤ j ∧ j < k
      · have hmem : α j ∈ Ideal.span {αTilde j} := by
          rw [← hαTilde_colon j hj.1 hj.2, hα j hj.1 hj.2]
          exact Ideal.mem_span_singleton_self (α j)
        rcases Ideal.mem_span_singleton.mp hmem with ⟨c, hc⟩
        exact ⟨c, fun _ _ ↦ hc⟩
      · exact ⟨0, fun hpj hjk ↦ False.elim (hj ⟨hpj, hjk⟩)⟩
    let c : ℕ → R ⧸ Ideal.span {m} := fun j ↦ (hc_ex j).choose
    have hc : ∀ j, p ≤ j → j < k → α j = αTilde j * c j := fun j ↦ (hc_ex j).choose_spec
    let hTilde : Matrix (Fin n) (Fin n) (R ⧸ Ideal.span {m}) :=
      Matrix.of fun i j ↦
        if k ≤ i.1 ∧ p ≤ j.1 ∧ j.1 < k then c j.1 * h i j else h i j
    have hForm_eq : zeliskoFormMatrix p k φ δ α h = zeliskoFormMatrix p k φ δ αTilde hTilde := by
      ext i j
      by_cases hcond : k ≤ i.1 ∧ p ≤ j.1 ∧ j.1 < k
      · rw [zeliskoFormMatrix_block32 φ δ α h hcond.1 hcond.2.1 hcond.2.2,
          zeliskoFormMatrix_block32 φ δ αTilde hTilde hcond.1 hcond.2.1 hcond.2.2]
        dsimp [hTilde]
        rw [ite_eq_left_iff.mpr fun hnot ↦ absurd hcond hnot,
          hc j.1 hcond.2.1 hcond.2.2, mul_assoc]
      · have hTilde_eq : hTilde i j = h i j := by
          dsimp [hTilde]
          exact ite_eq_right_iff.mpr fun hc' ↦ absurd hc' hcond
        rw [zeliskoFormMatrix_apply, zeliskoFormMatrix_apply, hTilde_eq]
        split_ifs <;> first | rfl | exact False.elim (hcond ⟨by omega, by omega, by omega⟩)
    have hδ_mul : ∀ r, p ≤ r → r + 1 < k → φ r * δ r = φ (r + 1) :=
      fun r hpr hrk ↦ (hδ r hpr hrk).mul_eq
    have hαTilde_ann : ∀ j, p ≤ j → j < k → φ j * αTilde j = 0 := by
      intro j hpj hjk
      have hmem : αTilde j ∈ (⊥ : Ideal (R ⧸ Ideal.span {m})).colon {φ j} := by
        rw [hαTilde_colon j hpj hjk]
        exact Ideal.mem_span_singleton_self (αTilde j)
      rw [Submodule.mem_colon_singleton, smul_eq_mul, Submodule.mem_bot, mul_comm] at hmem
      exact hmem
    let w := zeliskoStepWeight p k φ δ αTilde
    have hLeft : leftWeightedMatrix w hTilde =
        (H : Matrix (Fin n) (Fin n) (R ⧸ Ideal.span {m})) := by
      rw [leftWeightedMatrix_zeliskoStepWeight_eq hpk hδ_mul hαTilde_mul
        (hαTilde_ann p (le_refl p) hpk) hTilde, ← hForm_eq, hH_eq]
    have hRightUnit : IsUnit (rightWeightedMatrix w hTilde) := by
      rw [← lemma4_isUnit_iff, hLeft]
      exact H.isUnit
    rw [mem_zeliskoGroup_iff]
    refine ⟨hRightUnit.unit, ?_⟩
    rw [hRightUnit.unit_spec, ← hLeft]
    ext i j
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul, leftWeightedMatrix_apply,
      rightWeightedMatrix_apply]
    calc
      telescopingWeight w i.1 j.1 * hTilde i j * zeliskoDiag p k φ j
          = (telescopingWeight w i.1 j.1 * zeliskoDiag p k φ j) * hTilde i j := by ring
      _ = (zeliskoDiag p k φ i * telescopingWeight w j.1 i.1) * hTilde i j := by
            rw [telescopingWeight_zeliskoStepWeight_comm_zeliskoDiag hpk hδ_mul hαTilde_mul
              hαTilde_ann i j]
      _ = zeliskoDiag p k φ i * (telescopingWeight w j.1 i.1 * hTilde i j) := by ring

/-- Entrywise divisibility characterization of membership in the Zelisko group of
$\mathrm{diag}(\mathrm{zeliskoDiag}\; p\; k\; \varphi)$ over $R / (m)$. -/
theorem mem_zeliskoGroup_zeliskoDiag_entrywise_iff {R : Type*} [CommRing R] [IsDomain R]
    [IsBezout R] [Ring.HasAlmostStableRangeOne R] {m : R} (hm0 : m ≠ 0) {n p k : ℕ}
    (hpk : p < k) {φ δ α : ℕ → R ⧸ Ideal.span {m}}
    (hδ : ∀ r, p ≤ r → r + 1 < k → IsGeneratingSolution (φ r) (φ (r + 1)) (δ r))
    (hα : ∀ j, p ≤ j → j < k →
      (⊥ : Ideal (R ⧸ Ideal.span {m})).colon {φ j} = Ideal.span {α j})
    (H : Matrix.GeneralLinearGroup (Fin n) (R ⧸ Ideal.span {m})) :
    H ∈ zeliskoGroup (Matrix.diagonal (zeliskoDiag p k φ)) ↔
      (∀ i j : Fin n, k ≤ i.1 → j.1 < p → H i j = 0) ∧
      (∀ i j : Fin n, p ≤ i.1 → i.1 < k → j.1 < p → φ i.1 ∣ H i j) ∧
      (∀ i j : Fin n, p ≤ j.1 → j.1 < i.1 → i.1 < k → telescopingWeight δ i.1 j.1 ∣ H i j) ∧
      (∀ i j : Fin n, k ≤ i.1 → p ≤ j.1 → j.1 < k → α j.1 ∣ H i j) := by
  rw [mem_zeliskoGroup_zeliskoDiag_iff hm0 hpk hδ hα H, eq_zeliskoFormMatrix_iff hpk.le]

end MasterTheorem

/-! ### General-ring characterization for $(1, 0)$-diagonal and block projectors -/

section UnitZeroBlock

/-- Over any commutative ring $S$, an invertible matrix $H \in \mathrm{GL}_n(S)$ belongs to the
Zelisko group of $\mathrm{diag}(1, \ldots, 1, 0, \ldots, 0)$ (`zeliskoUnitZeroDiag n s`) if and
only if its lower-left $(n - s) \times s$ block vanishes. -/
theorem mem_zeliskoGroup_zeliskoUnitZeroDiag_iff {S : Type*} [CommRing S] {n s : ℕ}
    (H : Matrix.GeneralLinearGroup (Fin n) S) :
    H ∈ zeliskoGroup (Matrix.diagonal (zeliskoUnitZeroDiag n s)) ↔
      ∀ i j : Fin n, s ≤ i.1 → j.1 < s → H i j = 0 := by
  refine ⟨?_, ?_⟩
  · rw [mem_zeliskoGroup_iff]
    rintro ⟨G, hHG⟩ i j hsi hjs
    have hij := congr_arg (fun M ↦ M i j) hHG
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul, zeliskoUnitZeroDiag_of_lt hjs, mul_one,
      zeliskoUnitZeroDiag_of_le hsi, zero_mul] at hij
    exact hij
  · intro h0
    rw [mem_zeliskoGroup_iff]
    rcases Nat.eq_zero_or_pos s with rfl | hs
    · refine ⟨1, ?_⟩
      ext i j
      rw [Matrix.mul_diagonal, Matrix.diagonal_mul,
        zeliskoUnitZeroDiag_of_le (Nat.zero_le j.1),
        zeliskoUnitZeroDiag_of_le (Nat.zero_le i.1), mul_zero, zero_mul]
    · let w : ℕ → S := fun r ↦ if r + 1 = s then 0 else 1
      have hw_zero : ∀ {a b : ℕ}, a < s → s ≤ b → telescopingWeight w b a = 0 := by
        intro a b has hsb
        rw [telescopingWeight_eq_prod_Ico]
        refine Finset.prod_eq_zero (Finset.mem_Ico.mpr ⟨by omega, by omega⟩) (i := s - 1) ?_
        dsimp [w]
        exact ite_eq_left_iff.mpr fun h ↦ absurd (by omega : s - 1 + 1 = s) h
      have hw_one : ∀ {a b : ℕ}, ¬ (a < s ∧ s ≤ b) → telescopingWeight w b a = 1 := by
        intro a b hnot
        rw [telescopingWeight_eq_prod_Ico]
        refine Finset.prod_eq_one fun r hr ↦ ?_
        rw [Finset.mem_Ico] at hr
        dsimp [w]
        exact ite_eq_right_iff.mpr fun hrs ↦ False.elim (hnot ⟨by omega, by omega⟩)
      have hLeft : leftWeightedMatrix w (H : Matrix (Fin n) (Fin n) S) =
          (H : Matrix (Fin n) (Fin n) S) := by
        ext i j
        rw [leftWeightedMatrix_apply]
        by_cases hcond : j.1 < s ∧ s ≤ i.1
        · rw [hw_zero hcond.1 hcond.2, zero_mul, h0 i j hcond.2 hcond.1]
        · rw [hw_one hcond, one_mul]
      have hRightUnit : IsUnit (rightWeightedMatrix w (H : Matrix (Fin n) (Fin n) S)) := by
        rw [← lemma4_isUnit_iff, hLeft]
        exact H.isUnit
      refine ⟨hRightUnit.unit, ?_⟩
      rw [hRightUnit.unit_spec]
      ext i j
      rw [Matrix.mul_diagonal, Matrix.diagonal_mul, rightWeightedMatrix_apply]
      by_cases his : i.1 < s
      · rw [zeliskoUnitZeroDiag_of_lt his, one_mul]
        by_cases hjs : j.1 < s
        · rw [zeliskoUnitZeroDiag_of_lt hjs, mul_one,
            hw_one (fun h ↦ absurd hjs (not_lt.mpr h.2)), one_mul]
        · rw [zeliskoUnitZeroDiag_of_le (not_lt.mp hjs), mul_zero,
            hw_zero his (not_lt.mp hjs), zero_mul]
      · rw [zeliskoUnitZeroDiag_of_le (not_lt.mp his), zero_mul]
        by_cases hjs : j.1 < s
        · rw [zeliskoUnitZeroDiag_of_lt hjs, mul_one]
          exact h0 i j (not_lt.mp his) hjs
        · rw [zeliskoUnitZeroDiag_of_le (not_lt.mp hjs), mul_zero]

/-- Over any commutative ring $S$, an invertible block matrix
$H \in \mathrm{GL}_{m_1 \oplus m_2}(S)$ belongs to the Zelisko group of
$\mathrm{fromBlocks}(1, 0, 0, 0)$ if and only if $H$ is block upper-triangular with invertible
diagonal blocks $M_{11} \in \mathrm{GL}_{m_1}(S)$ and $M_{22} \in \mathrm{GL}_{m_2}(S)$. -/
theorem mem_zeliskoGroup_fromBlocks_one_zero_iff {S : Type*} [CommRing S]
    {m₁ m₂ : Type*} [Fintype m₁] [Fintype m₂] [DecidableEq m₁] [DecidableEq m₂]
    (H : Matrix.GeneralLinearGroup (m₁ ⊕ m₂) S) :
    H ∈ zeliskoGroup (Matrix.fromBlocks (1 : Matrix m₁ m₁ S) 0 0 0) ↔
      ∃ (M₁₁ : Matrix.GeneralLinearGroup m₁ S) (M₁₂ : Matrix m₁ m₂ S)
        (M₂₂ : Matrix.GeneralLinearGroup m₂ S),
        (H : Matrix (m₁ ⊕ m₂) (m₁ ⊕ m₂) S) =
          Matrix.fromBlocks (M₁₁ : Matrix m₁ m₁ S) M₁₂ 0 (M₂₂ : Matrix m₂ m₂ S) := by
  refine ⟨?_, ?_⟩
  · rw [mem_zeliskoGroup_iff]
    rintro ⟨G, hHG⟩
    let A := (H : Matrix (m₁ ⊕ m₂) (m₁ ⊕ m₂) S).toBlocks₁₁
    let B := (H : Matrix (m₁ ⊕ m₂) (m₁ ⊕ m₂) S).toBlocks₁₂
    let C := (H : Matrix (m₁ ⊕ m₂) (m₁ ⊕ m₂) S).toBlocks₂₁
    let D := (H : Matrix (m₁ ⊕ m₂) (m₁ ⊕ m₂) S).toBlocks₂₂
    have hH_blocks : Matrix.fromBlocks A B C D = (H : Matrix (m₁ ⊕ m₂) (m₁ ⊕ m₂) S) :=
      Matrix.fromBlocks_toBlocks (H : Matrix (m₁ ⊕ m₂) (m₁ ⊕ m₂) S)
    have hG_blocks :
        Matrix.fromBlocks
            (G : Matrix (m₁ ⊕ m₂) (m₁ ⊕ m₂) S).toBlocks₁₁
            (G : Matrix (m₁ ⊕ m₂) (m₁ ⊕ m₂) S).toBlocks₁₂
            (G : Matrix (m₁ ⊕ m₂) (m₁ ⊕ m₂) S).toBlocks₂₁
            (G : Matrix (m₁ ⊕ m₂) (m₁ ⊕ m₂) S).toBlocks₂₂ =
          (G : Matrix (m₁ ⊕ m₂) (m₁ ⊕ m₂) S) :=
      Matrix.fromBlocks_toBlocks (G : Matrix (m₁ ⊕ m₂) (m₁ ⊕ m₂) S)
    rw [← hH_blocks, ← hG_blocks, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply] at hHG
    simp only [Matrix.mul_one, Matrix.mul_zero, Matrix.one_mul, Matrix.zero_mul, add_zero] at hHG
    have hC0 : C = 0 := by
      have h21 := congr_arg Matrix.toBlocks₂₁ hHG
      simpa only [Matrix.toBlocks_fromBlocks₂₁] using h21
    have hH_tri : (H : Matrix (m₁ ⊕ m₂) (m₁ ⊕ m₂) S) = Matrix.fromBlocks A B 0 D := by
      rw [← hH_blocks, hC0]
    have hUnit : IsUnit A ∧ IsUnit D := by
      rw [← Matrix.isUnit_fromBlocks_zero₂₁, ← hH_tri]
      exact H.isUnit
    refine ⟨hUnit.1.unit, B, hUnit.2.unit, ?_⟩
    rw [hUnit.1.unit_spec, hUnit.2.unit_spec, hH_tri]
  · rintro ⟨M₁₁, M₁₂, M₂₂, hH_eq⟩
    rw [mem_zeliskoGroup_iff]
    have hG_unit : IsUnit
        (Matrix.fromBlocks (M₁₁ : Matrix m₁ m₁ S) 0 0 (M₂₂ : Matrix m₂ m₂ S)) :=
      Matrix.isUnit_fromBlocks_zero₂₁.mpr ⟨M₁₁.isUnit, M₂₂.isUnit⟩
    refine ⟨hG_unit.unit, ?_⟩
    rw [hG_unit.unit_spec, hH_eq, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
    simp

end UnitZeroBlock

end

end Papers.arxiv_2201_02817
