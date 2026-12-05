module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yizheng Li, Dingguo Wang, "Cohomology and
   Deformation theory of Modified Rota-Baxter Leibniz algebras", arXiv:2211.09991v1,
   https://arxiv.org/abs/2211.09991v1. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_09991.Deformations

/-!
# Cohomological Rigidity of Modified Rota–Baxter Leibniz Algebras

This module formalizes Section 4.3 (Theorem 4.7) of Li and Wang (`arXiv:2211.09991`), proving that
a modified Rota–Baxter Leibniz algebra `(L, [·, ·], K)` with `H^2_MLeib(L, L) = 0`
(`Subsingleton (HMLeib2 hK (ModifiedRotaBaxterRep.regular R L hK))`) is rigid: every `1`-parameter
formal deformation is equivalent to the trivial deformation.

## Main declarations

- `obstructionBracket`, `obstructionOp`, `obstructionCochain`: the order-`N` obstruction
  `2`-cochain `(Obs_μ, Obs_K) ∈ C^2_MLeib(L, L)` built from a partial formal isomorphism up to
  order `N - 1`.
- `obstructionCochain_mem_mLeibCocycle`: proof that `(Obs_μ, Obs_K)` is a `2`-cocycle in
  `C^•_MLeib(L, L)` whenever the formal isomorphism equations hold at all orders `< N`.
- `isRigid_of_subsingleton_HMLeib2`: Theorem 4.7 showing that `H^2_MLeib(L, L) = 0` implies
  `IsRigid hK`.
-/

@[expose] public section

namespace Papers.arxiv_2211_09991

universe u v

/-! ### Antidiagonal reindexing helpers -/

section AntidiagonalReindex

private theorem sum_antidiagonal_swap {M : Type*} [AddCommMonoid M]
    (F : ℕ → ℕ → M) (n : ℕ) :
    (∑ ij ∈ Finset.antidiagonal n, F ij.1 ij.2) =
      ∑ ij ∈ Finset.antidiagonal n, F ij.2 ij.1 := by
  refine Finset.sum_nbij' Prod.swap Prod.swap ?_ ?_ ?_ ?_ ?_
  · intro ij hij; rw [Finset.mem_antidiagonal] at hij ⊢; dsimp; omega
  · intro ij hij; rw [Finset.mem_antidiagonal] at hij ⊢; dsimp; omega
  · intro _ _; rfl
  · intro _ _; rfl
  · intro _ _; rfl

private theorem sum_antidiagonal_assoc {M : Type*} [AddCommMonoid M]
    (F : ℕ → ℕ → ℕ → M) (n : ℕ) :
    (∑ ab ∈ Finset.antidiagonal n, ∑ ij ∈ Finset.antidiagonal ab.1, F ij.1 ij.2 ab.2) =
      ∑ bc ∈ Finset.antidiagonal n, ∑ jk ∈ Finset.antidiagonal bc.2, F bc.1 jk.1 jk.2 := by
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_nbij'
    (fun s ↦ ⟨(s.2.1, s.2.2 + s.1.2), (s.2.2, s.1.2)⟩)
    (fun t ↦ ⟨(t.1.1 + t.2.1, t.2.2), (t.1.1, t.2.1)⟩)
    ?_ ?_ ?_ ?_ ?_
  · intro s hs
    simp only [Finset.mem_sigma, Finset.mem_antidiagonal] at hs ⊢
    exact ⟨by omega, trivial⟩
  · intro t ht
    simp only [Finset.mem_sigma, Finset.mem_antidiagonal] at ht ⊢
    exact ⟨by omega, trivial⟩
  · intro ⟨⟨a, b⟩, ⟨i, j⟩⟩ hs
    simp only [Finset.mem_sigma, Finset.mem_antidiagonal] at hs
    rcases hs with ⟨_, rfl⟩
    rfl
  · intro ⟨⟨i, r⟩, ⟨j, b⟩⟩ ht
    simp only [Finset.mem_sigma, Finset.mem_antidiagonal] at ht
    rcases ht with ⟨_, rfl⟩
    rfl
  · intro _ _; rfl

private theorem sum_two_three_swap {M : Type*} [AddCommMonoid M]
    (F : ℕ → ℕ → ℕ → ℕ → ℕ → M) (n : ℕ) :
    (∑ ab ∈ Finset.antidiagonal n,
        ∑ ij ∈ Finset.antidiagonal ab.1, ∑ pqr ∈ Finset.antidiagonal ab.2,
          ∑ qr ∈ Finset.antidiagonal pqr.2, F ij.1 ij.2 pqr.1 qr.1 qr.2) =
      ∑ ip_rest ∈ Finset.antidiagonal n,
        ∑ ip ∈ Finset.antidiagonal ip_rest.1, ∑ jqr ∈ Finset.antidiagonal ip_rest.2,
          ∑ qr ∈ Finset.antidiagonal jqr.2, F ip.1 jqr.1 ip.2 qr.1 qr.2 := by
  have h1 : ∀ ab ∈ Finset.antidiagonal n,
      (∑ ij ∈ Finset.antidiagonal ab.1, ∑ pqr ∈ Finset.antidiagonal ab.2,
        ∑ qr ∈ Finset.antidiagonal pqr.2, F ij.1 ij.2 pqr.1 qr.1 qr.2) =
      ∑ pqr ∈ Finset.antidiagonal ab.2, ∑ ij ∈ Finset.antidiagonal ab.1,
        ∑ qr ∈ Finset.antidiagonal pqr.2, F ij.1 ij.2 pqr.1 qr.1 qr.2 :=
    fun _ _ ↦ Finset.sum_comm
  rw [Finset.sum_congr rfl h1]
  rw [sum_antidiagonal_swap (fun a b ↦ ∑ pqr ∈ Finset.antidiagonal b,
    ∑ ij ∈ Finset.antidiagonal a, ∑ qr ∈ Finset.antidiagonal pqr.2, F ij.1 ij.2 pqr.1 qr.1 qr.2) n]
  rw [sum_antidiagonal_assoc (fun p r a ↦ ∑ ij ∈ Finset.antidiagonal a,
    ∑ qr ∈ Finset.antidiagonal r, F ij.1 ij.2 p qr.1 qr.2) n]
  have h3 : ∀ bc ∈ Finset.antidiagonal n,
      (∑ jk ∈ Finset.antidiagonal bc.2, ∑ ij ∈ Finset.antidiagonal jk.2,
        ∑ qr ∈ Finset.antidiagonal jk.1, F ij.1 ij.2 bc.1 qr.1 qr.2) =
      ∑ jk ∈ Finset.antidiagonal bc.2, ∑ ij ∈ Finset.antidiagonal jk.1,
        ∑ qr ∈ Finset.antidiagonal jk.2, F ij.1 ij.2 bc.1 qr.1 qr.2 := by
    intro bc _
    exact sum_antidiagonal_swap (fun r a ↦ ∑ ij ∈ Finset.antidiagonal a,
      ∑ qr ∈ Finset.antidiagonal r, F ij.1 ij.2 bc.1 qr.1 qr.2) bc.2
  rw [Finset.sum_congr rfl h3]
  have h4 : ∀ bc ∈ Finset.antidiagonal n,
      (∑ jk ∈ Finset.antidiagonal bc.2, ∑ ij ∈ Finset.antidiagonal jk.1,
        ∑ qr ∈ Finset.antidiagonal jk.2, F ij.1 ij.2 bc.1 qr.1 qr.2) =
      ∑ ir ∈ Finset.antidiagonal bc.2, ∑ jqr ∈ Finset.antidiagonal ir.2,
        ∑ qr ∈ Finset.antidiagonal jqr.2, F ir.1 jqr.1 bc.1 qr.1 qr.2 := by
    intro bc _
    exact sum_antidiagonal_assoc (fun i j r ↦
      ∑ qr ∈ Finset.antidiagonal r, F i j bc.1 qr.1 qr.2) bc.2
  rw [Finset.sum_congr rfl h4]
  rw [sum_antidiagonal_swap (fun p s ↦ ∑ ir ∈ Finset.antidiagonal s,
    ∑ jqr ∈ Finset.antidiagonal ir.2, ∑ qr ∈ Finset.antidiagonal jqr.2,
      F ir.1 jqr.1 p qr.1 qr.2) n]
  have h5 : ∀ ir_p ∈ Finset.antidiagonal n,
      (∑ ir ∈ Finset.antidiagonal ir_p.1, ∑ jqr ∈ Finset.antidiagonal ir.2,
        ∑ qr ∈ Finset.antidiagonal jqr.2, F ir.1 jqr.1 ir_p.2 qr.1 qr.2) =
      ∑ ri ∈ Finset.antidiagonal ir_p.1, ∑ jqr ∈ Finset.antidiagonal ri.1,
        ∑ qr ∈ Finset.antidiagonal jqr.2, F ri.2 jqr.1 ir_p.2 qr.1 qr.2 := by
    intro ir_p _
    exact sum_antidiagonal_swap (fun i r ↦ ∑ jqr ∈ Finset.antidiagonal r,
      ∑ qr ∈ Finset.antidiagonal jqr.2, F i jqr.1 ir_p.2 qr.1 qr.2) ir_p.1
  rw [Finset.sum_congr rfl h5]
  have h6 : (∑ ir_p ∈ Finset.antidiagonal n, ∑ ri ∈ Finset.antidiagonal ir_p.1,
        ∑ jqr ∈ Finset.antidiagonal ri.1, ∑ qr ∈ Finset.antidiagonal jqr.2,
          F ri.2 jqr.1 ir_p.2 qr.1 qr.2) =
      ∑ r_ip ∈ Finset.antidiagonal n, ∑ ip ∈ Finset.antidiagonal r_ip.2,
        ∑ jqr ∈ Finset.antidiagonal r_ip.1, ∑ qr ∈ Finset.antidiagonal jqr.2,
          F ip.1 jqr.1 ip.2 qr.1 qr.2 :=
    sum_antidiagonal_assoc (fun r i p ↦ ∑ jqr ∈ Finset.antidiagonal r,
      ∑ qr ∈ Finset.antidiagonal jqr.2, F i jqr.1 p qr.1 qr.2) n
  rw [h6]
  have h7 : ∀ r_ip ∈ Finset.antidiagonal n,
      (∑ ip ∈ Finset.antidiagonal r_ip.2, ∑ jqr ∈ Finset.antidiagonal r_ip.1,
        ∑ qr ∈ Finset.antidiagonal jqr.2, F ip.1 jqr.1 ip.2 qr.1 qr.2) =
      ∑ ip ∈ Finset.antidiagonal r_ip.2, ∑ jqr ∈ Finset.antidiagonal r_ip.1,
        ∑ qr ∈ Finset.antidiagonal jqr.2, F ip.1 jqr.1 ip.2 qr.1 qr.2 :=
    fun _ _ ↦ rfl
  exact sum_antidiagonal_swap (fun r s ↦ ∑ ip ∈ Finset.antidiagonal s,
    ∑ jqr ∈ Finset.antidiagonal r, ∑ qr ∈ Finset.antidiagonal jqr.2,
      F ip.1 jqr.1 ip.2 qr.1 qr.2) n

private theorem sum_two_three_swap_perm {M : Type*} [AddCommMonoid M]
    (F : ℕ → ℕ → ℕ → ℕ → ℕ → M) (n : ℕ) :
    (∑ ab ∈ Finset.antidiagonal n,
        ∑ ij ∈ Finset.antidiagonal ab.1, ∑ pqr ∈ Finset.antidiagonal ab.2,
          ∑ qr ∈ Finset.antidiagonal pqr.2, F ij.1 ij.2 pqr.1 qr.1 qr.2) =
      ∑ ip_rest ∈ Finset.antidiagonal n,
        ∑ ip ∈ Finset.antidiagonal ip_rest.1, ∑ jqr ∈ Finset.antidiagonal ip_rest.2,
          ∑ qr ∈ Finset.antidiagonal jqr.2, F ip.1 qr.1 ip.2 jqr.1 qr.2 := by
  rw [sum_two_three_swap F n]
  refine Finset.sum_congr rfl fun ip_rest _ ↦ Finset.sum_congr rfl fun ip _ ↦ ?_
  rw [← sum_antidiagonal_assoc (fun j q r ↦ F ip.1 j ip.2 q r) ip_rest.2]
  have hswap : ∀ ab ∈ Finset.antidiagonal ip_rest.2,
      (∑ ij ∈ Finset.antidiagonal ab.1, F ip.1 ij.1 ip.2 ij.2 ab.2) =
      ∑ ji ∈ Finset.antidiagonal ab.1, F ip.1 ji.2 ip.2 ji.1 ab.2 := by
    intro ab _
    exact sum_antidiagonal_swap (fun j q ↦ F ip.1 j ip.2 q ab.2) ab.1
  rw [Finset.sum_congr rfl hswap]
  exact sum_antidiagonal_assoc (fun q j r ↦ F ip.1 j ip.2 q r) ip_rest.2

private theorem sum_triple_right_free {M : Type*} [AddCommMonoid M]
    (F : ℕ → ℕ → ℕ → M) (n : ℕ) :
    (∑ ab ∈ Finset.antidiagonal n,
        ∑ ijk ∈ Finset.antidiagonal ab.1, ∑ jk ∈ Finset.antidiagonal ijk.2,
          F ijk.1 jk.1 ab.2) =
      ∑ rM ∈ Finset.antidiagonal n,
        ∑ ij ∈ Finset.antidiagonal rM.2, ∑ kl ∈ Finset.antidiagonal ij.2, F ij.1 kl.1 kl.2 := by
  rw [sum_antidiagonal_assoc (fun i u b ↦ ∑ jk ∈ Finset.antidiagonal u, F i jk.1 b) n]
  have h1 : ∀ ir ∈ Finset.antidiagonal n,
      (∑ ub ∈ Finset.antidiagonal ir.2, ∑ jk ∈ Finset.antidiagonal ub.1, F ir.1 jk.1 ub.2) =
      ∑ jl ∈ Finset.antidiagonal ir.2, ∑ rb ∈ Finset.antidiagonal jl.2, F ir.1 jl.1 rb.2 := by
    intro ir _
    exact sum_antidiagonal_assoc (fun j _ b ↦ F ir.1 j b) ir.2
  rw [Finset.sum_congr rfl h1]
  rw [sum_antidiagonal_swap
    (fun i s ↦ ∑ jl ∈ Finset.antidiagonal s, ∑ rb ∈ Finset.antidiagonal jl.2, F i jl.1 rb.2) n]
  rw [sum_antidiagonal_assoc (fun j l i ↦ ∑ rb ∈ Finset.antidiagonal l, F i j rb.2) n]
  have h2 : ∀ j_li ∈ Finset.antidiagonal n,
      (∑ li ∈ Finset.antidiagonal j_li.2, ∑ rb ∈ Finset.antidiagonal li.1, F li.2 j_li.1 rb.2) =
      ∑ r_bi ∈ Finset.antidiagonal j_li.2, ∑ bi ∈ Finset.antidiagonal r_bi.2,
        F bi.2 j_li.1 bi.1 := by
    intro j_li _
    exact sum_antidiagonal_assoc (fun _ b i ↦ F i j_li.1 b) j_li.2
  rw [Finset.sum_congr rfl h2]
  rw [sum_antidiagonal_swap (fun j s ↦ ∑ r_bi ∈ Finset.antidiagonal s,
    ∑ bi ∈ Finset.antidiagonal r_bi.2, F bi.2 j bi.1) n]
  rw [sum_antidiagonal_assoc
    (fun r s j ↦ ∑ bi ∈ Finset.antidiagonal s, F bi.2 j bi.1) n]
  refine Finset.sum_congr rfl fun rM _ ↦ ?_
  have h3 : ∀ sj ∈ Finset.antidiagonal rM.2,
      (∑ bi ∈ Finset.antidiagonal sj.1, F bi.2 sj.2 bi.1) =
      ∑ ib ∈ Finset.antidiagonal sj.1, F ib.1 sj.2 ib.2 := by
    intro sj _
    exact sum_antidiagonal_swap (fun b i ↦ F i sj.2 b) sj.1
  rw [Finset.sum_congr rfl h3]
  rw [sum_antidiagonal_assoc (fun i b j ↦ F i j b) rM.2]
  refine Finset.sum_congr rfl fun ij _ ↦ ?_
  exact sum_antidiagonal_swap (fun b j ↦ F ij.1 j b) ij.2

private theorem sum_triple_left_r1_free {M : Type*} [AddCommMonoid M]
    (F : ℕ → ℕ → ℕ → M) (n : ℕ) :
    (∑ ab ∈ Finset.antidiagonal n,
        ∑ ijk ∈ Finset.antidiagonal ab.2, ∑ jk ∈ Finset.antidiagonal ijk.2,
          F ijk.1 ab.1 jk.2) =
      ∑ rM ∈ Finset.antidiagonal n,
        ∑ ij ∈ Finset.antidiagonal rM.2, ∑ kl ∈ Finset.antidiagonal ij.2, F ij.1 kl.1 kl.2 := by
  rw [sum_antidiagonal_swap (fun a b ↦ ∑ ijk ∈ Finset.antidiagonal b,
    ∑ jk ∈ Finset.antidiagonal ijk.2, F ijk.1 a jk.2) n]
  have h1 : ∀ ab ∈ Finset.antidiagonal n,
      (∑ ijk ∈ Finset.antidiagonal ab.1, ∑ jk ∈ Finset.antidiagonal ijk.2, F ijk.1 ab.2 jk.2) =
      ∑ ijk ∈ Finset.antidiagonal ab.1, ∑ jk ∈ Finset.antidiagonal ijk.2, F ijk.1 ab.2 jk.1 := by
    intro ab _
    refine Finset.sum_congr rfl fun ijk _ ↦ ?_
    exact sum_antidiagonal_swap (fun j k ↦ F ijk.1 ab.2 k) ijk.2
  rw [Finset.sum_congr rfl h1]
  rw [sum_triple_right_free (fun i k a ↦ F i a k) n]
  refine Finset.sum_congr rfl fun rM _ ↦ Finset.sum_congr rfl fun ij _ ↦ ?_
  exact sum_antidiagonal_swap (fun k l ↦ F ij.1 l k) ij.2

private theorem sum_triple_left_r2_free {M : Type*} [AddCommMonoid M]
    (F : ℕ → ℕ → ℕ → M) (n : ℕ) :
    (∑ ab ∈ Finset.antidiagonal n,
        ∑ ijk ∈ Finset.antidiagonal ab.2, ∑ jk ∈ Finset.antidiagonal ijk.2,
          F ijk.1 jk.1 ab.1) =
      ∑ rM ∈ Finset.antidiagonal n,
        ∑ ij ∈ Finset.antidiagonal rM.2, ∑ kl ∈ Finset.antidiagonal ij.2, F ij.1 kl.1 kl.2 := by
  rw [sum_antidiagonal_swap (fun a b ↦ ∑ ijk ∈ Finset.antidiagonal b,
    ∑ jk ∈ Finset.antidiagonal ijk.2, F ijk.1 jk.1 a) n]
  exact sum_triple_right_free F n

private theorem sum_mrb_lhs_group {M : Type*} [AddCommMonoid M]
    (F : ℕ → ℕ → ℕ → ℕ → ℕ → M) (n : ℕ) :
    (∑ iab ∈ Finset.antidiagonal n,
        ∑ ab ∈ Finset.antidiagonal iab.2,
          ∑ jk ∈ Finset.antidiagonal ab.1, ∑ pq ∈ Finset.antidiagonal ab.2,
            F iab.1 jk.1 pq.1 jk.2 pq.2) =
      ∑ uv ∈ Finset.antidiagonal n,
        ∑ ijp ∈ Finset.antidiagonal uv.1, ∑ jp ∈ Finset.antidiagonal ijp.2,
          ∑ kq ∈ Finset.antidiagonal uv.2, F ijp.1 jp.1 jp.2 kq.1 kq.2 := by
  have h1 : ∀ iab ∈ Finset.antidiagonal n,
      (∑ ab ∈ Finset.antidiagonal iab.2,
        ∑ jk ∈ Finset.antidiagonal ab.1, ∑ pq ∈ Finset.antidiagonal ab.2,
          F iab.1 jk.1 pq.1 jk.2 pq.2) =
      ∑ jp ∈ Finset.antidiagonal iab.2, ∑ kq ∈ Finset.antidiagonal jp.2,
        ∑ jk ∈ Finset.antidiagonal jp.1, F iab.1 jk.1 kq.1 jk.2 kq.2 :=
    fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
  rw [Finset.sum_congr rfl h1]
  have h2 : ∀ iab ∈ Finset.antidiagonal n,
      (∑ jp ∈ Finset.antidiagonal iab.2, ∑ kq ∈ Finset.antidiagonal jp.2,
        ∑ jk ∈ Finset.antidiagonal jp.1, F iab.1 jk.1 kq.1 jk.2 kq.2) =
      ∑ j_rest ∈ Finset.antidiagonal iab.2, ∑ p_kq ∈ Finset.antidiagonal j_rest.2,
        ∑ kq ∈ Finset.antidiagonal p_kq.2, F iab.1 j_rest.1 p_kq.1 kq.1 kq.2 := by
    intro iab _
    have hcomm : ∀ jp ∈ Finset.antidiagonal iab.2,
        (∑ kq ∈ Finset.antidiagonal jp.2, ∑ jk ∈ Finset.antidiagonal jp.1,
          F iab.1 jk.1 kq.1 jk.2 kq.2) =
        ∑ jk ∈ Finset.antidiagonal jp.1, ∑ kq ∈ Finset.antidiagonal jp.2,
          F iab.1 jk.1 kq.1 jk.2 kq.2 := fun _ _ ↦ Finset.sum_comm
    rw [Finset.sum_congr rfl hcomm]
    rw [sum_antidiagonal_assoc (fun j k r ↦
      ∑ kq ∈ Finset.antidiagonal r, F iab.1 j kq.1 k kq.2) iab.2]
    refine Finset.sum_congr rfl fun j_rest _ ↦ ?_
    rw [sum_antidiagonal_swap (fun k r ↦
      ∑ kq ∈ Finset.antidiagonal r, F iab.1 j_rest.1 kq.1 k kq.2) j_rest.2]
    rw [sum_antidiagonal_assoc (fun p q k ↦ F iab.1 j_rest.1 p k q) j_rest.2]
    refine Finset.sum_congr rfl fun p_kq _ ↦ ?_
    exact (sum_antidiagonal_swap (fun k q ↦ F iab.1 j_rest.1 p_kq.1 k q) p_kq.2).symm
  rw [Finset.sum_congr rfl h2]
  rw [sum_antidiagonal_swap (fun i s ↦ ∑ j_rest ∈ Finset.antidiagonal s,
    ∑ p_kq ∈ Finset.antidiagonal j_rest.2, ∑ kq ∈ Finset.antidiagonal p_kq.2,
      F i j_rest.1 p_kq.1 kq.1 kq.2) n]
  rw [sum_antidiagonal_assoc (fun j r i ↦ ∑ p_kq ∈ Finset.antidiagonal r,
    ∑ kq ∈ Finset.antidiagonal p_kq.2, F i j p_kq.1 kq.1 kq.2) n]
  have h3 : ∀ uv ∈ Finset.antidiagonal n,
      (∑ ri ∈ Finset.antidiagonal uv.2, ∑ p_kq ∈ Finset.antidiagonal ri.1,
        ∑ kq ∈ Finset.antidiagonal p_kq.2, F ri.2 uv.1 p_kq.1 kq.1 kq.2) =
      ∑ ip ∈ Finset.antidiagonal uv.2, ∑ i_p ∈ Finset.antidiagonal ip.1,
        ∑ kq ∈ Finset.antidiagonal ip.2, F i_p.1 uv.1 i_p.2 kq.1 kq.2 := by
    intro uv _
    rw [sum_antidiagonal_swap (fun r i ↦ ∑ p_kq ∈ Finset.antidiagonal r,
      ∑ kq ∈ Finset.antidiagonal p_kq.2, F i uv.1 p_kq.1 kq.1 kq.2) uv.2]
    exact (sum_antidiagonal_assoc (fun i p r ↦
      ∑ kq ∈ Finset.antidiagonal r, F i uv.1 p kq.1 kq.2) uv.2).symm
  rw [Finset.sum_congr rfl h3]
  rw [sum_antidiagonal_swap (fun j s ↦ ∑ ip ∈ Finset.antidiagonal s,
    ∑ i_p ∈ Finset.antidiagonal ip.1, ∑ kq ∈ Finset.antidiagonal ip.2,
      F i_p.1 j i_p.2 kq.1 kq.2) n]
  have h4 : ∀ uv ∈ Finset.antidiagonal n,
      (∑ ip ∈ Finset.antidiagonal uv.1, ∑ i_p ∈ Finset.antidiagonal ip.1,
        ∑ kq ∈ Finset.antidiagonal ip.2, F i_p.1 uv.2 i_p.2 kq.1 kq.2) =
      ∑ pi ∈ Finset.antidiagonal uv.1, ∑ i_p ∈ Finset.antidiagonal pi.2,
        ∑ kq ∈ Finset.antidiagonal pi.1, F i_p.1 uv.2 i_p.2 kq.1 kq.2 := by
    intro uv _
    exact sum_antidiagonal_swap (fun i r ↦ ∑ i_p ∈ Finset.antidiagonal i,
      ∑ kq ∈ Finset.antidiagonal r, F i_p.1 uv.2 i_p.2 kq.1 kq.2) uv.1
  rw [Finset.sum_congr rfl h4]
  rw [sum_antidiagonal_assoc (fun r s j ↦ ∑ i_p ∈ Finset.antidiagonal s,
    ∑ kq ∈ Finset.antidiagonal r, F i_p.1 j i_p.2 kq.1 kq.2) n]
  have h5 : ∀ r_sj ∈ Finset.antidiagonal n,
      (∑ sj ∈ Finset.antidiagonal r_sj.2, ∑ i_p ∈ Finset.antidiagonal sj.1,
        ∑ kq ∈ Finset.antidiagonal r_sj.1, F i_p.1 sj.2 i_p.2 kq.1 kq.2) =
      ∑ ijp ∈ Finset.antidiagonal r_sj.2, ∑ jp ∈ Finset.antidiagonal ijp.2,
        ∑ kq ∈ Finset.antidiagonal r_sj.1, F ijp.1 jp.1 jp.2 kq.1 kq.2 := by
    intro r_sj _
    rw [sum_antidiagonal_swap (fun s j ↦ ∑ i_p ∈ Finset.antidiagonal s,
      ∑ kq ∈ Finset.antidiagonal r_sj.1, F i_p.1 j i_p.2 kq.1 kq.2) r_sj.2]
    have h5a : ∀ js ∈ Finset.antidiagonal r_sj.2,
        (∑ i_p ∈ Finset.antidiagonal js.2,
          ∑ kq ∈ Finset.antidiagonal r_sj.1, F i_p.1 js.1 i_p.2 kq.1 kq.2) =
        ∑ p_i ∈ Finset.antidiagonal js.2,
          ∑ kq ∈ Finset.antidiagonal r_sj.1, F p_i.2 js.1 p_i.1 kq.1 kq.2 := by
      intro js _
      exact sum_antidiagonal_swap (fun i p ↦
        ∑ kq ∈ Finset.antidiagonal r_sj.1, F i js.1 p kq.1 kq.2) js.2
    rw [Finset.sum_congr rfl h5a]
    rw [← sum_antidiagonal_assoc (fun j p i ↦
      ∑ kq ∈ Finset.antidiagonal r_sj.1, F i j p kq.1 kq.2) r_sj.2]
    exact sum_antidiagonal_swap (fun jp i ↦ ∑ jp' ∈ Finset.antidiagonal jp,
      ∑ kq ∈ Finset.antidiagonal r_sj.1, F i jp'.1 jp'.2 kq.1 kq.2) r_sj.2
  rw [Finset.sum_congr rfl h5]
  exact sum_antidiagonal_swap (fun r s ↦ ∑ ijp ∈ Finset.antidiagonal s,
    ∑ jp ∈ Finset.antidiagonal ijp.2, ∑ kq ∈ Finset.antidiagonal r,
      F ijp.1 jp.1 jp.2 kq.1 kq.2) n

private theorem sum_mrb_rhs_left_group {M : Type*} [AddCommMonoid M]
    (F : ℕ → ℕ → ℕ → ℕ → ℕ → M) (n : ℕ) :
    (∑ icd ∈ Finset.antidiagonal n,
        ∑ cd ∈ Finset.antidiagonal icd.2,
          ∑ pq ∈ Finset.antidiagonal cd.1, ∑ jk ∈ Finset.antidiagonal cd.2,
            F icd.1 jk.1 pq.1 jk.2 pq.2) =
      ∑ uv ∈ Finset.antidiagonal n,
        ∑ ijp ∈ Finset.antidiagonal uv.1, ∑ jp ∈ Finset.antidiagonal ijp.2,
          ∑ kq ∈ Finset.antidiagonal uv.2, F ijp.1 jp.1 jp.2 kq.1 kq.2 := by
  have h1 : ∀ icd ∈ Finset.antidiagonal n,
      (∑ cd ∈ Finset.antidiagonal icd.2,
        ∑ pq ∈ Finset.antidiagonal cd.1, ∑ jk ∈ Finset.antidiagonal cd.2,
          F icd.1 jk.1 pq.1 jk.2 pq.2) =
      ∑ cd ∈ Finset.antidiagonal icd.2,
        ∑ jk ∈ Finset.antidiagonal cd.1, ∑ pq ∈ Finset.antidiagonal cd.2,
          F icd.1 jk.1 pq.1 jk.2 pq.2 := by
    intro icd _
    rw [sum_antidiagonal_swap (fun c d ↦
      ∑ pq ∈ Finset.antidiagonal c, ∑ jk ∈ Finset.antidiagonal d, F icd.1 jk.1 pq.1 jk.2 pq.2)]
    refine Finset.sum_congr rfl fun cd _ ↦ Finset.sum_comm
  rw [Finset.sum_congr rfl h1]
  exact sum_mrb_lhs_group F n

private theorem sum_mrb_rhs_right_group {M : Type*} [AddCommMonoid M]
    (F : ℕ → ℕ → ℕ → ℕ → ℕ → M) (n : ℕ) :
    (∑ icd ∈ Finset.antidiagonal n,
        ∑ cd ∈ Finset.antidiagonal icd.2,
          ∑ jk ∈ Finset.antidiagonal cd.1, ∑ pq ∈ Finset.antidiagonal cd.2,
            F icd.1 jk.1 pq.1 jk.2 pq.2) =
      ∑ uv ∈ Finset.antidiagonal n,
        ∑ ijp ∈ Finset.antidiagonal uv.1, ∑ jp ∈ Finset.antidiagonal ijp.2,
          ∑ kq ∈ Finset.antidiagonal uv.2, F ijp.1 jp.1 jp.2 kq.1 kq.2 :=
  sum_mrb_lhs_group F n

private theorem sum_sigma_uncurry {ι : Type*} {α : ι → Type*} {M : Type*} [AddCommMonoid M]
    (s : Finset ι) (t : ∀ i, Finset (α i)) (f : (Σ i, α i) → M) :
    (∑ p ∈ s.sigma t, f p) = ∑ a ∈ s, ∑ b ∈ t a, f ⟨a, b⟩ :=
  Finset.sum_sigma s t f

private theorem sum_mrb_rhs_left_group_alt {M : Type*} [AddCommMonoid M]
    (F : ℕ → ℕ → ℕ → ℕ → ℕ → M) (n : ℕ) :
    (∑ icd ∈ Finset.antidiagonal n,
        ∑ cd ∈ Finset.antidiagonal icd.2,
          ∑ x3 ∈ Finset.antidiagonal cd.2, ∑ d ∈ Finset.antidiagonal cd.1,
            F icd.1 x3.1 d.1 d.2 x3.2) =
      ∑ uv ∈ Finset.antidiagonal n,
        ∑ ijp ∈ Finset.antidiagonal uv.1, ∑ jp ∈ Finset.antidiagonal ijp.2,
          ∑ kq ∈ Finset.antidiagonal uv.2, F ijp.1 jp.1 jp.2 kq.1 kq.2 := by
  have h1 : ∀ icd ∈ Finset.antidiagonal n,
      (∑ cd ∈ Finset.antidiagonal icd.2,
        ∑ x3 ∈ Finset.antidiagonal cd.2, ∑ d ∈ Finset.antidiagonal cd.1,
          F icd.1 x3.1 d.1 d.2 x3.2) =
      ∑ cd ∈ Finset.antidiagonal icd.2,
        ∑ jk ∈ Finset.antidiagonal cd.1, ∑ pq ∈ Finset.antidiagonal cd.2,
          F icd.1 jk.1 pq.1 jk.2 pq.2 := by
    intro icd _
    have hL : (∑ p ∈ (Finset.antidiagonal icd.2).sigma
          (fun cd ↦ (Finset.antidiagonal cd.2).sigma fun _ ↦ Finset.antidiagonal cd.1),
          F icd.1 p.2.1.1 p.2.2.1 p.2.2.2 p.2.1.2) =
        ∑ cd ∈ Finset.antidiagonal icd.2,
          ∑ x3 ∈ Finset.antidiagonal cd.2, ∑ d ∈ Finset.antidiagonal cd.1,
            F icd.1 x3.1 d.1 d.2 x3.2 := by
      rw [sum_sigma_uncurry (Finset.antidiagonal icd.2)]
      refine Finset.sum_congr rfl fun cd _ ↦ ?_
      rw [sum_sigma_uncurry (Finset.antidiagonal cd.2)]
    have hR : (∑ q ∈ (Finset.antidiagonal icd.2).sigma
          (fun cd ↦ (Finset.antidiagonal cd.1).sigma fun _ ↦ Finset.antidiagonal cd.2),
          F icd.1 q.2.1.1 q.2.2.1 q.2.1.2 q.2.2.2) =
        ∑ cd ∈ Finset.antidiagonal icd.2,
          ∑ jk ∈ Finset.antidiagonal cd.1, ∑ pq ∈ Finset.antidiagonal cd.2,
            F icd.1 jk.1 pq.1 jk.2 pq.2 := by
      rw [sum_sigma_uncurry (Finset.antidiagonal icd.2)]
      refine Finset.sum_congr rfl fun cd _ ↦ ?_
      rw [sum_sigma_uncurry (Finset.antidiagonal cd.1)]
    rw [← hL, ← hR]
    refine Finset.sum_nbij'
      (fun p ↦ ⟨⟨p.2.1.1 + p.2.2.2, p.2.2.1 + p.2.1.2⟩,
        ⟨⟨p.2.1.1, p.2.2.2⟩, ⟨p.2.2.1, p.2.1.2⟩⟩⟩)
      (fun q ↦ ⟨⟨q.2.2.1 + q.2.1.2, q.2.1.1 + q.2.2.2⟩,
        ⟨⟨q.2.1.1, q.2.2.2⟩, ⟨q.2.2.1, q.2.1.2⟩⟩⟩)
      ?_ ?_ ?_ ?_ ?_
    · intro ⟨cd, ⟨x3, d⟩⟩ hp
      simp only [Finset.mem_sigma, Finset.mem_antidiagonal] at hp ⊢
      rcases hp with ⟨h1, h2, h3⟩
      exact ⟨by omega, ⟨trivial, trivial⟩⟩
    · intro ⟨cd, ⟨jk, pq⟩⟩ hq
      simp only [Finset.mem_sigma, Finset.mem_antidiagonal] at hq ⊢
      rcases hq with ⟨h1, h2, h3⟩
      exact ⟨by omega, ⟨trivial, trivial⟩⟩
    · intro ⟨⟨c1, c2⟩, ⟨⟨x1, x2⟩, ⟨d1, d2⟩⟩⟩ hp
      simp only [Finset.mem_sigma, Finset.mem_antidiagonal] at hp
      rcases hp with ⟨_, rfl, rfl⟩
      rfl
    · intro ⟨⟨c1, c2⟩, ⟨⟨j1, j2⟩, ⟨p1, p2⟩⟩⟩ hq
      simp only [Finset.mem_sigma, Finset.mem_antidiagonal] at hq
      rcases hq with ⟨_, rfl, rfl⟩
      rfl
    · intro _ _; rfl
  rw [Finset.sum_congr rfl h1]
  exact sum_mrb_rhs_right_group F n

end AntidiagonalReindex

/-! ### Order-`N` obstruction cochain and extension step -/

section Rigidity

variable {R : Type u} {L : Type v} [CommRing R] [LeftLeibnizRing L] [LeftLeibnizAlgebra R L]
variable {wt : R} {K : L →ₗ[R] L} {hK : IsModifiedRotaBaxterOp wt K}

/-- Extend a partial sequence `ψ : ℕ → L →ₗ[R] L` at degree `N` by `φ : L →ₗ[R] L`. -/
def extendAt (ψ : ℕ → L →ₗ[R] L) (N : ℕ) (φ : L →ₗ[R] L) (m : ℕ) : L →ₗ[R] L :=
  if m = N then φ else ψ m

@[simp] theorem extendAt_self (ψ : ℕ → L →ₗ[R] L) (N : ℕ) (φ : L →ₗ[R] L) :
    extendAt ψ N φ N = φ := by
  simp [extendAt]

theorem extendAt_of_ne (ψ : ℕ → L →ₗ[R] L) {N m : ℕ} (hm : m ≠ N) (φ : L →ₗ[R] L) :
    extendAt ψ N φ m = ψ m := by
  simp [extendAt, hm]

/-- Order-`N` bracket obstruction bilinear map `Obs_μ : L →ₗ[R] L →ₗ[R] L` associated to a
sequence `ψ : ℕ → L →ₗ[R] L` (with `ψ m = 0` for `m ≥ N`). -/
def obstructionBracket (D : FormalDeformation hK) (ψ : ℕ → L →ₗ[R] L) (N : ℕ) :
    L →ₗ[R] L →ₗ[R] L where
  toFun x :=
    { toFun := fun y ↦
        ∑ ij ∈ Finset.antidiagonal N, ∑ kl ∈ Finset.antidiagonal ij.2,
          D.μ ij.1 (ψ kl.1 x) (ψ kl.2 y)
      map_add' := fun y₁ y₂ ↦ by
        simp only [map_add, Finset.sum_add_distrib]
      map_smul' := fun r y ↦ by
        simp only [map_smul, Finset.smul_sum, RingHom.id_apply] }
  map_add' x₁ x₂ := by
    ext y
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, map_add,
      Finset.sum_add_distrib]
  map_smul' r x := by
    ext y
    simp only [LinearMap.coe_mk, AddHom.coe_mk, RingHom.id_apply, LinearMap.smul_apply,
      map_smul, LinearMap.smul_apply, Finset.smul_sum]

@[simp] theorem obstructionBracket_apply (D : FormalDeformation hK) (ψ : ℕ → L →ₗ[R] L)
    (N : ℕ) (x y : L) :
    obstructionBracket D ψ N x y =
      ∑ ij ∈ Finset.antidiagonal N, ∑ kl ∈ Finset.antidiagonal ij.2,
        D.μ ij.1 (ψ kl.1 x) (ψ kl.2 y) :=
  rfl

/-- Order-`N` operator obstruction linear map `Obs_K : L →ₗ[R] L` associated to a sequence
`ψ : ℕ → L →ₗ[R] L` (with `ψ m = 0` for `m ≥ N`). -/
def obstructionOp (D : FormalDeformation hK) (ψ : ℕ → L →ₗ[R] L) (N : ℕ) : L →ₗ[R] L where
  toFun x := ∑ ij ∈ Finset.antidiagonal N, D.K_ser ij.1 (ψ ij.2 x)
  map_add' x y := by
    simp only [map_add, Finset.sum_add_distrib]
  map_smul' r x := by
    simp only [map_smul, Finset.smul_sum, RingHom.id_apply]

@[simp] theorem obstructionOp_apply (D : FormalDeformation hK) (ψ : ℕ → L →ₗ[R] L)
    (N : ℕ) (x : L) :
    obstructionOp D ψ N x = ∑ ij ∈ Finset.antidiagonal N, D.K_ser ij.1 (ψ ij.2 x) :=
  rfl

/-- Order-`N` obstruction `2`-cochain `(Obs_μ, Obs_K) ∈ C^2_MLeib(L, L)`. -/
noncomputable def obstructionCochain (D : FormalDeformation hK) (ψ : ℕ → L →ₗ[R] L) (N : ℕ) :
    MLeibCochain R L L 2 :=
  ((cochain2Equiv R L L).symm (obstructionBracket D ψ N),
    (cochain1Equiv R L L).symm (obstructionOp D ψ N))

theorem obstructionBracket_congr (D : FormalDeformation hK) {ψ₁ ψ₂ : ℕ → L →ₗ[R] L} {N : ℕ}
    (h : ∀ m ≤ N, ψ₁ m = ψ₂ m) (x y : L) :
    obstructionBracket D ψ₁ N x y = obstructionBracket D ψ₂ N x y := by
  dsimp only [obstructionBracket_apply]
  refine Finset.sum_congr rfl fun ij hij ↦ Finset.sum_congr rfl fun kl hkl ↦ ?_
  rw [Finset.mem_antidiagonal] at hij hkl
  rw [h kl.1 (by omega), h kl.2 (by omega)]

theorem obstructionOp_congr (D : FormalDeformation hK) {ψ₁ ψ₂ : ℕ → L →ₗ[R] L} {N : ℕ}
    (h : ∀ m ≤ N, ψ₁ m = ψ₂ m) (x : L) :
    obstructionOp D ψ₁ N x = obstructionOp D ψ₂ N x := by
  dsimp only [obstructionOp_apply]
  refine Finset.sum_congr rfl fun ij hij ↦ ?_
  rw [Finset.mem_antidiagonal] at hij
  rw [h ij.2 (by omega)]

/-! ### Splitting order-`N` sums under `extendAt` -/

/-- Order-`N` bracket obstruction under extending `ψ` at degree `N` by `φ`. -/
theorem obstructionBracket_extendAt (D : FormalDeformation hK) {ψ : ℕ → L →ₗ[R] L}
    (hψ0 : ψ 0 = LinearMap.id) {N : ℕ} (hN : 1 ≤ N) (hψN : ψ N = 0)
    (φ : L →ₗ[R] L) (x y : L) :
    obstructionBracket D (extendAt ψ N φ) N x y =
      obstructionBracket D ψ N x y + ⁅φ x, y⁆ + ⁅x, φ y⁆ := by
  have hN0 : N ≠ 0 := by omega
  have h0N_mem : (0, N) ∈ Finset.antidiagonal N := Finset.mem_antidiagonal.mpr (zero_add N)
  have hN0_mem : (N, 0) ∈ Finset.antidiagonal N := Finset.mem_antidiagonal.mpr (add_zero N)
  have hne_pair : (0, N) ≠ (N, 0) := fun h ↦ hN0 (congrArg Prod.fst h).symm
  have h0N_mem' : (0, N) ∈ (Finset.antidiagonal N).erase (N, 0) :=
    Finset.mem_erase.mpr ⟨hne_pair, h0N_mem⟩
  have hrest : ∀ ij ∈ (Finset.antidiagonal N).erase (0, N),
      (∑ kl ∈ Finset.antidiagonal ij.2,
        D.μ ij.1 (extendAt ψ N φ kl.1 x) (extendAt ψ N φ kl.2 y)) =
      ∑ kl ∈ Finset.antidiagonal ij.2, D.μ ij.1 (ψ kl.1 x) (ψ kl.2 y) := by
    intro ij hij
    rcases Finset.mem_erase.mp hij with ⟨hne, hmem⟩
    rw [Finset.mem_antidiagonal] at hmem
    have hij2 : ij.2 ≠ N := by
      intro h2; apply hne; ext <;> omega
    refine Finset.sum_congr rfl fun kl hkl ↦ ?_
    rw [Finset.mem_antidiagonal] at hkl
    have hk1 : kl.1 ≠ N := by omega
    have hk2 : kl.2 ≠ N := by omega
    rw [extendAt_of_ne ψ hk1, extendAt_of_ne ψ hk2]
  have hinner_rest : ∀ kl ∈ ((Finset.antidiagonal N).erase (0, N)).erase (N, 0),
      D.μ 0 (extendAt ψ N φ kl.1 x) (extendAt ψ N φ kl.2 y) =
        D.μ 0 (ψ kl.1 x) (ψ kl.2 y) := by
    intro kl hkl
    rcases Finset.mem_erase.mp hkl with ⟨hne1, hkl'⟩
    rcases Finset.mem_erase.mp hkl' with ⟨hne2, hmem⟩
    rw [Finset.mem_antidiagonal] at hmem
    have hk1 : kl.1 ≠ N := by
      intro h1; apply hne1; ext <;> omega
    have hk2 : kl.2 ≠ N := by
      intro h2; apply hne2; ext <;> omega
    rw [extendAt_of_ne ψ hk1, extendAt_of_ne ψ hk2]
  have hN0_mem' : (N, 0) ∈ (Finset.antidiagonal N).erase (0, N) :=
    Finset.mem_erase.mpr ⟨hne_pair.symm, hN0_mem⟩
  have hLHS0 : (∑ kl ∈ Finset.antidiagonal N,
        D.μ 0 (extendAt ψ N φ kl.1 x) (extendAt ψ N φ kl.2 y)) =
      D.μ 0 (extendAt ψ N φ 0 x) (extendAt ψ N φ N y) +
        (D.μ 0 (extendAt ψ N φ N x) (extendAt ψ N φ 0 y) +
          ∑ kl ∈ ((Finset.antidiagonal N).erase (0, N)).erase (N, 0),
            D.μ 0 (extendAt ψ N φ kl.1 x) (extendAt ψ N φ kl.2 y)) := by
    rw [← Finset.add_sum_erase _ _ h0N_mem, ← Finset.add_sum_erase _ _ hN0_mem']
  have hRHS0 : (∑ kl ∈ Finset.antidiagonal N, D.μ 0 (ψ kl.1 x) (ψ kl.2 y)) =
      D.μ 0 (ψ 0 x) (ψ N y) +
        (D.μ 0 (ψ N x) (ψ 0 y) +
          ∑ kl ∈ ((Finset.antidiagonal N).erase (0, N)).erase (N, 0),
            D.μ 0 (ψ kl.1 x) (ψ kl.2 y)) := by
    rw [← Finset.add_sum_erase _ _ h0N_mem, ← Finset.add_sum_erase _ _ hN0_mem']
  have hLHS_outer : (∑ ij ∈ Finset.antidiagonal N,
        ∑ kl ∈ Finset.antidiagonal ij.2,
          D.μ ij.1 (extendAt ψ N φ kl.1 x) (extendAt ψ N φ kl.2 y)) =
      (∑ kl ∈ Finset.antidiagonal N,
        D.μ 0 (extendAt ψ N φ kl.1 x) (extendAt ψ N φ kl.2 y)) +
      ∑ ij ∈ (Finset.antidiagonal N).erase (0, N),
        ∑ kl ∈ Finset.antidiagonal ij.2, D.μ ij.1 (ψ kl.1 x) (ψ kl.2 y) := by
    rw [← Finset.add_sum_erase _ _ h0N_mem, Finset.sum_congr rfl hrest]
  have hRHS_outer : (∑ ij ∈ Finset.antidiagonal N,
        ∑ kl ∈ Finset.antidiagonal ij.2, D.μ ij.1 (ψ kl.1 x) (ψ kl.2 y)) =
      (∑ kl ∈ Finset.antidiagonal N, D.μ 0 (ψ kl.1 x) (ψ kl.2 y)) +
      ∑ ij ∈ (Finset.antidiagonal N).erase (0, N),
        ∑ kl ∈ Finset.antidiagonal ij.2, D.μ ij.1 (ψ kl.1 x) (ψ kl.2 y) :=
    (Finset.add_sum_erase _ _ h0N_mem).symm
  dsimp only [obstructionBracket_apply]
  rw [hLHS_outer, hRHS_outer, hLHS0, hRHS0, Finset.sum_congr rfl hinner_rest]
  simp only [extendAt_self, extendAt_of_ne ψ hN0.symm, hψ0, hψN, LinearMap.zero_apply,
    LinearMap.id_apply, D.μ_zero, LeftLeibnizAlgebra.bracketBil_apply, map_zero, zero_add]
  abel

/-- Order-`N` operator obstruction under extending `ψ` at degree `N` by `φ`. -/
theorem obstructionOp_extendAt (D : FormalDeformation hK) {ψ : ℕ → L →ₗ[R] L}
    {N : ℕ} (_hN : 1 ≤ N) (hψN : ψ N = 0) (φ : L →ₗ[R] L) (x : L) :
    obstructionOp D (extendAt ψ N φ) N x = obstructionOp D ψ N x + K (φ x) := by
  have h0N_mem : (0, N) ∈ Finset.antidiagonal N := Finset.mem_antidiagonal.mpr (zero_add N)
  have hrest : ∀ ij ∈ (Finset.antidiagonal N).erase (0, N),
      D.K_ser ij.1 (extendAt ψ N φ ij.2 x) = D.K_ser ij.1 (ψ ij.2 x) := by
    intro ij hij
    rcases Finset.mem_erase.mp hij with ⟨hne, hmem⟩
    rw [Finset.mem_antidiagonal] at hmem
    have hij2 : ij.2 ≠ N := by
      intro h2; apply hne; ext <;> omega
    rw [extendAt_of_ne ψ hij2]
  dsimp only [obstructionOp_apply]
  rw [← Finset.add_sum_erase _ _ h0N_mem, ← Finset.add_sum_erase _ _ h0N_mem]
  rw [Finset.sum_congr rfl hrest]
  simp only [extendAt_self, hψN, LinearMap.zero_apply, D.K_zero, map_zero, zero_add]
  abel

/-! ### Cocycle property of the order-`N` obstruction -/

/-- Order-`N` bracket defect `Δ_μ(m, x, y) = Obs_μ(m)(x, y) - ψ_m([x, y])`. -/
private noncomputable def defectBracket (D : FormalDeformation hK) (ψ : ℕ → L →ₗ[R] L)
    (m : ℕ) (x y : L) : L :=
  obstructionBracket D ψ m x y - ψ m ⁅x, y⁆

/-- Order-`N` operator defect `Δ_K(m, x) = Obs_K(m)(x) - ψ_m(K x)`. -/
private noncomputable def defectOp (D : FormalDeformation hK) (ψ : ℕ → L →ₗ[R] L)
    (m : ℕ) (x : L) : L :=
  obstructionOp D ψ m x - ψ m (K x)

/-- If `ψ m = 0` for `m ≥ N` and `(H_bracket m)` and `(H_op m)` hold for all `m < N`, then the
order-`N` obstruction `(Obs_μ, Obs_K)` is a `2`-cocycle in `C^•_MLeib(L, L)`. -/
theorem obstructionCochain_mem_mLeibCocycle (D : FormalDeformation hK) {ψ : ℕ → L →ₗ[R] L}
    (hψ0 : ψ 0 = LinearMap.id) {N : ℕ} (hN : 1 ≤ N) (hψN : ψ N = 0)
    (hb_lt : ∀ m < N, ∀ x y : L, ψ m ⁅x, y⁆ = obstructionBracket D ψ m x y)
    (ho_lt : ∀ m < N, ∀ x : L, ψ m (K x) = obstructionOp D ψ m x) :
    obstructionCochain D ψ N ∈ MLeibCocycle hK (ModifiedRotaBaxterRep.regular R L hK) 2 := by
  have hΔb_lt : ∀ m < N, ∀ x y : L, defectBracket D ψ m x y = 0 := by
    intro m hm x y; simp [defectBracket, hb_lt m hm x y]
  have hΔb_N : ∀ x y : L, defectBracket D ψ N x y = obstructionBracket D ψ N x y := by
    intro x y; simp [defectBracket, hψN]
  have hΔo_lt : ∀ m < N, ∀ x : L, defectOp D ψ m x = 0 := by
    intro m hm x; simp [defectOp, ho_lt m hm x]
  have hΔo_N : ∀ x : L, defectOp D ψ N x = obstructionOp D ψ N x := by
    intro x; simp [defectOp, hψN]
  rw [obstructionCochain, mem_mLeibCocycle_succ_iff]
  refine ⟨?_, ?_⟩
  · ext v
    have hv : v = ![v 0, v 1, v 2] := by ext i; fin_cases i <;> rfl
    rw [hv, FormalDeformation.leibnizCoboundary_two_apply_symm, zero_apply]
    simp only [ModifiedRotaBaxterRep.regular_lact_apply, ModifiedRotaBaxterRep.regular_ract_apply]
    generalize v 0 = x, v 1 = y, v 2 = z
    have hL : (∑ ab ∈ Finset.antidiagonal N,
          ∑ ijk ∈ Finset.antidiagonal ab.1, ∑ jk ∈ Finset.antidiagonal ijk.2,
            D.μ ijk.1 (ψ jk.1 x) (defectBracket D ψ ab.2 y z)) =
        ⁅x, obstructionBracket D ψ N y z⁆ := by
      rw [Finset.sum_eq_single (0, N)]
      · simp only [sum_antidiagonal_zero, hψ0, LinearMap.id_apply, D.μ_zero,
          LeftLeibnizAlgebra.bracketBil_apply, hΔb_N]
      · intro ab hab hne
        rw [Finset.mem_antidiagonal] at hab
        have hab2 : ab.2 < N := by
          have : ab.2 ≠ N := fun h ↦ hne (by ext <;> omega)
          omega
        simp only [hΔb_lt ab.2 hab2, map_zero, Finset.sum_const_zero]
      · intro hmem
        exact absurd (Finset.mem_antidiagonal.mpr (zero_add N)) hmem
    have hR1 : (∑ ab ∈ Finset.antidiagonal N,
          ∑ ijk ∈ Finset.antidiagonal ab.2, ∑ jk ∈ Finset.antidiagonal ijk.2,
            D.μ ijk.1 (defectBracket D ψ ab.1 x y) (ψ jk.2 z)) =
        ⁅obstructionBracket D ψ N x y, z⁆ := by
      rw [Finset.sum_eq_single (N, 0)]
      · simp only [sum_antidiagonal_zero, hψ0, LinearMap.id_apply, D.μ_zero,
          LeftLeibnizAlgebra.bracketBil_apply, hΔb_N]
      · intro ab hab hne
        rw [Finset.mem_antidiagonal] at hab
        have hab1 : ab.1 < N := by
          have : ab.1 ≠ N := fun h ↦ hne (by ext <;> omega)
          omega
        simp only [hΔb_lt ab.1 hab1, map_zero, LinearMap.zero_apply, Finset.sum_const_zero]
      · intro hmem
        exact absurd (Finset.mem_antidiagonal.mpr (add_zero N)) hmem
    have hR2 : (∑ ab ∈ Finset.antidiagonal N,
          ∑ ijk ∈ Finset.antidiagonal ab.2, ∑ jk ∈ Finset.antidiagonal ijk.2,
            D.μ ijk.1 (ψ jk.1 y) (defectBracket D ψ ab.1 x z)) =
        ⁅y, obstructionBracket D ψ N x z⁆ := by
      rw [Finset.sum_eq_single (N, 0)]
      · simp only [sum_antidiagonal_zero, hψ0, LinearMap.id_apply, D.μ_zero,
          LeftLeibnizAlgebra.bracketBil_apply, hΔb_N]
      · intro ab hab hne
        rw [Finset.mem_antidiagonal] at hab
        have hab1 : ab.1 < N := by
          have : ab.1 ≠ N := fun h ↦ hne (by ext <;> omega)
          omega
        simp only [hΔb_lt ab.1 hab1, map_zero, Finset.sum_const_zero]
      · intro hmem
        exact absurd (Finset.mem_antidiagonal.mpr (add_zero N)) hmem
    have hcore : (∑ ab ∈ Finset.antidiagonal N,
          ∑ ijk ∈ Finset.antidiagonal ab.1, ∑ jk ∈ Finset.antidiagonal ijk.2,
            D.μ ijk.1 (ψ jk.1 x) (obstructionBracket D ψ ab.2 y z)) =
        (∑ ab ∈ Finset.antidiagonal N,
          ∑ ijk ∈ Finset.antidiagonal ab.2, ∑ jk ∈ Finset.antidiagonal ijk.2,
            D.μ ijk.1 (obstructionBracket D ψ ab.1 x y) (ψ jk.2 z)) +
        ∑ ab ∈ Finset.antidiagonal N,
          ∑ ijk ∈ Finset.antidiagonal ab.2, ∑ jk ∈ Finset.antidiagonal ijk.2,
            D.μ ijk.1 (ψ jk.1 y) (obstructionBracket D ψ ab.1 x z) := by
      simp_rw [obstructionBracket_apply, map_sum, LinearMap.sum_apply]
      have hcomm1 : ∀ ab ∈ Finset.antidiagonal N, ∀ ijk ∈ Finset.antidiagonal ab.1,
          (∑ jk ∈ Finset.antidiagonal ijk.2, ∑ pqr ∈ Finset.antidiagonal ab.2,
            ∑ qr ∈ Finset.antidiagonal pqr.2,
              D.μ ijk.1 (ψ jk.1 x) (D.μ pqr.1 (ψ qr.1 y) (ψ qr.2 z))) =
          ∑ pqr ∈ Finset.antidiagonal ab.2, ∑ qr ∈ Finset.antidiagonal pqr.2,
            ∑ jk ∈ Finset.antidiagonal ijk.2,
              D.μ ijk.1 (ψ jk.1 x) (D.μ pqr.1 (ψ qr.1 y) (ψ qr.2 z)) := by
        intro _ _ _ _
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      rw [Finset.sum_congr rfl fun ab hab ↦
        Finset.sum_congr rfl fun ijk hijk ↦ hcomm1 ab hab ijk hijk]
      rw [sum_two_three_swap (fun i u p q r ↦
        ∑ jk ∈ Finset.antidiagonal u, D.μ i (ψ jk.1 x) (D.μ p (ψ q y) (ψ r z))) N]
      have hterm : ∀ ip_rest ∈ Finset.antidiagonal N,
          (∑ ip ∈ Finset.antidiagonal ip_rest.1, ∑ jqr ∈ Finset.antidiagonal ip_rest.2,
            ∑ qr ∈ Finset.antidiagonal jqr.2, ∑ jk ∈ Finset.antidiagonal jqr.1,
              D.μ ip.1 (ψ jk.1 x) (D.μ ip.2 (ψ qr.1 y) (ψ qr.2 z))) =
          (∑ ip ∈ Finset.antidiagonal ip_rest.1, ∑ jqr ∈ Finset.antidiagonal ip_rest.2,
            ∑ qr ∈ Finset.antidiagonal jqr.2, ∑ jk ∈ Finset.antidiagonal jqr.1,
              D.μ ip.1 (D.μ ip.2 (ψ jk.1 x) (ψ qr.1 y)) (ψ qr.2 z)) +
          ∑ ip ∈ Finset.antidiagonal ip_rest.1, ∑ jqr ∈ Finset.antidiagonal ip_rest.2,
            ∑ qr ∈ Finset.antidiagonal jqr.2, ∑ jk ∈ Finset.antidiagonal jqr.1,
              D.μ ip.1 (ψ qr.1 y) (D.μ ip.2 (ψ jk.1 x) (ψ qr.2 z)) := by
        intro ip_rest _
        simp_rw [← Finset.sum_add_distrib]
        rw [Finset.sum_comm]
        conv_rhs => rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun jqr _ ↦ ?_
        rw [Finset.sum_comm]
        conv_rhs => rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun qr _ ↦ ?_
        rw [Finset.sum_comm]
        conv_rhs => rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun jk _ ↦ ?_
        exact D.leibniz_coeff ip_rest.1 (ψ jk.1 x) (ψ qr.1 y) (ψ qr.2 z)
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
      have hnondep : ∀ {α β : Type} (s : Finset α) (t : Finset β) (f : (Σ _ : α, β) → L),
          (∑ p ∈ s.sigma (fun _ ↦ t), f p) = ∑ a ∈ s, ∑ b ∈ t, f ⟨a, b⟩ :=
        fun s t f ↦ Finset.sum_sigma s (fun _ ↦ t) f
      have hfour : ∀ (F : (ℕ × ℕ) → (ℕ × ℕ) → (ℕ × ℕ) → (ℕ × ℕ) → (ℕ × ℕ) → L),
          (∑ p ∈ (Finset.antidiagonal N).sigma (fun a ↦
            ((Finset.antidiagonal a.1).sigma fun _ ↦ Finset.antidiagonal a.2).sigma
              (fun bc ↦ (Finset.antidiagonal bc.2.2).sigma fun _ ↦ Finset.antidiagonal bc.2.1)),
            F p.1 p.2.1.1 p.2.1.2 p.2.2.1 p.2.2.2) =
          ∑ a ∈ Finset.antidiagonal N, ∑ b ∈ Finset.antidiagonal a.1, ∑ c ∈ Finset.antidiagonal a.2,
            ∑ d ∈ Finset.antidiagonal c.2, ∑ e ∈ Finset.antidiagonal c.1, F a b c d e := by
        intro F
        rw [sum_sigma_uncurry (Finset.antidiagonal N)]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        dsimp only
        rw [sum_sigma_uncurry ((Finset.antidiagonal a.1).sigma fun _ ↦ Finset.antidiagonal a.2),
          hnondep (Finset.antidiagonal a.1) (Finset.antidiagonal a.2)]
        refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun c _ ↦ ?_
        dsimp only
        rw [hnondep (Finset.antidiagonal c.2) (Finset.antidiagonal c.1)]
      have hRHS_rew : ∀ (G : (ℕ × ℕ) → (ℕ × ℕ) → (ℕ × ℕ) → (ℕ × ℕ) → (ℕ × ℕ) → L),
          (∑ q ∈ (Finset.antidiagonal N).sigma (fun ab ↦
            ((Finset.antidiagonal ab.2).sigma fun _ ↦ Finset.antidiagonal ab.1).sigma
              (fun ipq ↦ (Finset.antidiagonal ipq.1.2).sigma fun _ ↦ Finset.antidiagonal ipq.2.2)),
            G q.1 q.2.1.1 q.2.2.1 q.2.1.2 q.2.2.2) =
          ∑ ab ∈ Finset.antidiagonal N,
            ∑ ijk ∈ Finset.antidiagonal ab.2, ∑ jk ∈ Finset.antidiagonal ijk.2,
              ∑ pqr ∈ Finset.antidiagonal ab.1, ∑ qr ∈ Finset.antidiagonal pqr.2,
                G ab ijk jk pqr qr := by
        intro G
        rw [sum_sigma_uncurry (Finset.antidiagonal N)]
        refine Finset.sum_congr rfl fun ab _ ↦ ?_
        dsimp only
        rw [sum_sigma_uncurry ((Finset.antidiagonal ab.2).sigma fun _ ↦ Finset.antidiagonal ab.1),
          hnondep (Finset.antidiagonal ab.2) (Finset.antidiagonal ab.1)]
        refine Finset.sum_congr rfl fun ijk _ ↦ ?_
        dsimp only
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun pqr _ ↦ ?_
        rw [hnondep (Finset.antidiagonal ijk.2) (Finset.antidiagonal pqr.2)]
      have hterm1 : (∑ ip_rest ∈ Finset.antidiagonal N,
            ∑ ip ∈ Finset.antidiagonal ip_rest.1, ∑ jqr ∈ Finset.antidiagonal ip_rest.2,
              ∑ qr ∈ Finset.antidiagonal jqr.2, ∑ jk ∈ Finset.antidiagonal jqr.1,
                D.μ ip.1 (D.μ ip.2 (ψ jk.1 x) (ψ qr.1 y)) (ψ qr.2 z)) =
          ∑ ab ∈ Finset.antidiagonal N,
            ∑ ijk ∈ Finset.antidiagonal ab.2, ∑ jk ∈ Finset.antidiagonal ijk.2,
              ∑ pqr ∈ Finset.antidiagonal ab.1, ∑ qr ∈ Finset.antidiagonal pqr.2,
                D.μ ijk.1 (D.μ pqr.1 (ψ qr.1 x) (ψ qr.2 y)) (ψ jk.2 z) := by
        rw [← hfour (fun _ ip _ qr jk ↦ D.μ ip.1 (D.μ ip.2 (ψ jk.1 x) (ψ qr.1 y)) (ψ qr.2 z)),
          ← hRHS_rew (fun _ ijk jk pqr qr ↦
            D.μ ijk.1 (D.μ pqr.1 (ψ qr.1 x) (ψ qr.2 y)) (ψ jk.2 z))]
        refine Finset.sum_nbij'
          (fun p ↦ ⟨⟨p.2.1.1.2 + (p.2.2.2.1 + p.2.2.1.1),
              p.2.1.1.1 + (p.2.2.2.2 + p.2.2.1.2)⟩,
            ⟨⟨⟨p.2.1.1.1, p.2.2.2.2 + p.2.2.1.2⟩, ⟨p.2.1.1.2, p.2.2.2.1 + p.2.2.1.1⟩⟩,
              ⟨⟨p.2.2.2.2, p.2.2.1.2⟩, ⟨p.2.2.2.1, p.2.2.1.1⟩⟩⟩⟩)
          (fun q ↦ ⟨⟨q.2.1.1.1 + q.2.1.2.1,
              (q.2.2.2.1 + q.2.2.1.1) + (q.2.2.2.2 + q.2.2.1.2)⟩,
            ⟨⟨⟨q.2.1.1.1, q.2.1.2.1⟩, ⟨q.2.2.2.1 + q.2.2.1.1, q.2.2.2.2 + q.2.2.1.2⟩⟩,
              ⟨⟨q.2.2.2.2, q.2.2.1.2⟩, ⟨q.2.2.2.1, q.2.2.1.1⟩⟩⟩⟩)
          ?_ ?_ ?_ ?_ ?_
        · intro ⟨ip_rest, ⟨ip, jqr⟩, ⟨qr, jk⟩⟩ hp
          simp only [Finset.mem_sigma, Finset.mem_antidiagonal] at hp ⊢
          rcases hp with ⟨h1, ⟨h2, h3⟩, ⟨h4, h5⟩⟩
          exact ⟨by omega, ⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩⟩⟩
        · intro ⟨ab, ⟨ijk, pqr⟩, ⟨jk', qr'⟩⟩ hq
          simp only [Finset.mem_sigma, Finset.mem_antidiagonal] at hq ⊢
          rcases hq with ⟨h1, ⟨h2, h3⟩, ⟨h4, h5⟩⟩
          exact ⟨by omega, ⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩⟩⟩
        · intro ⟨⟨r1, r2⟩, ⟨⟨i1, i2⟩, ⟨j1, j2⟩⟩, ⟨⟨q1, q2⟩, ⟨k1, k2⟩⟩⟩ hp
          simp only [Finset.mem_sigma, Finset.mem_antidiagonal] at hp
          rcases hp with ⟨_, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
          rfl
        · intro ⟨⟨a1, a2⟩, ⟨⟨i1, i2⟩, ⟨p1, p2⟩⟩, ⟨⟨j1, j2⟩, ⟨q1, q2⟩⟩⟩ hq
          simp only [Finset.mem_sigma, Finset.mem_antidiagonal] at hq
          rcases hq with ⟨_, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
          rfl
        · intro _ _; rfl
      have hterm2 : (∑ ip_rest ∈ Finset.antidiagonal N,
            ∑ ip ∈ Finset.antidiagonal ip_rest.1, ∑ jqr ∈ Finset.antidiagonal ip_rest.2,
              ∑ qr ∈ Finset.antidiagonal jqr.2, ∑ jk ∈ Finset.antidiagonal jqr.1,
                D.μ ip.1 (ψ qr.1 y) (D.μ ip.2 (ψ jk.1 x) (ψ qr.2 z))) =
          ∑ ab ∈ Finset.antidiagonal N,
            ∑ ijk ∈ Finset.antidiagonal ab.2, ∑ jk ∈ Finset.antidiagonal ijk.2,
              ∑ pqr ∈ Finset.antidiagonal ab.1, ∑ qr ∈ Finset.antidiagonal pqr.2,
                D.μ ijk.1 (ψ jk.1 y) (D.μ pqr.1 (ψ qr.1 x) (ψ qr.2 z)) := by
        rw [← hfour (fun _ ip _ qr jk ↦ D.μ ip.1 (ψ qr.1 y) (D.μ ip.2 (ψ jk.1 x) (ψ qr.2 z))),
          ← hRHS_rew (fun _ ijk jk pqr qr ↦
            D.μ ijk.1 (ψ jk.1 y) (D.μ pqr.1 (ψ qr.1 x) (ψ qr.2 z)))]
        refine Finset.sum_nbij'
          (fun p ↦ ⟨⟨p.2.1.1.2 + (p.2.2.2.1 + p.2.2.1.2),
              p.2.1.1.1 + (p.2.2.1.1 + p.2.2.2.2)⟩,
            ⟨⟨⟨p.2.1.1.1, p.2.2.1.1 + p.2.2.2.2⟩, ⟨p.2.1.1.2, p.2.2.2.1 + p.2.2.1.2⟩⟩,
              ⟨⟨p.2.2.1.1, p.2.2.2.2⟩, ⟨p.2.2.2.1, p.2.2.1.2⟩⟩⟩⟩)
          (fun q ↦ ⟨⟨q.2.1.1.1 + q.2.1.2.1,
              (q.2.2.2.1 + q.2.2.1.2) + (q.2.2.1.1 + q.2.2.2.2)⟩,
            ⟨⟨⟨q.2.1.1.1, q.2.1.2.1⟩, ⟨q.2.2.2.1 + q.2.2.1.2, q.2.2.1.1 + q.2.2.2.2⟩⟩,
              ⟨⟨q.2.2.1.1, q.2.2.2.2⟩, ⟨q.2.2.2.1, q.2.2.1.2⟩⟩⟩⟩)
          ?_ ?_ ?_ ?_ ?_
        · intro ⟨ip_rest, ⟨ip, jqr⟩, ⟨qr, jk⟩⟩ hp
          simp only [Finset.mem_sigma, Finset.mem_antidiagonal] at hp ⊢
          rcases hp with ⟨h1, ⟨h2, h3⟩, ⟨h4, h5⟩⟩
          exact ⟨by omega, ⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩⟩⟩
        · intro ⟨ab, ⟨ijk, pqr⟩, ⟨jk', qr'⟩⟩ hq
          simp only [Finset.mem_sigma, Finset.mem_antidiagonal] at hq ⊢
          rcases hq with ⟨h1, ⟨h2, h3⟩, ⟨h4, h5⟩⟩
          exact ⟨by omega, ⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩⟩⟩
        · intro ⟨⟨r1, r2⟩, ⟨⟨i1, i2⟩, ⟨j1, j2⟩⟩, ⟨⟨q1, q2⟩, ⟨k1, k2⟩⟩⟩ hp
          simp only [Finset.mem_sigma, Finset.mem_antidiagonal] at hp
          rcases hp with ⟨_, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
          rfl
        · intro ⟨⟨a1, a2⟩, ⟨⟨i1, i2⟩, ⟨p1, p2⟩⟩, ⟨⟨j1, j2⟩, ⟨q1, q2⟩⟩⟩ hq
          simp only [Finset.mem_sigma, Finset.mem_antidiagonal] at hq
          rcases hq with ⟨_, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
          rfl
        · intro _ _; rfl
      rw [hterm1, hterm2]
    have hsplitL : (∑ ab ∈ Finset.antidiagonal N,
          ∑ ijk ∈ Finset.antidiagonal ab.1, ∑ jk ∈ Finset.antidiagonal ijk.2,
            D.μ ijk.1 (ψ jk.1 x) (obstructionBracket D ψ ab.2 y z)) =
        ⁅x, obstructionBracket D ψ N y z⁆ +
          ∑ rM ∈ Finset.antidiagonal N, obstructionBracket D ψ rM.2 x ⁅y, z⁆ := by
      have heq : ∀ ab ∈ Finset.antidiagonal N,
          (∑ ijk ∈ Finset.antidiagonal ab.1, ∑ jk ∈ Finset.antidiagonal ijk.2,
            D.μ ijk.1 (ψ jk.1 x) (obstructionBracket D ψ ab.2 y z)) =
          (∑ ijk ∈ Finset.antidiagonal ab.1, ∑ jk ∈ Finset.antidiagonal ijk.2,
            D.μ ijk.1 (ψ jk.1 x) (defectBracket D ψ ab.2 y z)) +
          ∑ ijk ∈ Finset.antidiagonal ab.1, ∑ jk ∈ Finset.antidiagonal ijk.2,
            D.μ ijk.1 (ψ jk.1 x) (ψ ab.2 ⁅y, z⁆) := by
        intro ab _
        simp_rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun ijk _ ↦ Finset.sum_congr rfl fun jk _ ↦ ?_
        have hd : obstructionBracket D ψ ab.2 y z =
            defectBracket D ψ ab.2 y z + ψ ab.2 ⁅y, z⁆ := by
          dsimp only [defectBracket]; abel
        rw [hd, map_add]
      rw [Finset.sum_congr rfl heq, Finset.sum_add_distrib, hL]
      congr 1
      exact sum_triple_right_free (fun i j b ↦ D.μ i (ψ j x) (ψ b ⁅y, z⁆)) N
    have hsplitR1 : (∑ ab ∈ Finset.antidiagonal N,
          ∑ ijk ∈ Finset.antidiagonal ab.2, ∑ jk ∈ Finset.antidiagonal ijk.2,
            D.μ ijk.1 (obstructionBracket D ψ ab.1 x y) (ψ jk.2 z)) =
        ⁅obstructionBracket D ψ N x y, z⁆ +
          ∑ rM ∈ Finset.antidiagonal N, obstructionBracket D ψ rM.2 ⁅x, y⁆ z := by
      have heq : ∀ ab ∈ Finset.antidiagonal N,
          (∑ ijk ∈ Finset.antidiagonal ab.2, ∑ jk ∈ Finset.antidiagonal ijk.2,
            D.μ ijk.1 (obstructionBracket D ψ ab.1 x y) (ψ jk.2 z)) =
          (∑ ijk ∈ Finset.antidiagonal ab.2, ∑ jk ∈ Finset.antidiagonal ijk.2,
            D.μ ijk.1 (defectBracket D ψ ab.1 x y) (ψ jk.2 z)) +
          ∑ ijk ∈ Finset.antidiagonal ab.2, ∑ jk ∈ Finset.antidiagonal ijk.2,
            D.μ ijk.1 (ψ ab.1 ⁅x, y⁆) (ψ jk.2 z) := by
        intro ab _
        simp_rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun ijk _ ↦ Finset.sum_congr rfl fun jk _ ↦ ?_
        have hd : obstructionBracket D ψ ab.1 x y =
            defectBracket D ψ ab.1 x y + ψ ab.1 ⁅x, y⁆ := by
          dsimp only [defectBracket]; abel
        rw [hd, map_add, LinearMap.add_apply]
      rw [Finset.sum_congr rfl heq, Finset.sum_add_distrib, hR1]
      congr 1
      exact sum_triple_left_r1_free (fun i a k ↦ D.μ i (ψ a ⁅x, y⁆) (ψ k z)) N
    have hsplitR2 : (∑ ab ∈ Finset.antidiagonal N,
          ∑ ijk ∈ Finset.antidiagonal ab.2, ∑ jk ∈ Finset.antidiagonal ijk.2,
            D.μ ijk.1 (ψ jk.1 y) (obstructionBracket D ψ ab.1 x z)) =
        ⁅y, obstructionBracket D ψ N x z⁆ +
          ∑ rM ∈ Finset.antidiagonal N, obstructionBracket D ψ rM.2 y ⁅x, z⁆ := by
      have heq : ∀ ab ∈ Finset.antidiagonal N,
          (∑ ijk ∈ Finset.antidiagonal ab.2, ∑ jk ∈ Finset.antidiagonal ijk.2,
            D.μ ijk.1 (ψ jk.1 y) (obstructionBracket D ψ ab.1 x z)) =
          (∑ ijk ∈ Finset.antidiagonal ab.2, ∑ jk ∈ Finset.antidiagonal ijk.2,
            D.μ ijk.1 (ψ jk.1 y) (defectBracket D ψ ab.1 x z)) +
          ∑ ijk ∈ Finset.antidiagonal ab.2, ∑ jk ∈ Finset.antidiagonal ijk.2,
            D.μ ijk.1 (ψ jk.1 y) (ψ ab.1 ⁅x, z⁆) := by
        intro ab _
        simp_rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun ijk _ ↦ Finset.sum_congr rfl fun jk _ ↦ ?_
        have hd : obstructionBracket D ψ ab.1 x z =
            defectBracket D ψ ab.1 x z + ψ ab.1 ⁅x, z⁆ := by
          dsimp only [defectBracket]; abel
        rw [hd, map_add]
      rw [Finset.sum_congr rfl heq, Finset.sum_add_distrib, hR2]
      congr 1
      exact sum_triple_left_r2_free (fun i j a ↦ D.μ i (ψ j y) (ψ a ⁅x, z⁆)) N
    have h0N_mem : (0, N) ∈ Finset.antidiagonal N := Finset.mem_antidiagonal.mpr (zero_add N)
    have hrM_cancel : (∑ rM ∈ Finset.antidiagonal N, obstructionBracket D ψ rM.2 x ⁅y, z⁆) -
        ((∑ rM ∈ Finset.antidiagonal N, obstructionBracket D ψ rM.2 ⁅x, y⁆ z) +
          ∑ rM ∈ Finset.antidiagonal N, obstructionBracket D ψ rM.2 y ⁅x, z⁆) =
        obstructionBracket D ψ N x ⁅y, z⁆ -
          (obstructionBracket D ψ N ⁅x, y⁆ z + obstructionBracket D ψ N y ⁅x, z⁆) := by
      rw [← Finset.add_sum_erase _ _ h0N_mem, ← Finset.add_sum_erase _ _ h0N_mem,
        ← Finset.add_sum_erase _ _ h0N_mem]
      dsimp only
      have hrest_eq : (∑ rM ∈ (Finset.antidiagonal N).erase (0, N),
            obstructionBracket D ψ rM.2 x ⁅y, z⁆) =
          (∑ rM ∈ (Finset.antidiagonal N).erase (0, N),
            obstructionBracket D ψ rM.2 ⁅x, y⁆ z) +
          ∑ rM ∈ (Finset.antidiagonal N).erase (0, N),
            obstructionBracket D ψ rM.2 y ⁅x, z⁆ := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun rM hrM ↦ ?_
        rcases Finset.mem_erase.mp hrM with ⟨hne, hmem⟩
        rw [Finset.mem_antidiagonal] at hmem
        have hr2 : rM.2 < N := by
          have : rM.2 ≠ N := fun h ↦ hne (by ext <;> omega)
          omega
        rw [← hb_lt rM.2 hr2, ← hb_lt rM.2 hr2, ← hb_lt rM.2 hr2,
          LeftLeibnizRing.leibniz_lie x y z, map_add]
      rw [hrest_eq]
      abel
    have htot := hcore
    rw [hsplitL, hsplitR1, hsplitR2] at htot
    calc
      ⁅x, obstructionBracket D ψ N y z⁆ - ⁅y, obstructionBracket D ψ N x z⁆ -
          ⁅obstructionBracket D ψ N x y, z⁆ - obstructionBracket D ψ N ⁅x, y⁆ z -
          obstructionBracket D ψ N y ⁅x, z⁆ + obstructionBracket D ψ N x ⁅y, z⁆
          = (⁅x, obstructionBracket D ψ N y z⁆ -
              (⁅obstructionBracket D ψ N x y, z⁆ + ⁅y, obstructionBracket D ψ N x z⁆)) +
            (obstructionBracket D ψ N x ⁅y, z⁆ -
              (obstructionBracket D ψ N ⁅x, y⁆ z + obstructionBracket D ψ N y ⁅x, z⁆)) := by
            abel
      _ = (⁅x, obstructionBracket D ψ N y z⁆ -
              (⁅obstructionBracket D ψ N x y, z⁆ + ⁅y, obstructionBracket D ψ N x z⁆)) +
            ((∑ rM ∈ Finset.antidiagonal N, obstructionBracket D ψ rM.2 x ⁅y, z⁆) -
              ((∑ rM ∈ Finset.antidiagonal N, obstructionBracket D ψ rM.2 ⁅x, y⁆ z) +
                ∑ rM ∈ Finset.antidiagonal N, obstructionBracket D ψ rM.2 y ⁅x, z⁆)) := by
            rw [hrM_cancel]
      _ = (⁅x, obstructionBracket D ψ N y z⁆ +
              ∑ rM ∈ Finset.antidiagonal N, obstructionBracket D ψ rM.2 x ⁅y, z⁆) -
            ((⁅obstructionBracket D ψ N x y, z⁆ +
                ∑ rM ∈ Finset.antidiagonal N, obstructionBracket D ψ rM.2 ⁅x, y⁆ z) +
              (⁅y, obstructionBracket D ψ N x z⁆ +
                ∑ rM ∈ Finset.antidiagonal N, obstructionBracket D ψ rM.2 y ⁅x, z⁆)) := by
            abel
      _ = 0 := sub_eq_zero.mpr htot
  · apply (cochain2Equiv R L L).injective
    ext x y
    rw [FormalDeformation.opCoboundary_one_add_phiMap_two_apply_symm, map_zero,
      LinearMap.zero_apply, LinearMap.zero_apply]
    simp only [ModifiedRotaBaxterRep.regular_lact_apply, ModifiedRotaBaxterRep.regular_ract_apply,
      ModifiedRotaBaxterRep.regular_opV]
    have hLHS : (∑ iab ∈ Finset.antidiagonal N,
          ∑ ab ∈ Finset.antidiagonal iab.2,
            D.μ iab.1 (obstructionOp D ψ ab.1 x) (obstructionOp D ψ ab.2 y)) =
        ⁅obstructionOp D ψ N x, K y⁆ + ⁅K x, obstructionOp D ψ N y⁆ +
          obstructionBracket D ψ N (K x) (K y) := by
      have hsplit1 : ∀ iab ∈ Finset.antidiagonal N,
          (∑ ab ∈ Finset.antidiagonal iab.2,
            D.μ iab.1 (obstructionOp D ψ ab.1 x) (obstructionOp D ψ ab.2 y)) =
          (∑ ab ∈ Finset.antidiagonal iab.2,
            D.μ iab.1 (defectOp D ψ ab.1 x) (defectOp D ψ ab.2 y)) +
          (∑ ab ∈ Finset.antidiagonal iab.2,
            D.μ iab.1 (defectOp D ψ ab.1 x) (ψ ab.2 (K y))) +
          (∑ ab ∈ Finset.antidiagonal iab.2,
            D.μ iab.1 (ψ ab.1 (K x)) (defectOp D ψ ab.2 y)) +
          ∑ ab ∈ Finset.antidiagonal iab.2,
            D.μ iab.1 (ψ ab.1 (K x)) (ψ ab.2 (K y)) := by
        intro iab _
        simp_rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun ab _ ↦ ?_
        have hdx : obstructionOp D ψ ab.1 x = defectOp D ψ ab.1 x + ψ ab.1 (K x) := by
          dsimp only [defectOp]; abel
        have hdy : obstructionOp D ψ ab.2 y = defectOp D ψ ab.2 y + ψ ab.2 (K y) := by
          dsimp only [defectOp]; abel
        rw [hdx, hdy]
        simp only [map_add, LinearMap.add_apply]
        abel
      rw [Finset.sum_congr rfl hsplit1]
      simp_rw [Finset.sum_add_distrib]
      have hdd : (∑ iab ∈ Finset.antidiagonal N,
          ∑ ab ∈ Finset.antidiagonal iab.2,
            D.μ iab.1 (defectOp D ψ ab.1 x) (defectOp D ψ ab.2 y)) = 0 := by
        refine Finset.sum_eq_zero fun iab hiab ↦ Finset.sum_eq_zero fun ab hab ↦ ?_
        rw [Finset.mem_antidiagonal] at hiab hab
        by_cases ha1 : ab.1 < N
        · simp only [hΔo_lt ab.1 ha1, map_zero, LinearMap.zero_apply]
        · have ha2 : ab.2 < N := by omega
          simp only [hΔo_lt ab.2 ha2, map_zero]
      have hdψ : (∑ iab ∈ Finset.antidiagonal N,
          ∑ ab ∈ Finset.antidiagonal iab.2,
            D.μ iab.1 (defectOp D ψ ab.1 x) (ψ ab.2 (K y))) =
          ⁅obstructionOp D ψ N x, K y⁆ := by
        rw [Finset.sum_eq_single (0, N)]
        · rw [Finset.sum_eq_single (N, 0)]
          · simp only [hΔo_N, hψ0, LinearMap.id_apply, D.μ_zero,
              LeftLeibnizAlgebra.bracketBil_apply]
          · intro ab hab hne
            rw [Finset.mem_antidiagonal] at hab
            have ha1 : ab.1 < N := by
              have : ab.1 ≠ N := fun h ↦ hne (by ext <;> omega)
              omega
            simp only [hΔo_lt ab.1 ha1, map_zero, LinearMap.zero_apply]
          · intro hmem
            exact absurd (Finset.mem_antidiagonal.mpr (add_zero N)) hmem
        · intro iab hiab hne
          rw [Finset.mem_antidiagonal] at hiab
          refine Finset.sum_eq_zero fun ab hab ↦ ?_
          rw [Finset.mem_antidiagonal] at hab
          have ha1 : ab.1 < N := by
            have : iab.2 ≠ N := fun h ↦ hne (by ext <;> omega)
            omega
          simp only [hΔo_lt ab.1 ha1, map_zero, LinearMap.zero_apply]
        · intro hmem
          exact absurd (Finset.mem_antidiagonal.mpr (zero_add N)) hmem
      have hψd : (∑ iab ∈ Finset.antidiagonal N,
          ∑ ab ∈ Finset.antidiagonal iab.2,
            D.μ iab.1 (ψ ab.1 (K x)) (defectOp D ψ ab.2 y)) =
          ⁅K x, obstructionOp D ψ N y⁆ := by
        rw [Finset.sum_eq_single (0, N)]
        · rw [Finset.sum_eq_single (0, N)]
          · simp only [hΔo_N, hψ0, LinearMap.id_apply, D.μ_zero,
              LeftLeibnizAlgebra.bracketBil_apply]
          · intro ab hab hne
            rw [Finset.mem_antidiagonal] at hab
            have ha2 : ab.2 < N := by
              have : ab.2 ≠ N := fun h ↦ hne (by ext <;> omega)
              omega
            simp only [hΔo_lt ab.2 ha2, map_zero]
          · intro hmem
            exact absurd (Finset.mem_antidiagonal.mpr (zero_add N)) hmem
        · intro iab hiab hne
          rw [Finset.mem_antidiagonal] at hiab
          refine Finset.sum_eq_zero fun ab hab ↦ ?_
          rw [Finset.mem_antidiagonal] at hab
          have ha2 : ab.2 < N := by
            have : iab.2 ≠ N := fun h ↦ hne (by ext <;> omega)
            omega
          simp only [hΔo_lt ab.2 ha2, map_zero]
        · intro hmem
          exact absurd (Finset.mem_antidiagonal.mpr (zero_add N)) hmem
      rw [hdd, hdψ, hψd, zero_add]
      abel
    have hcore_mrb : (∑ iab ∈ Finset.antidiagonal N,
          ∑ ab ∈ Finset.antidiagonal iab.2,
            D.μ iab.1 (obstructionOp D ψ ab.1 x) (obstructionOp D ψ ab.2 y)) =
        (∑ icd ∈ Finset.antidiagonal N,
          ∑ cd ∈ Finset.antidiagonal icd.2,
            D.K_ser icd.1 (∑ jk ∈ Finset.antidiagonal cd.2,
              D.μ jk.1 (obstructionOp D ψ cd.1 x) (ψ jk.2 y))) +
        (∑ icd ∈ Finset.antidiagonal N,
          ∑ cd ∈ Finset.antidiagonal icd.2,
            D.K_ser icd.1 (∑ jk ∈ Finset.antidiagonal cd.1,
              D.μ jk.1 (ψ jk.2 x) (obstructionOp D ψ cd.2 y))) +
        wt • obstructionBracket D ψ N x y := by
      simp_rw [obstructionOp_apply, map_sum, LinearMap.sum_apply]
      have hcomm_mrb : ∀ iab ∈ Finset.antidiagonal N, ∀ ab ∈ Finset.antidiagonal iab.2,
          (∑ pq ∈ Finset.antidiagonal ab.2, ∑ jk ∈ Finset.antidiagonal ab.1,
            D.μ iab.1 (D.K_ser jk.1 (ψ jk.2 x)) (D.K_ser pq.1 (ψ pq.2 y))) =
          ∑ jk ∈ Finset.antidiagonal ab.1, ∑ pq ∈ Finset.antidiagonal ab.2,
            D.μ iab.1 (D.K_ser jk.1 (ψ jk.2 x)) (D.K_ser pq.1 (ψ pq.2 y)) :=
        fun _ _ _ _ ↦ Finset.sum_comm
      rw [Finset.sum_congr rfl fun iab hiab ↦
        Finset.sum_congr rfl fun ab hab ↦ hcomm_mrb iab hiab ab hab]
      rw [sum_mrb_lhs_group
        (fun i j p k q ↦ D.μ i (D.K_ser j (ψ k x)) (D.K_ser p (ψ q y))) N]
      have hterm : ∀ uv ∈ Finset.antidiagonal N,
          (∑ ijp ∈ Finset.antidiagonal uv.1, ∑ jp ∈ Finset.antidiagonal ijp.2,
            ∑ kq ∈ Finset.antidiagonal uv.2,
              D.μ ijp.1 (D.K_ser jp.1 (ψ kq.1 x)) (D.K_ser jp.2 (ψ kq.2 y))) =
          (∑ ijp ∈ Finset.antidiagonal uv.1, ∑ jp ∈ Finset.antidiagonal ijp.2,
            ∑ kq ∈ Finset.antidiagonal uv.2,
              D.K_ser ijp.1 (D.μ jp.1 (D.K_ser jp.2 (ψ kq.1 x)) (ψ kq.2 y))) +
          (∑ ijp ∈ Finset.antidiagonal uv.1, ∑ jp ∈ Finset.antidiagonal ijp.2,
            ∑ kq ∈ Finset.antidiagonal uv.2,
              D.K_ser ijp.1 (D.μ jp.1 (ψ kq.1 x) (D.K_ser jp.2 (ψ kq.2 y)))) +
          ∑ kq ∈ Finset.antidiagonal uv.2, wt • D.μ uv.1 (ψ kq.1 x) (ψ kq.2 y) := by
        intro uv _
        have hstep : ∀ kq ∈ Finset.antidiagonal uv.2,
            (∑ ijp ∈ Finset.antidiagonal uv.1, ∑ jp ∈ Finset.antidiagonal ijp.2,
              D.μ ijp.1 (D.K_ser jp.1 (ψ kq.1 x)) (D.K_ser jp.2 (ψ kq.2 y))) =
            (∑ ijp ∈ Finset.antidiagonal uv.1, ∑ jp ∈ Finset.antidiagonal ijp.2,
              D.K_ser ijp.1 (D.μ jp.1 (D.K_ser jp.2 (ψ kq.1 x)) (ψ kq.2 y))) +
            (∑ ijp ∈ Finset.antidiagonal uv.1, ∑ jp ∈ Finset.antidiagonal ijp.2,
              D.K_ser ijp.1 (D.μ jp.1 (ψ kq.1 x) (D.K_ser jp.2 (ψ kq.2 y)))) +
            wt • D.μ uv.1 (ψ kq.1 x) (ψ kq.2 y) := by
          intro kq _
          have hm := D.mrb_coeff uv.1 (ψ kq.1 x) (ψ kq.2 y)
          simp only [map_add, Finset.sum_add_distrib] at hm
          exact hm
        have hcomm_outer :
            (∑ ijp ∈ Finset.antidiagonal uv.1, ∑ jp ∈ Finset.antidiagonal ijp.2,
              ∑ kq ∈ Finset.antidiagonal uv.2,
                D.μ ijp.1 (D.K_ser jp.1 (ψ kq.1 x)) (D.K_ser jp.2 (ψ kq.2 y))) =
            ∑ kq ∈ Finset.antidiagonal uv.2,
              ∑ ijp ∈ Finset.antidiagonal uv.1, ∑ jp ∈ Finset.antidiagonal ijp.2,
                D.μ ijp.1 (D.K_ser jp.1 (ψ kq.1 x)) (D.K_ser jp.2 (ψ kq.2 y)) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun ijp _ ↦ Finset.sum_comm
        rw [hcomm_outer, Finset.sum_congr rfl hstep]
        simp_rw [Finset.sum_add_distrib]
        congr 1
        · congr 1
          · rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun ijp _ ↦ Finset.sum_comm
          · rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun ijp _ ↦ Finset.sum_comm
      rw [Finset.sum_congr rfl hterm]
      simp_rw [Finset.sum_add_distrib]
      congr 1
      · congr 1
        · simp_rw [map_sum]
          exact (sum_mrb_rhs_left_group_alt
            (fun i j p k q ↦ D.K_ser i (D.μ j (D.K_ser p (ψ k x)) (ψ q y))) N).symm
        · rw [← sum_mrb_rhs_right_group
            (fun i j p k q ↦ D.K_ser i (D.μ j (ψ k x) (D.K_ser p (ψ q y)))) N]
      · simp only [obstructionBracket_apply, Finset.smul_sum]
    have hRHS1 : (∑ icd ∈ Finset.antidiagonal N,
          ∑ cd ∈ Finset.antidiagonal icd.2,
            D.K_ser icd.1 (∑ jk ∈ Finset.antidiagonal cd.2,
              D.μ jk.1 (obstructionOp D ψ cd.1 x) (ψ jk.2 y))) =
        K ⁅obstructionOp D ψ N x, y⁆ + K (obstructionBracket D ψ N (K x) y) +
          obstructionOp D ψ N ⁅K x, y⁆ := by
      have heq1 : ∀ icd ∈ Finset.antidiagonal N,
          (∑ cd ∈ Finset.antidiagonal icd.2,
            D.K_ser icd.1 (∑ jk ∈ Finset.antidiagonal cd.2,
              D.μ jk.1 (obstructionOp D ψ cd.1 x) (ψ jk.2 y))) =
          (∑ cd ∈ Finset.antidiagonal icd.2,
            D.K_ser icd.1 (∑ jk ∈ Finset.antidiagonal cd.2,
              D.μ jk.1 (defectOp D ψ cd.1 x) (ψ jk.2 y))) +
          D.K_ser icd.1 (obstructionBracket D ψ icd.2 (K x) y) := by
        intro icd _
        have hsum_split : (∑ cd ∈ Finset.antidiagonal icd.2,
              ∑ jk ∈ Finset.antidiagonal cd.2,
                D.μ jk.1 (obstructionOp D ψ cd.1 x) (ψ jk.2 y)) =
            (∑ cd ∈ Finset.antidiagonal icd.2,
              ∑ jk ∈ Finset.antidiagonal cd.2,
                D.μ jk.1 (defectOp D ψ cd.1 x) (ψ jk.2 y)) +
            obstructionBracket D ψ icd.2 (K x) y := by
          have h1 : ∀ cd ∈ Finset.antidiagonal icd.2,
              (∑ jk ∈ Finset.antidiagonal cd.2,
                D.μ jk.1 (obstructionOp D ψ cd.1 x) (ψ jk.2 y)) =
              (∑ jk ∈ Finset.antidiagonal cd.2,
                D.μ jk.1 (defectOp D ψ cd.1 x) (ψ jk.2 y)) +
              ∑ jk ∈ Finset.antidiagonal cd.2,
                D.μ jk.1 (ψ cd.1 (K x)) (ψ jk.2 y) := by
            intro cd _
            simp_rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun jk _ ↦ ?_
            have hdx : obstructionOp D ψ cd.1 x = defectOp D ψ cd.1 x + ψ cd.1 (K x) := by
              dsimp only [defectOp]; abel
            rw [hdx, map_add, LinearMap.add_apply]
          rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib]
          congr 1
          rw [sum_antidiagonal_swap (fun a b ↦
            ∑ jk ∈ Finset.antidiagonal b, D.μ jk.1 (ψ a (K x)) (ψ jk.2 y)) icd.2]
          rw [sum_antidiagonal_assoc (fun j k a ↦ D.μ j (ψ a (K x)) (ψ k y)) icd.2]
          refine Finset.sum_congr rfl fun bc _ ↦ ?_
          exact sum_antidiagonal_swap (fun k a ↦ D.μ bc.1 (ψ a (K x)) (ψ k y)) bc.2
        rw [← map_sum, hsum_split, map_add, map_sum]
      rw [Finset.sum_congr rfl heq1, Finset.sum_add_distrib]
      have hd_part : (∑ icd ∈ Finset.antidiagonal N,
          ∑ cd ∈ Finset.antidiagonal icd.2,
            D.K_ser icd.1 (∑ jk ∈ Finset.antidiagonal cd.2,
              D.μ jk.1 (defectOp D ψ cd.1 x) (ψ jk.2 y))) =
          K ⁅obstructionOp D ψ N x, y⁆ := by
        rw [Finset.sum_eq_single (0, N)]
        · rw [Finset.sum_eq_single (N, 0)]
          · simp only [sum_antidiagonal_zero, hΔo_N, hψ0, LinearMap.id_apply, D.μ_zero,
              D.K_zero, LeftLeibnizAlgebra.bracketBil_apply]
          · intro cd hcd hne
            rw [Finset.mem_antidiagonal] at hcd
            have hc1 : cd.1 < N := by
              have : cd.1 ≠ N := fun h ↦ hne (by ext <;> omega)
              omega
            simp only [hΔo_lt cd.1 hc1, map_zero, LinearMap.zero_apply, Finset.sum_const_zero]
          · intro hmem
            exact absurd (Finset.mem_antidiagonal.mpr (add_zero N)) hmem
        · intro icd hicd hne
          rw [Finset.mem_antidiagonal] at hicd
          refine Finset.sum_eq_zero fun cd hcd ↦ ?_
          rw [Finset.mem_antidiagonal] at hcd
          have hc1 : cd.1 < N := by
            have : icd.2 ≠ N := fun h ↦ hne (by ext <;> omega)
            omega
          simp only [hΔo_lt cd.1 hc1, map_zero, LinearMap.zero_apply, Finset.sum_const_zero]
        · intro hmem
          exact absurd (Finset.mem_antidiagonal.mpr (zero_add N)) hmem
      have heq2 : ∀ icd ∈ Finset.antidiagonal N,
          D.K_ser icd.1 (obstructionBracket D ψ icd.2 (K x) y) =
          D.K_ser icd.1 (defectBracket D ψ icd.2 (K x) y) +
            D.K_ser icd.1 (ψ icd.2 ⁅K x, y⁆) := by
        intro icd _
        have hdb : obstructionBracket D ψ icd.2 (K x) y =
            defectBracket D ψ icd.2 (K x) y + ψ icd.2 ⁅K x, y⁆ := by
          dsimp only [defectBracket]; abel
        rw [hdb, map_add]
      rw [hd_part, Finset.sum_congr rfl heq2, Finset.sum_add_distrib]
      have hb_part : (∑ icd ∈ Finset.antidiagonal N,
          D.K_ser icd.1 (defectBracket D ψ icd.2 (K x) y)) =
          K (obstructionBracket D ψ N (K x) y) := by
        rw [Finset.sum_eq_single (0, N)]
        · simp only [hΔb_N, D.K_zero]
        · intro icd hicd hne
          rw [Finset.mem_antidiagonal] at hicd
          have hc2 : icd.2 < N := by
            have : icd.2 ≠ N := fun h ↦ hne (by ext <;> omega)
            omega
          simp only [hΔb_lt icd.2 hc2, map_zero]
        · intro hmem
          exact absurd (Finset.mem_antidiagonal.mpr (zero_add N)) hmem
      rw [hb_part]
      change K ⁅obstructionOp D ψ N x, y⁆ +
          (K (obstructionBracket D ψ N (K x) y) + obstructionOp D ψ N ⁅K x, y⁆) =
        K ⁅obstructionOp D ψ N x, y⁆ + K (obstructionBracket D ψ N (K x) y) +
          obstructionOp D ψ N ⁅K x, y⁆
      abel
    have hRHS2 : (∑ icd ∈ Finset.antidiagonal N,
          ∑ cd ∈ Finset.antidiagonal icd.2,
            D.K_ser icd.1 (∑ jk ∈ Finset.antidiagonal cd.1,
              D.μ jk.1 (ψ jk.2 x) (obstructionOp D ψ cd.2 y))) =
        K ⁅x, obstructionOp D ψ N y⁆ + K (obstructionBracket D ψ N x (K y)) +
          obstructionOp D ψ N ⁅x, K y⁆ := by
      have heq1 : ∀ icd ∈ Finset.antidiagonal N,
          (∑ cd ∈ Finset.antidiagonal icd.2,
            D.K_ser icd.1 (∑ jk ∈ Finset.antidiagonal cd.1,
              D.μ jk.1 (ψ jk.2 x) (obstructionOp D ψ cd.2 y))) =
          (∑ cd ∈ Finset.antidiagonal icd.2,
            D.K_ser icd.1 (∑ jk ∈ Finset.antidiagonal cd.1,
              D.μ jk.1 (ψ jk.2 x) (defectOp D ψ cd.2 y))) +
          D.K_ser icd.1 (obstructionBracket D ψ icd.2 x (K y)) := by
        intro icd _
        have hsum_split : (∑ cd ∈ Finset.antidiagonal icd.2,
              ∑ jk ∈ Finset.antidiagonal cd.1,
                D.μ jk.1 (ψ jk.2 x) (obstructionOp D ψ cd.2 y)) =
            (∑ cd ∈ Finset.antidiagonal icd.2,
              ∑ jk ∈ Finset.antidiagonal cd.1,
                D.μ jk.1 (ψ jk.2 x) (defectOp D ψ cd.2 y)) +
            obstructionBracket D ψ icd.2 x (K y) := by
          have h1 : ∀ cd ∈ Finset.antidiagonal icd.2,
              (∑ jk ∈ Finset.antidiagonal cd.1,
                D.μ jk.1 (ψ jk.2 x) (obstructionOp D ψ cd.2 y)) =
              (∑ jk ∈ Finset.antidiagonal cd.1,
                D.μ jk.1 (ψ jk.2 x) (defectOp D ψ cd.2 y)) +
              ∑ jk ∈ Finset.antidiagonal cd.1,
                D.μ jk.1 (ψ jk.2 x) (ψ cd.2 (K y)) := by
            intro cd _
            simp_rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun jk _ ↦ ?_
            have hdy : obstructionOp D ψ cd.2 y = defectOp D ψ cd.2 y + ψ cd.2 (K y) := by
              dsimp only [defectOp]; abel
            rw [hdy, map_add]
          rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib]
          congr 1
          exact sum_antidiagonal_assoc (fun j k b ↦ D.μ j (ψ k x) (ψ b (K y))) icd.2
        rw [← map_sum, hsum_split, map_add, map_sum]
      rw [Finset.sum_congr rfl heq1, Finset.sum_add_distrib]
      have hd_part : (∑ icd ∈ Finset.antidiagonal N,
          ∑ cd ∈ Finset.antidiagonal icd.2,
            D.K_ser icd.1 (∑ jk ∈ Finset.antidiagonal cd.1,
              D.μ jk.1 (ψ jk.2 x) (defectOp D ψ cd.2 y))) =
          K ⁅x, obstructionOp D ψ N y⁆ := by
        rw [Finset.sum_eq_single (0, N)]
        · rw [Finset.sum_eq_single (0, N)]
          · simp only [sum_antidiagonal_zero, hΔo_N, hψ0, LinearMap.id_apply, D.μ_zero,
              D.K_zero, LeftLeibnizAlgebra.bracketBil_apply]
          · intro cd hcd hne
            rw [Finset.mem_antidiagonal] at hcd
            have hc2 : cd.2 < N := by
              have : cd.2 ≠ N := fun h ↦ hne (by ext <;> omega)
              omega
            simp only [hΔo_lt cd.2 hc2, map_zero, Finset.sum_const_zero]
          · intro hmem
            exact absurd (Finset.mem_antidiagonal.mpr (zero_add N)) hmem
        · intro icd hicd hne
          rw [Finset.mem_antidiagonal] at hicd
          refine Finset.sum_eq_zero fun cd hcd ↦ ?_
          rw [Finset.mem_antidiagonal] at hcd
          have hc2 : cd.2 < N := by
            have : icd.2 ≠ N := fun h ↦ hne (by ext <;> omega)
            omega
          simp only [hΔo_lt cd.2 hc2, map_zero, Finset.sum_const_zero]
        · intro hmem
          exact absurd (Finset.mem_antidiagonal.mpr (zero_add N)) hmem
      have heq2 : ∀ icd ∈ Finset.antidiagonal N,
          D.K_ser icd.1 (obstructionBracket D ψ icd.2 x (K y)) =
          D.K_ser icd.1 (defectBracket D ψ icd.2 x (K y)) +
            D.K_ser icd.1 (ψ icd.2 ⁅x, K y⁆) := by
        intro icd _
        have hdb : obstructionBracket D ψ icd.2 x (K y) =
            defectBracket D ψ icd.2 x (K y) + ψ icd.2 ⁅x, K y⁆ := by
          dsimp only [defectBracket]; abel
        rw [hdb, map_add]
      rw [hd_part, Finset.sum_congr rfl heq2, Finset.sum_add_distrib]
      have hb_part : (∑ icd ∈ Finset.antidiagonal N,
          D.K_ser icd.1 (defectBracket D ψ icd.2 x (K y))) =
          K (obstructionBracket D ψ N x (K y)) := by
        rw [Finset.sum_eq_single (0, N)]
        · simp only [hΔb_N, D.K_zero]
        · intro icd hicd hne
          rw [Finset.mem_antidiagonal] at hicd
          have hc2 : icd.2 < N := by
            have : icd.2 ≠ N := fun h ↦ hne (by ext <;> omega)
            omega
          simp only [hΔb_lt icd.2 hc2, map_zero]
        · intro hmem
          exact absurd (Finset.mem_antidiagonal.mpr (zero_add N)) hmem
      rw [hb_part]
      change K ⁅x, obstructionOp D ψ N y⁆ +
          (K (obstructionBracket D ψ N x (K y)) + obstructionOp D ψ N ⁅x, K y⁆) =
        K ⁅x, obstructionOp D ψ N y⁆ + K (obstructionBracket D ψ N x (K y)) +
          obstructionOp D ψ N ⁅x, K y⁆
      abel
    have htot := hcore_mrb
    rw [hLHS, hRHS1, hRHS2] at htot
    calc
      ⁅K x, obstructionOp D ψ N y⁆ - K ⁅x, obstructionOp D ψ N y⁆ +
          ⁅obstructionOp D ψ N x, K y⁆ - K ⁅obstructionOp D ψ N x, y⁆ -
          obstructionOp D ψ N (⁅K x, y⁆ + ⁅x, K y⁆) +
          (obstructionBracket D ψ N (K x) (K y) -
            K (obstructionBracket D ψ N (K x) y) -
            K (obstructionBracket D ψ N x (K y)) -
            wt • obstructionBracket D ψ N x y)
          = (⁅obstructionOp D ψ N x, K y⁆ + ⁅K x, obstructionOp D ψ N y⁆ +
              obstructionBracket D ψ N (K x) (K y)) -
            ((K ⁅obstructionOp D ψ N x, y⁆ + K (obstructionBracket D ψ N (K x) y) +
                obstructionOp D ψ N ⁅K x, y⁆) +
              (K ⁅x, obstructionOp D ψ N y⁆ + K (obstructionBracket D ψ N x (K y)) +
                obstructionOp D ψ N ⁅x, K y⁆) +
              wt • obstructionBracket D ψ N x y) := by
            simp only [map_add]
            abel
      _ = 0 := sub_eq_zero.mpr htot


end Rigidity

end Papers.arxiv_2211_09991
