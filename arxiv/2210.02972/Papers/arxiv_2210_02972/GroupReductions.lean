module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pablo Spiga, "An explicit upper bound on
   the number of subgroups of a finite group", arXiv:2210.02972,
   https://arxiv.org/abs/2210.02972, DOI: https://doi.org/10.1016/j.jpaa.2022.107312. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.GroupTheory.Sylow
public import Papers.arxiv_2210_02972.GaussianSumBounds

import PaperLib.GroupTheory.PGroup.SubgroupCount
import Mathlib.GroupTheory.Transfer
import Mathlib.Tactic.Positivity

/-!
# Sylow-Tuple and Burnside Normal Complement Subgroup Reductions

This module formalizes the group-theoretic upper bounds on the number of subgroups of a finite
group from Section 2, Remark 3.1, and Section 4 of Pablo Spiga, *An explicit upper bound on the
number of subgroups of a finite group* (`arXiv:2210.02972`):

1. **Subgroup counts for finite $p$-groups**: combining the Hall–Shalev Gaussian $q$-binomial sum
   bound with Spiga's auxiliary upper bound $S(p, a)$ (`subgroupBoundS`) shows that any finite
   group $P$ of order $p^a$ has at most $S(p, a)$ subgroups (`natCard_subgroup_le_subgroupBoundS`),
   so groups of prime order $p$ have at most $1$ non-trivial subgroup
   (`natCard_subgroup_ne_bot_le_one`) and groups of order $9$ have at most $5$ non-trivial
   subgroups (`natCard_subgroup_ne_bot_le_five`).
2. **Sylow-tuple subgroup bounds**: every $p$-subgroup of a finite group $R$ lies in a Sylow
   $p$-subgroup, bounding the $p$-subgroups of $R$ by $[R : N_R(P)] \cdot |\mathrm{Sub}(P)|$
   (`natCard_isPGroup_subgroup_le_normalizer_index_mul`); mapping each subgroup $H \le R$ to a
   choice of Sylow $p$-subgroups across the prime divisors of $|R|$ injects $\mathrm{Sub}(R)$ into
   the product of $p$-subgroup sets (`natCard_subgroup_le_prod_isPGroup`), yielding both the
   baseline product bound $|\mathrm{Sub}(R)| \le |R|^{-1} \prod_{p \mid |R|} |R| S(p, a_p)$
   (`natCard_subgroup_le_inv_mul_prod_subgroupBoundS`) and the refined bound halving factors at
   primes where Sylow $p$-subgroups are not self-normalizing (`natCard_subgroup_le_improved_prod`,
   supported by Sylow conjugacy transport `lt_normalizer_of_exists_sylow_lt_normalizer`).
3. **Burnside normal $p$-complement subgroup counting**: when a Sylow $p$-subgroup $P \le R$
   satisfies $N_R(P) \le C_R(P)$ (which holds whenever $N_R(P) \le P$ and $|P| \in \{p, p^2\}$,
   proved in `normalizer_le_centralizer_of_normalizer_le_self_of_prime` and
   `normalizer_le_centralizer_of_normalizer_le_self_of_prime_sq`), Burnside's transfer kernel
   $N = \ker(\mathrm{transferSylow})$ is a normal $p$-complement in $R$ and every subgroup
   $H \not\le N$ splits as $(H \cap N) \vee n Q_0 n^{-1}$ for $n \in N$ and $1 \ne Q_0 \le P$,
   yielding $|\mathrm{Sub}(R)| \le |\mathrm{Sub}(N)| (1 + |\{Q \le P \mid Q \ne 1\}| \cdot |N|)$
   (`exists_normal_complement_natCard_subgroup_le`) together with specialized prime-order and
   order-$9$ corollaries (`exists_normal_complement_natCard_subgroup_le_of_prime`,
   `exists_normal_complement_natCard_subgroup_le_of_card_eq_nine`).

## Main declarations

- `Papers.arxiv_2210_02972.natCard_subgroup_le_subgroupBoundS`: $|\mathrm{Sub}(P)| \le S(p, a)$
  for $|P| = p^a$.
- `Papers.arxiv_2210_02972.natCard_subgroup_ne_bot_le_one`:
  $|\{Q \le P \mid Q \ne \bot\}| \le 1$ for $|P| = p$.
- `Papers.arxiv_2210_02972.natCard_subgroup_ne_bot_le_five`:
  $|\{Q \le P \mid Q \ne \bot\}| \le 5$ for $|P| = 9$.
- `Papers.arxiv_2210_02972.lt_normalizer_of_exists_sylow_lt_normalizer`: Sylow conjugacy
  transport of strict normalizer containment $P < N_R(P)$ to every subgroup $Q \le R$ of order
  $p^{v_p(|R|)}$.
- `Papers.arxiv_2210_02972.normalizer_le_centralizer_of_normalizer_le_self_of_prime`,
  `Papers.arxiv_2210_02972.normalizer_le_centralizer_of_normalizer_le_self_of_prime_sq`:
  $N_R(P) \le P$ implies $N_R(P) \le C_R(P)$ when $|P| = p$ or $|P| = p^2$.
- `Papers.arxiv_2210_02972.natCard_isPGroup_subgroup_le_normalizer_index_mul`: upper bound on
  $p$-subgroups of $R$ by $[R : N_R(P)] \cdot |\mathrm{Sub}(P)|$.
- `Papers.arxiv_2210_02972.natCard_subgroup_le_prod_isPGroup`: Sylow-tuple product bound
  $|\mathrm{Sub}(R)| \le \prod_{p \mid |R|} |\{Q \le R \mid \mathrm{IsPGroup}\ p\ Q\}|$.
- `Papers.arxiv_2210_02972.natCard_subgroup_le_improved_prod`: refined product bound halving
  factors over a subset $J$ of prime divisors whose Sylow subgroups strictly grow under taking
  normalizers.
- `Papers.arxiv_2210_02972.natCard_subgroup_le_inv_mul_prod_subgroupBoundS`: baseline Sylow
  product bound
  $|\mathrm{Sub}(R)| \le |R|^{-1} \prod_{p \in |R|.\mathrm{primeFactors}} |R| S(p, v_p(|R|))$.
- `Papers.arxiv_2210_02972.exists_normal_complement_natCard_subgroup_le`,
  `Papers.arxiv_2210_02972.exists_normal_complement_natCard_subgroup_le_of_prime`,
  `Papers.arxiv_2210_02972.exists_normal_complement_natCard_subgroup_le_of_card_eq_nine`:
  Burnside normal $p$-complement subgroup counting bounds in general, for $|P| = p$, and for
  $p = 3$, $|P| = 9$.

## Source correspondence

- `main.tex`:
  - Remark 3.1 (`\label{remark1}`, lines 143–173) and Section 4 (line 337):
    `natCard_subgroup_le_subgroupBoundS`, `natCard_subgroup_ne_bot_le_one`,
    `natCard_subgroup_ne_bot_le_five`.
  - Section 2 (`\label{group}`, lines 95–112, equation `\eqref{eq:AA}`):
    `natCard_isPGroup_subgroup_le_normalizer_index_mul`, `natCard_subgroup_le_prod_isPGroup`,
    `natCard_subgroup_le_inv_mul_prod_subgroupBoundS`.
  - Section 4 (`\label{final}`, lines 342–354, equation `\eqref{improved}`, and line 388):
    `lt_normalizer_of_exists_sylow_lt_normalizer`, `natCard_subgroup_le_improved_prod`.
  - Section 4 (`\label{final}`, lines 313–338 and 391–395):
    `normalizer_le_centralizer_of_normalizer_le_self_of_prime`,
    `normalizer_le_centralizer_of_normalizer_le_self_of_prime_sq`,
    `exists_normal_complement_natCard_subgroup_le`,
    `exists_normal_complement_natCard_subgroup_le_of_prime`,
    `exists_normal_complement_natCard_subgroup_le_of_card_eq_nine`.

## Formalization Notes

- In Remark 3.1 (`main.tex` line 146), the displayed bound prints $C(p) p^{a(n-k)}$ with an
  unbound variable $n$ in place of $C(p) p^{k(a-k)}$ (used correctly on lines 162 and 167); in
  addition, equation `\eqref{variousS}` (line 139) prints $c(p) p^{a^2 / 2}$ for $a \ge 6$, already
  repaired to $c(p) p^{a^2 / 4}$ in `subgroupBoundS`.
- In Section 4 (`main.tex` lines 313 and 391), `$R_i$ contains a normal subgroup $N$` is a
  typographical slip for `$R$`, and `order relatively prime to $N$` on line 391 is a typographical
  slip for `order relatively prime to $3$`.
-/

public section

open scoped Pointwise

namespace Papers.arxiv_2210_02972

section Helpers

private lemma natCard_subgroup_ne_bot_add_one {G : Type*} [Group G] [Finite G] :
    Nat.card {Q : Subgroup G // Q ≠ ⊥} + 1 = Nat.card (Subgroup G) := by
  have : Finite (Subgroup G) := Finite.of_injective SetLike.coe SetLike.coe_injective
  classical
  have hsplit : Nat.card (Subgroup G) =
      Nat.card {Q : Subgroup G // Q ≠ ⊥} + Nat.card {Q : Subgroup G // ¬ Q ≠ ⊥} := by
    rw [← Nat.card_sum]
    exact (Nat.card_congr (Equiv.sumCompl (fun Q : Subgroup G ↦ Q ≠ ⊥))).symm
  have : Unique {Q : Subgroup G // ¬ Q ≠ ⊥} :=
    { default := ⟨⊥, fun h ↦ h rfl⟩
      uniq := fun Q ↦ Subtype.ext (not_not.mp Q.2) }
  have h1 : Nat.card {Q : Subgroup G // ¬ Q ≠ ⊥} = 1 := Nat.card_unique
  rw [hsplit, h1]

end Helpers

/-- For any prime $p$ and any finite group $P$ of order $|P| = p^a$, the number of subgroups of
$P$ is bounded above by Spiga's auxiliary function `subgroupBoundS p a`. -/
theorem natCard_subgroup_le_subgroupBoundS {p a : ℕ} (hp : p.Prime)
    {P : Type*} [Group P] [Finite P] (hP : Nat.card P = p ^ a) :
    (Nat.card (Subgroup P) : ℝ) ≤ subgroupBoundS p a := by
  calc (Nat.card (Subgroup P) : ℝ)
      ≤ ((∑ k ∈ Finset.range (a + 1), qBinom p a k : ℕ) : ℝ) := by
        exact_mod_cast IsPGroup.natCard_subgroup_le_sum_qBinom hp hP
    _ ≤ subgroupBoundS p a := sum_qBinom_le_subgroupBoundS hp.two_le a

/-- A finite group $P$ of prime order $p$ has at most $1$ non-trivial subgroup. -/
theorem natCard_subgroup_ne_bot_le_one {p : ℕ} (hp : p.Prime)
    {P : Type*} [Group P] [Finite P] (hP : Nat.card P = p) :
    Nat.card {Q : Subgroup P // Q ≠ ⊥} ≤ 1 := by
  have hP1 : Nat.card P = p ^ 1 := by rw [pow_one, hP]
  have hle : (Nat.card (Subgroup P) : ℝ) ≤ 2 := by
    simpa only [subgroupBoundS_one] using natCard_subgroup_le_subgroupBoundS hp hP1
  have hnat : Nat.card (Subgroup P) ≤ 2 := by exact_mod_cast hle
  have hadd := natCard_subgroup_ne_bot_add_one (G := P)
  omega

/-- A finite group $P$ of order $9$ has at most $5$ non-trivial subgroups. -/
theorem natCard_subgroup_ne_bot_le_five
    {P : Type*} [Group P] [Finite P] (hP : Nat.card P = 9) :
    Nat.card {Q : Subgroup P // Q ≠ ⊥} ≤ 5 := by
  have hP2 : Nat.card P = 3 ^ 2 := by omega
  have hle : (Nat.card (Subgroup P) : ℝ) ≤ ((3 : ℕ) : ℝ) + 3 := by
    simpa only [subgroupBoundS_two] using
      natCard_subgroup_le_subgroupBoundS (by decide : Nat.Prime 3) hP2
  have hnat : Nat.card (Subgroup P) ≤ 6 := by
    norm_num at hle
    exact_mod_cast hle
  have hadd := natCard_subgroup_ne_bot_add_one (G := P)
  omega

/-- If some Sylow $p$-subgroup of a finite group $R$ is strictly contained in its normalizer, then
every subgroup $Q \le R$ of order $p^{v_p(|R|)}$ is strictly contained in its normalizer. -/
theorem lt_normalizer_of_exists_sylow_lt_normalizer {p : ℕ} [Fact p.Prime]
    {R : Type*} [Group R] [Finite R]
    (hex : ∃ P : Sylow p R, (P : Subgroup R) < Subgroup.normalizer (P : Set R))
    {Q : Subgroup R} (hQ : Nat.card Q = p ^ ((Nat.card R).factorization p)) :
    Q < Subgroup.normalizer (Q : Set R) := by
  obtain ⟨P, hP⟩ := hex
  let P' : Sylow p R := Sylow.ofCard Q hQ
  have : Finite (Sylow p R) := P.finite_of_finiteIndex
  have hidx : (Subgroup.normalizer (Q : Set R)).index =
      (Subgroup.normalizer (P : Set R)).index := by
    change (Subgroup.normalizer (P' : Set R)).index = (Subgroup.normalizer (P : Set R)).index
    rw [← P'.card_eq_index_normalizer, ← P.card_eq_index_normalizer]
  have hmulQ := (Subgroup.normalizer (Q : Set R)).card_mul_index
  have hmulP := (Subgroup.normalizer (P : Set R)).card_mul_index
  rw [hidx] at hmulQ
  have hidx_pos : 0 < (Subgroup.normalizer (P : Set R)).index := Subgroup.index_pos
  have hN_card : Nat.card (Subgroup.normalizer (Q : Set R)) =
      Nat.card (Subgroup.normalizer (P : Set R)) :=
    Nat.eq_of_mul_eq_mul_right hidx_pos (hmulQ.trans hmulP.symm)
  have hlt_card : Nat.card Q < Nat.card (Subgroup.normalizer (Q : Set R)) := by
    rw [hQ, ← P.card_eq_multiplicity, hN_card]
    exact Subgroup.card_lt_of_lt hP
  refine lt_of_le_of_ne Subgroup.le_normalizer fun heq ↦ ?_
  exact hlt_card.ne (congrArg (fun H : Subgroup R ↦ Nat.card H) heq)

/-- If a Sylow $p$-subgroup $P$ of prime order $p$ satisfies $N_R(P) \le P$, then $P$ is cyclic and
hence $N_R(P) \le C_R(P)$. -/
theorem normalizer_le_centralizer_of_normalizer_le_self_of_prime {p : ℕ} [Fact p.Prime]
    {R : Type*} [Group R] (P : Sylow p R) (hcard : Nat.card P = p)
    (hnorm : Subgroup.normalizer (P : Set R) ≤ (P : Subgroup R)) :
    Subgroup.normalizer (P : Set R) ≤ Subgroup.centralizer (P : Set R) := by
  have hcyc : IsCyclic P := isCyclic_of_prime_card hcard
  have : IsMulCommutative (P : Subgroup R) := hcyc.isMulCommutative
  exact hnorm.trans (P : Subgroup R).le_centralizer

/-- If a Sylow $p$-subgroup $P$ of order $p^2$ satisfies $N_R(P) \le P$, then $P$ is commutative
and hence $N_R(P) \le C_R(P)$. -/
theorem normalizer_le_centralizer_of_normalizer_le_self_of_prime_sq {p : ℕ} [Fact p.Prime]
    {R : Type*} [Group R] (P : Sylow p R) (hcard : Nat.card P = p ^ 2)
    (hnorm : Subgroup.normalizer (P : Set R) ≤ (P : Subgroup R)) :
    Subgroup.normalizer (P : Set R) ≤ Subgroup.centralizer (P : Set R) := by
  have : IsMulCommutative (P : Subgroup R) :=
    IsPGroup.isMulCommutative_of_card_eq_prime_sq hcard
  exact hnorm.trans (P : Subgroup R).le_centralizer

/-- In a finite group $R$, the number of $p$-subgroups is at most the index $[R : N_R(P)]$ of the
normalizer of a Sylow $p$-subgroup $P$ times the number of subgroups of $P$. -/
theorem natCard_isPGroup_subgroup_le_normalizer_index_mul {p : ℕ} [Fact p.Prime]
    {R : Type*} [Group R] [Finite R] (P : Sylow p R) :
    Nat.card {Q : Subgroup R // IsPGroup p Q} ≤
      (Subgroup.normalizer (P : Set R)).index * Nat.card (Subgroup P) := by
  have : Finite (Subgroup R) := Finite.of_injective SetLike.coe SetLike.coe_injective
  have : Finite (Sylow p R) := P.finite_of_finiteIndex
  have : ∀ P' : Sylow p R, Finite (Subgroup P') := fun _ ↦
    Finite.of_injective SetLike.coe SetLike.coe_injective
  let cover : (Σ P' : Sylow p R, Subgroup P') → {Q : Subgroup R // IsPGroup p Q} :=
    fun ⟨P', Q'⟩ ↦
      ⟨Q'.map (P' : Subgroup R).subtype, P'.isPGroup.to_le (Subgroup.map_subtype_le Q')⟩
  have hsurj : Function.Surjective cover := fun ⟨Q, hQ⟩ ↦ by
    obtain ⟨P', hQP'⟩ := hQ.exists_le_sylow
    exact ⟨⟨P', Q.subgroupOf (P' : Subgroup R)⟩,
      Subtype.ext (Subgroup.map_subgroupOf_eq_of_le hQP')⟩
  let eProd : (Σ P' : Sylow p R, Subgroup P') ≃ Sylow p R × Subgroup P :=
    { toFun := fun ⟨P', Q'⟩ ↦ (P', (P.equiv P').mapSubgroup.symm Q')
      invFun := fun ⟨P', Q₀⟩ ↦ ⟨P', (P.equiv P').mapSubgroup Q₀⟩
      left_inv := fun ⟨P', Q'⟩ ↦
        Sigma.ext rfl (heq_of_eq ((P.equiv P').mapSubgroup.apply_symm_apply Q'))
      right_inv := fun ⟨P', Q₀⟩ ↦
        Prod.ext rfl ((P.equiv P').mapSubgroup.symm_apply_apply Q₀) }
  calc Nat.card {Q : Subgroup R // IsPGroup p Q}
      ≤ Nat.card (Σ P' : Sylow p R, Subgroup P') := Nat.card_le_card_of_surjective cover hsurj
    _ = Nat.card (Sylow p R × Subgroup P) := Nat.card_congr eProd
    _ = Nat.card (Sylow p R) * Nat.card (Subgroup P) := Nat.card_prod _ _
    _ = (Subgroup.normalizer (P : Set R)).index * Nat.card (Subgroup P) := by
        rw [P.card_eq_index_normalizer]

/-- Every subgroup $H$ of a finite group $R$ is uniquely determined by a choice of Sylow
$p$-subgroup of $H$ for each prime factor $p$ of $|R|$, so $|\mathrm{Sub}(R)|$ is bounded above by
the product over $p \in |R|.\mathrm{primeFactors}$ of the number of $p$-subgroups of $R$. -/
theorem natCard_subgroup_le_prod_isPGroup {R : Type*} [Group R] [Finite R] :
    Nat.card (Subgroup R) ≤
      ∏ p ∈ (Nat.card R).primeFactors, Nat.card {Q : Subgroup R // IsPGroup p Q} := by
  have : Finite (Subgroup R) := Finite.of_injective SetLike.coe SetLike.coe_injective
  let ps := (Nat.card R).primeFactors
  let sylowChoice (H : Subgroup R) (p : ps) : Sylow p.1 H := default
  let tuple : Subgroup R → ∀ p : ps, {Q : Subgroup R // IsPGroup p.1 Q} :=
    fun H p ↦ ⟨(sylowChoice H p : Subgroup H).map H.subtype,
      (sylowChoice H p).isPGroup.map H.subtype⟩
  have hsup_eq : ∀ H : Subgroup R, (⨆ p : ps, (tuple H p).1) = H := fun H ↦ by
    let M : Subgroup R := ⨆ p : ps, (tuple H p).1
    have hMH : M ≤ H := iSup_le fun p ↦ Subgroup.map_subtype_le _
    have hdvd : Nat.card H ∣ Nat.card M := by
      refine (Nat.dvd_iff_prime_pow_dvd_dvd (Nat.card M) (Nat.card H)).mpr fun q k hq hqk ↦ ?_
      rcases eq_or_ne k 0 with rfl | hk0
      · simp
      · have hq_dvd_H : q ∣ Nat.card H := (dvd_pow_self q hk0).trans hqk
        have hq_mem : q ∈ ps := Nat.mem_primeFactors.mpr
          ⟨hq, hq_dvd_H.trans H.card_subgroup_dvd_card, Nat.card_pos.ne'⟩
        have : Fact q.Prime := ⟨hq⟩
        let p : ps := ⟨q, hq_mem⟩
        have hqk_S : q ^ k ∣ Nat.card (sylowChoice H p) :=
          (sylowChoice H p).pow_dvd_card_of_pow_dvd_card hqk
        have hcard_map : Nat.card (tuple H p).1 = Nat.card (sylowChoice H p) :=
          Subgroup.card_map_of_injective H.subtype_injective
        exact (hcard_map ▸ hqk_S).trans
          (Subgroup.card_dvd_of_le (le_iSup (fun i : ps ↦ (tuple H i).1) p))
    exact Subgroup.eq_of_le_of_card_ge hMH (Nat.le_of_dvd Nat.card_pos hdvd)
  have hinj : Function.Injective tuple := fun H₁ H₂ h ↦ by
    rw [← hsup_eq H₁, ← hsup_eq H₂, h]
  calc Nat.card (Subgroup R)
      ≤ Nat.card (∀ p : ps, {Q : Subgroup R // IsPGroup p.1 Q}) :=
        Nat.card_le_card_of_injective tuple hinj
    _ = ∏ p : ps, Nat.card {Q : Subgroup R // IsPGroup p.1 Q} := Nat.card_pi
    _ = ∏ p ∈ ps, Nat.card {Q : Subgroup R // IsPGroup p Q} :=
        Finset.prod_coe_sort ps (fun p ↦ Nat.card {Q : Subgroup R // IsPGroup p Q})

/-- Refined Sylow-tuple upper bound on $|\mathrm{Sub}(R)|$: for any subset $J$ of prime divisors of
$|R|$ such that every subgroup $P \le R$ of order $p^{v_p(|R|)}$ ($p \in J$) is strictly contained
in its normalizer, the normalizer index at each $p \in J$ is at most $|R| / (2 p^{v_p(|R|)})$,
halving the corresponding factors in the Sylow product bound. -/
theorem natCard_subgroup_le_improved_prod {R : Type*} [Group R] [Finite R] {J : Finset ℕ}
    (hJ : J ⊆ (Nat.card R).primeFactors)
    (hnorm : ∀ p ∈ J, ∀ P : Subgroup R,
      Nat.card P = p ^ ((Nat.card R).factorization p) →
        P < Subgroup.normalizer (P : Set R)) :
    (Nat.card (Subgroup R) : ℝ) ≤
      (Nat.card R : ℝ)⁻¹ *
        (∏ p ∈ (Nat.card R).primeFactors \ J,
          ((Nat.card R : ℝ) * subgroupBoundS p ((Nat.card R).factorization p))) *
        (∏ p ∈ J,
          (((Nat.card R : ℝ) / 2) * subgroupBoundS p ((Nat.card R).factorization p))) := by
  let ps := (Nat.card R).primeFactors
  have hr_pos : 0 < Nat.card R := Nat.card_pos
  have hr_real_pos : (0 : ℝ) < (Nat.card R : ℝ) := Nat.cast_pos.mpr hr_pos
  have hpg_le : ∀ {p : ℕ} [Fact p.Prime] (hp : p.Prime) (P : Sylow p R),
      (Nat.card {Q : Subgroup R // IsPGroup p Q} : ℝ) ≤
        ((Subgroup.normalizer (P : Set R)).index : ℝ) *
          subgroupBoundS p ((Nat.card R).factorization p) := by
    intro p _ hp P
    calc (Nat.card {Q : Subgroup R // IsPGroup p Q} : ℝ)
        ≤ (((Subgroup.normalizer (P : Set R)).index * Nat.card (Subgroup P) : ℕ) : ℝ) := by
          exact_mod_cast natCard_isPGroup_subgroup_le_normalizer_index_mul P
      _ = ((Subgroup.normalizer (P : Set R)).index : ℝ) * (Nat.card (Subgroup P) : ℝ) := by
          push_cast; rfl
      _ ≤ ((Subgroup.normalizer (P : Set R)).index : ℝ) *
            subgroupBoundS p ((Nat.card R).factorization p) :=
          mul_le_mul_of_nonneg_left
            (natCard_subgroup_le_subgroupBoundS hp P.card_eq_multiplicity)
            (Nat.cast_nonneg _)
  have hfactor_out : ∀ p ∈ ps \ J,
      ((p ^ ((Nat.card R).factorization p) : ℕ) : ℝ) *
          (Nat.card {Q : Subgroup R // IsPGroup p Q} : ℝ) ≤
        (Nat.card R : ℝ) * subgroupBoundS p ((Nat.card R).factorization p) := by
    intro p hp_sdiff
    have hp : p.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp hp_sdiff).1
    have : Fact p.Prime := ⟨hp⟩
    let P : Sylow p R := default
    have hidx_mul :
        p ^ ((Nat.card R).factorization p) * (Subgroup.normalizer (P : Set R)).index ≤
          Nat.card R := by
      rw [← P.card_eq_multiplicity, ← (Subgroup.normalizer (P : Set R)).card_mul_index]
      exact Nat.mul_le_mul_right _ (Subgroup.card_le_of_le Subgroup.le_normalizer)
    have hS_nonneg : 0 ≤ subgroupBoundS p ((Nat.card R).factorization p) :=
      (subgroupBoundS_pos hp.two_le _).le
    calc ((p ^ ((Nat.card R).factorization p) : ℕ) : ℝ) *
            (Nat.card {Q : Subgroup R // IsPGroup p Q} : ℝ)
        ≤ ((p ^ ((Nat.card R).factorization p) : ℕ) : ℝ) *
            (((Subgroup.normalizer (P : Set R)).index : ℝ) *
              subgroupBoundS p ((Nat.card R).factorization p)) :=
          mul_le_mul_of_nonneg_left (hpg_le hp P) (Nat.cast_nonneg _)
      _ = (((p ^ ((Nat.card R).factorization p) *
            (Subgroup.normalizer (P : Set R)).index : ℕ) : ℝ)) *
            subgroupBoundS p ((Nat.card R).factorization p) := by
          push_cast; ring
      _ ≤ (Nat.card R : ℝ) * subgroupBoundS p ((Nat.card R).factorization p) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hidx_mul) hS_nonneg
  have hfactor_in : ∀ p ∈ J,
      ((p ^ ((Nat.card R).factorization p) : ℕ) : ℝ) *
          (Nat.card {Q : Subgroup R // IsPGroup p Q} : ℝ) ≤
        ((Nat.card R : ℝ) / 2) * subgroupBoundS p ((Nat.card R).factorization p) := by
    intro p hpJ
    have hp : p.Prime := Nat.prime_of_mem_primeFactors (hJ hpJ)
    have : Fact p.Prime := ⟨hp⟩
    let P : Sylow p R := default
    have hP_card : Nat.card P = p ^ ((Nat.card R).factorization p) := P.card_eq_multiplicity
    have hlt : (P : Subgroup R) < Subgroup.normalizer (P : Set R) := hnorm p hpJ P hP_card
    obtain ⟨k, hk⟩ : Nat.card P ∣ Nat.card (Subgroup.normalizer (P : Set R)) :=
      Subgroup.card_dvd_of_le (Subgroup.le_normalizer (H := (P : Subgroup R)))
    have hlt_card : Nat.card P < Nat.card (Subgroup.normalizer (P : Set R)) :=
      Subgroup.card_lt_of_lt hlt
    have hP_pos : 0 < Nat.card P := Nat.card_pos
    have hk2 : 2 ≤ k := by nlinarith
    have hidx_mul :
        2 * p ^ ((Nat.card R).factorization p) * (Subgroup.normalizer (P : Set R)).index ≤
          Nat.card R := by
      have hcard_le :
          2 * p ^ ((Nat.card R).factorization p) ≤ Nat.card (Subgroup.normalizer (P : Set R)) := by
        rw [hk, hP_card, mul_comm 2]
        exact Nat.mul_le_mul_left _ hk2
      calc 2 * p ^ ((Nat.card R).factorization p) * (Subgroup.normalizer (P : Set R)).index
          ≤ Nat.card (Subgroup.normalizer (P : Set R)) *
              (Subgroup.normalizer (P : Set R)).index := Nat.mul_le_mul_right _ hcard_le
        _ = Nat.card R := (Subgroup.normalizer (P : Set R)).card_mul_index
    have hS_nonneg : 0 ≤ subgroupBoundS p ((Nat.card R).factorization p) :=
      (subgroupBoundS_pos hp.two_le _).le
    have hidx_real : ((p ^ ((Nat.card R).factorization p) : ℕ) : ℝ) *
        ((Subgroup.normalizer (P : Set R)).index : ℝ) ≤ (Nat.card R : ℝ) / 2 := by
      have hcast : (2 : ℝ) * ((p ^ ((Nat.card R).factorization p) : ℕ) : ℝ) *
          ((Subgroup.normalizer (P : Set R)).index : ℝ) ≤ (Nat.card R : ℝ) := by
        exact_mod_cast hidx_mul
      linarith
    calc ((p ^ ((Nat.card R).factorization p) : ℕ) : ℝ) *
            (Nat.card {Q : Subgroup R // IsPGroup p Q} : ℝ)
        ≤ ((p ^ ((Nat.card R).factorization p) : ℕ) : ℝ) *
            (((Subgroup.normalizer (P : Set R)).index : ℝ) *
              subgroupBoundS p ((Nat.card R).factorization p)) :=
          mul_le_mul_of_nonneg_left (hpg_le hp P) (Nat.cast_nonneg _)
      _ = (((p ^ ((Nat.card R).factorization p) : ℕ) : ℝ) *
            ((Subgroup.normalizer (P : Set R)).index : ℝ)) *
            subgroupBoundS p ((Nat.card R).factorization p) := by ring
      _ ≤ ((Nat.card R : ℝ) / 2) * subgroupBoundS p ((Nat.card R).factorization p) :=
          mul_le_mul_of_nonneg_right hidx_real hS_nonneg
  have hprod_r : ∏ p ∈ ps, ((p ^ ((Nat.card R).factorization p) : ℕ) : ℝ) = (Nat.card R : ℝ) := by
    rw [← Nat.cast_prod]
    exact congrArg Nat.cast (Nat.prod_primeFactors_pow_factorization hr_pos.ne').symm
  have hprod_bound : (Nat.card R : ℝ) * (Nat.card (Subgroup R) : ℝ) ≤
      (∏ p ∈ ps \ J,
          ((Nat.card R : ℝ) * subgroupBoundS p ((Nat.card R).factorization p))) *
        (∏ p ∈ J,
          (((Nat.card R : ℝ) / 2) * subgroupBoundS p ((Nat.card R).factorization p))) := by
    calc (Nat.card R : ℝ) * (Nat.card (Subgroup R) : ℝ)
        ≤ (Nat.card R : ℝ) *
            ((∏ p ∈ ps, Nat.card {Q : Subgroup R // IsPGroup p Q} : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_left (by exact_mod_cast natCard_subgroup_le_prod_isPGroup)
            hr_real_pos.le
      _ = (∏ p ∈ ps, ((p ^ ((Nat.card R).factorization p) : ℕ) : ℝ)) *
            (∏ p ∈ ps, (Nat.card {Q : Subgroup R // IsPGroup p Q} : ℝ)) := by
          rw [hprod_r, Nat.cast_prod]
      _ = ∏ p ∈ ps, (((p ^ ((Nat.card R).factorization p) : ℕ) : ℝ) *
            (Nat.card {Q : Subgroup R // IsPGroup p Q} : ℝ)) := Finset.prod_mul_distrib.symm
      _ = (∏ p ∈ ps \ J, (((p ^ ((Nat.card R).factorization p) : ℕ) : ℝ) *
              (Nat.card {Q : Subgroup R // IsPGroup p Q} : ℝ))) *
            (∏ p ∈ J, (((p ^ ((Nat.card R).factorization p) : ℕ) : ℝ) *
              (Nat.card {Q : Subgroup R // IsPGroup p Q} : ℝ))) := by
          rw [← Finset.prod_union Finset.sdiff_disjoint, Finset.sdiff_union_of_subset hJ]
      _ ≤ (∏ p ∈ ps \ J,
              ((Nat.card R : ℝ) * subgroupBoundS p ((Nat.card R).factorization p))) *
            (∏ p ∈ J,
              (((Nat.card R : ℝ) / 2) *
                subgroupBoundS p ((Nat.card R).factorization p))) := by
          refine mul_le_mul
            (Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) hfactor_out)
            (Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) hfactor_in)
            (Finset.prod_nonneg fun _ _ ↦ by positivity)
            (Finset.prod_nonneg fun p hp_sdiff ↦ ?_)
          have hp : p.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp hp_sdiff).1
          exact mul_nonneg hr_real_pos.le (subgroupBoundS_pos hp.two_le _).le
  calc (Nat.card (Subgroup R) : ℝ)
      = (Nat.card R : ℝ)⁻¹ * ((Nat.card R : ℝ) * (Nat.card (Subgroup R) : ℝ)) := by
        rw [← mul_assoc, inv_mul_cancel₀ hr_real_pos.ne', one_mul]
    _ ≤ (Nat.card R : ℝ)⁻¹ *
          ((∏ p ∈ ps \ J,
              ((Nat.card R : ℝ) * subgroupBoundS p ((Nat.card R).factorization p))) *
            (∏ p ∈ J,
              (((Nat.card R : ℝ) / 2) *
                subgroupBoundS p ((Nat.card R).factorization p)))) :=
        mul_le_mul_of_nonneg_left hprod_bound (inv_pos.mpr hr_real_pos).le
    _ = (Nat.card R : ℝ)⁻¹ *
          (∏ p ∈ ps \ J,
            ((Nat.card R : ℝ) * subgroupBoundS p ((Nat.card R).factorization p))) *
          (∏ p ∈ J,
            (((Nat.card R : ℝ) / 2) * subgroupBoundS p ((Nat.card R).factorization p))) :=
        (mul_assoc _ _ _).symm

/-- Baseline Sylow-tuple upper bound on $|\mathrm{Sub}(R)|$: for every finite group $R$,
$|\mathrm{Sub}(R)| \le |R|^{-1} \prod_{p \in |R|.\mathrm{primeFactors}} |R| S(p, v_p(|R|))$. -/
theorem natCard_subgroup_le_inv_mul_prod_subgroupBoundS {R : Type*} [Group R] [Finite R] :
    (Nat.card (Subgroup R) : ℝ) ≤
      (Nat.card R : ℝ)⁻¹ *
        ∏ p ∈ (Nat.card R).primeFactors,
          ((Nat.card R : ℝ) * subgroupBoundS p ((Nat.card R).factorization p)) := by
  simpa only [Finset.sdiff_empty, Finset.prod_empty, mul_one] using
    natCard_subgroup_le_improved_prod (R := R) (Finset.empty_subset _) (by simp)

/-- **Burnside normal $p$-complement subgroup counting bound**: if $P$ is a Sylow $p$-subgroup of a
finite group $R$ satisfying $N_R(P) \le C_R(P)$, then there exists a normal complement
$N \trianglelefteq R$ of $P$ such that $|N| \cdot |P| = |R|$, $\gcd(|N|, |P|) = 1$, $p \nmid |N|$,
and $|\mathrm{Sub}(R)| \le |\mathrm{Sub}(N)| (1 + |\{Q \le P \mid Q \ne \bot\}| \cdot |N|)$. -/
theorem exists_normal_complement_natCard_subgroup_le {p : ℕ} [Fact p.Prime]
    {R : Type*} [Group R] [Finite R] (P : Sylow p R)
    (hP : Subgroup.normalizer (P : Set R) ≤ Subgroup.centralizer (P : Set R)) :
    ∃ N : Subgroup R, N.Normal ∧
      Nat.card N * Nat.card P = Nat.card R ∧
      (Nat.card N).Coprime (Nat.card P) ∧
      ¬ p ∣ Nat.card N ∧
      Nat.card (Subgroup R) ≤
        Nat.card (Subgroup N) * (1 + Nat.card {Q : Subgroup P // Q ≠ ⊥} * Nat.card N) := by
  have hp : p.Prime := Fact.out
  have : Finite (Sylow p R) := P.finite_of_finiteIndex
  let N : Subgroup R := (MonoidHom.transferSylow P hP).ker
  have hN_norm : N.Normal := inferInstance
  have hcomp : N.IsComplement' (P : Subgroup R) := MonoidHom.ker_transferSylow_isComplement' P hP
  have hmul_card : Nat.card N * Nat.card P = Nat.card R := hcomp.card_mul_card
  have hnot_dvd : ¬ p ∣ Nat.card N := MonoidHom.not_dvd_card_ker_transferSylow P hP
  have hcop : (Nat.card N).Coprime (Nat.card P) := by
    obtain ⟨a, ha⟩ := P.isPGroup.exists_card_eq
    rw [ha]
    exact hp.coprime_pow_of_not_dvd hnot_dvd
  refine ⟨N, hN_norm, hmul_card, hcop, hnot_dvd, ?_⟩
  have : Finite (Subgroup R) := Finite.of_injective SetLike.coe SetLike.coe_injective
  have : Finite (Subgroup N) := Finite.of_injective SetLike.coe SetLike.coe_injective
  have : Finite (Subgroup P) := Finite.of_injective SetLike.coe SetLike.coe_injective
  classical
  have hsplit : Nat.card (Subgroup R) =
      Nat.card {H : Subgroup R // H ≤ N} + Nat.card {H : Subgroup R // ¬ H ≤ N} := by
    rw [← Nat.card_sum]
    exact (Nat.card_congr (Equiv.sumCompl (fun H : Subgroup R ↦ H ≤ N))).symm
  have hle_N : Nat.card {H : Subgroup R // H ≤ N} ≤ Nat.card (Subgroup N) := by
    let toSubN : {H : Subgroup R // H ≤ N} → Subgroup N := fun H ↦ H.1.subgroupOf N
    have hinj : Function.Injective toSubN := fun H₁ H₂ h ↦ Subtype.ext <| by
      change H₁.1.subgroupOf N = H₂.1.subgroupOf N at h
      rw [← Subgroup.map_subgroupOf_eq_of_le H₁.2, ← Subgroup.map_subgroupOf_eq_of_le H₂.2, h]
    exact Nat.card_le_card_of_injective toSubN hinj
  let Dom := Subgroup N × {Q : Subgroup P // Q ≠ ⊥} × N
  let rawBuild : Dom → Subgroup R := fun ⟨K, Q₀, n⟩ ↦
    (K.map N.subtype) ⊔ (MulAut.conj (n : R) • (Q₀.1.map (P : Subgroup R).subtype))
  have hraw_not_le : ∀ x : Dom, ¬ rawBuild x ≤ N := by
    rintro ⟨K, Q₀, n⟩ hle
    let Q' : Subgroup R := MulAut.conj (n : R) • (Q₀.1.map (P : Subgroup R).subtype)
    have hQ'_le : Q' ≤ N := le_sup_right.trans hle
    have hQ'_pg : IsPGroup p Q' :=
      ((P.isPGroup.to_le (Subgroup.map_subtype_le Q₀.1)).map (MulAut.conj (n : R)).toMonoidHom)
    have hdisj : Disjoint N Q' := MonoidHom.ker_transferSylow_disjoint P hP Q' hQ'_pg
    have hQ'_bot : Q' = ⊥ := hdisj.eq_bot_of_ge hQ'_le
    have hmap_bot : Q₀.1.map (P : Subgroup R).subtype = ⊥ := by
      have hsmul := congrArg ((MulAut.conj (n : R))⁻¹ • ·) hQ'_bot
      simpa [Q'] using hsmul
    have hQ₀_bot : Q₀.1 = ⊥ :=
      (Subgroup.eq_bot_iff_forall Q₀.1).mpr fun y hy ↦
        (P : Subgroup R).subtype_injective
          (Subgroup.mem_bot.mp (hmap_bot ▸ Subgroup.mem_map_of_mem _ hy))
    exact Q₀.2 hQ₀_bot
  let build : Dom → {H : Subgroup R // ¬ H ≤ N} := fun x ↦ ⟨rawBuild x, hraw_not_le x⟩
  have hsurj : Function.Surjective build := by
    rintro ⟨H, hHN⟩
    let K : Subgroup N := H.subgroupOf N
    let K' : Subgroup H := N.subgroupOf H
    let Q_H : Sylow p H := default
    have hK'_not_dvd : ¬ p ∣ Nat.card K' := by
      intro hd
      have hcard_eq : Nat.card K' = Nat.card ↥(N ⊓ H) := by
        rw [← Subgroup.subgroupOf_map_subtype N H,
          Subgroup.card_map_of_injective H.subtype_injective]
      rw [hcard_eq] at hd
      exact hnot_dvd (hd.trans (Subgroup.card_dvd_of_le inf_le_left))
    have hK'_idx_dvd : K'.index ∣ Nat.card P := by
      rw [← hcomp.symm.index_eq_card]
      exact N.relIndex_dvd_index_of_normal H
    obtain ⟨a, ha⟩ := P.isPGroup.exists_card_eq
    obtain ⟨b, -, hb⟩ := (Nat.dvd_prime_pow hp).mp (ha ▸ hK'_idx_dvd)
    have hH_mul : Nat.card H = Nat.card K' * p ^ b := by
      rw [← hb, K'.card_mul_index]
    have hpb_dvd_QH : p ^ b ∣ Nat.card Q_H :=
      Q_H.pow_dvd_card_of_pow_dvd_card ⟨Nat.card K', by rw [hH_mul, mul_comm]⟩
    obtain ⟨c, hc⟩ := Q_H.isPGroup.exists_card_eq
    have hQH_dvd_pb : Nat.card Q_H ∣ p ^ b := by
      have hdvd_H : p ^ c ∣ p ^ b * Nat.card K' := by
        rw [mul_comm, ← hH_mul, ← hc]
        exact (Q_H : Subgroup H).card_subgroup_dvd_card
      rw [hc]
      exact ((hp.coprime_pow_of_not_dvd hK'_not_dvd).symm).dvd_of_dvd_mul_right hdvd_H
    have hQH_card : Nat.card (Q_H : Subgroup H) = p ^ b :=
      Nat.dvd_antisymm hQH_dvd_pb hpb_dvd_QH
    have hK'_comp : K'.IsComplement' (Q_H : Subgroup H) := by
      refine Subgroup.isComplement'_of_coprime ?_ ?_
      · rw [hQH_card, ← hH_mul]
      · rw [hQH_card]
        exact hp.coprime_pow_of_not_dvd hK'_not_dvd
    have hH_decomp : (K.map N.subtype) ⊔ ((Q_H : Subgroup H).map H.subtype) = H := by
      have htop : (K' ⊔ (Q_H : Subgroup H)).map H.subtype = (⊤ : Subgroup H).map H.subtype :=
        congrArg (Subgroup.map H.subtype) hK'_comp.sup_eq_top
      rw [Subgroup.map_sup, Subgroup.subgroupOf_map_subtype N H, inf_comm,
        ← Subgroup.subgroupOf_map_subtype H N, Subgroup.map_top, Subgroup.range_subtype] at htop
      exact htop
    let Q₁ : Subgroup R := (Q_H : Subgroup H).map H.subtype
    obtain ⟨P', hQ₁P'⟩ := (Q_H.isPGroup.map H.subtype).exists_le_sylow
    obtain ⟨g, hg⟩ := MulAction.exists_smul_eq R P P'
    obtain ⟨⟨n, x⟩, hnx⟩ := hcomp.2 g
    change (n : R) * (x : R) = g at hnx
    have hx_smul : (x : R) • P = P :=
      Sylow.smul_eq_iff_mem_normalizer.mpr (Subgroup.le_normalizer x.2)
    have hn_smul : (n : R) • P = P' := by
      calc (n : R) • P
          = (n : R) • ((x : R) • P) := by rw [hx_smul]
        _ = ((n : R) * (x : R)) • P := (mul_smul (n : R) (x : R) P).symm
        _ = g • P := by rw [hnx]
        _ = P' := hg
    have hQ₁_le_nP : Q₁ ≤ MulAut.conj (n : R) • (P : Subgroup R) := by
      rwa [← Sylow.coe_subgroup_smul, hn_smul]
    let Q₂ : Subgroup R := (MulAut.conj (n : R))⁻¹ • Q₁
    have hQ₂_le_P : Q₂ ≤ (P : Subgroup R) := by
      have hmono : (MulAut.conj (n : R))⁻¹ • Q₁ ≤
          (MulAut.conj (n : R))⁻¹ • (MulAut.conj (n : R) • (P : Subgroup R)) :=
        fun _ hy ↦ Set.smul_set_mono hQ₁_le_nP hy
      rwa [inv_smul_smul] at hmono
    let Q₀ : Subgroup P := Q₂.subgroupOf (P : Subgroup R)
    have hQ₀_conj : MulAut.conj (n : R) • (Q₀.map (P : Subgroup R).subtype) = Q₁ := by
      rw [Subgroup.map_subgroupOf_eq_of_le hQ₂_le_P]
      exact smul_inv_smul (MulAut.conj (n : R)) Q₁
    have hQ₀_ne_bot : Q₀ ≠ ⊥ := by
      intro hbot
      have hQ₁_bot : (Q_H : Subgroup H).map H.subtype = ⊥ := by
        change Q₁ = ⊥
        rw [← hQ₀_conj, hbot, Subgroup.map_bot, smul_bot]
      have hH_le_N : H ≤ N := by
        rw [← hH_decomp, hQ₁_bot, sup_bot_eq, Subgroup.subgroupOf_map_subtype]
        exact inf_le_right
      exact hHN hH_le_N
    refine ⟨(K, ⟨Q₀, hQ₀_ne_bot⟩, n), Subtype.ext ?_⟩
    dsimp [build, rawBuild]
    rw [hQ₀_conj, hH_decomp]
  have hnot_le_N : Nat.card {H : Subgroup R // ¬ H ≤ N} ≤
      Nat.card (Subgroup N) * (Nat.card {Q : Subgroup P // Q ≠ ⊥} * Nat.card N) := by
    calc Nat.card {H : Subgroup R // ¬ H ≤ N}
        ≤ Nat.card Dom := Nat.card_le_card_of_surjective build hsurj
      _ = Nat.card (Subgroup N) * (Nat.card {Q : Subgroup P // Q ≠ ⊥} * Nat.card N) := by
          simp only [Dom, Nat.card_prod]
  calc Nat.card (Subgroup R)
      = Nat.card {H : Subgroup R // H ≤ N} + Nat.card {H : Subgroup R // ¬ H ≤ N} := hsplit
    _ ≤ Nat.card (Subgroup N) +
          Nat.card (Subgroup N) * (Nat.card {Q : Subgroup P // Q ≠ ⊥} * Nat.card N) :=
        Nat.add_le_add hle_N hnot_le_N
    _ = Nat.card (Subgroup N) * (1 + Nat.card {Q : Subgroup P // Q ≠ ⊥} * Nat.card N) := by ring

/-- Prime-order Burnside normal $p$-complement subgroup bound: if $P$ is a Sylow $p$-subgroup of a
finite group $R$ of prime order $|P| = p$ with $N_R(P) \le P$, then $R$ admits a normal complement
$N \trianglelefteq R$ of order $|R| / p$ coprime to $p$ with
$|\mathrm{Sub}(R)| \le |\mathrm{Sub}(N)| (1 + |N|)$. -/
theorem exists_normal_complement_natCard_subgroup_le_of_prime {p : ℕ} [Fact p.Prime]
    {R : Type*} [Group R] [Finite R] (P : Sylow p R) (hcard : Nat.card P = p)
    (hnorm : Subgroup.normalizer (P : Set R) ≤ (P : Subgroup R)) :
    ∃ N : Subgroup R, N.Normal ∧
      Nat.card N * p = Nat.card R ∧
      (Nat.card N).Coprime p ∧
      ¬ p ∣ Nat.card N ∧
      Nat.card (Subgroup R) ≤ Nat.card (Subgroup N) * (1 + Nat.card N) := by
  have hp : p.Prime := Fact.out
  have hcent := normalizer_le_centralizer_of_normalizer_le_self_of_prime P hcard hnorm
  obtain ⟨N, hN_norm, hmul, hcop, hnot_dvd, hsub_le⟩ :=
    exists_normal_complement_natCard_subgroup_le P hcent
  rw [hcard] at hmul hcop
  have hQ_le : Nat.card {Q : Subgroup P // Q ≠ ⊥} ≤ 1 :=
    natCard_subgroup_ne_bot_le_one hp hcard
  refine ⟨N, hN_norm, hmul, hcop, hnot_dvd, hsub_le.trans ?_⟩
  calc Nat.card (Subgroup N) * (1 + Nat.card {Q : Subgroup P // Q ≠ ⊥} * Nat.card N)
      ≤ Nat.card (Subgroup N) * (1 + 1 * Nat.card N) :=
        Nat.mul_le_mul_left _ (Nat.add_le_add_left (Nat.mul_le_mul_right _ hQ_le) 1)
    _ = Nat.card (Subgroup N) * (1 + Nat.card N) := by rw [one_mul]

/-- Order-$9$ Burnside normal $3$-complement subgroup bound: if $P$ is a Sylow $3$-subgroup of a
finite group $R$ of order $|P| = 9$ with $N_R(P) \le P$, then $R$ admits a normal complement
$N \trianglelefteq R$ of order $|R| / 9$ indivisible by $3$ with
$|\mathrm{Sub}(R)| \le |\mathrm{Sub}(N)| (1 + 5 |N|)$. -/
theorem exists_normal_complement_natCard_subgroup_le_of_card_eq_nine
    {R : Type*} [Group R] [Finite R] (P : Sylow 3 R) (hcard : Nat.card P = 9)
    (hnorm : Subgroup.normalizer (P : Set R) ≤ (P : Subgroup R)) :
    ∃ N : Subgroup R, N.Normal ∧
      Nat.card N * 9 = Nat.card R ∧
      (Nat.card N).Coprime 9 ∧
      ¬ 3 ∣ Nat.card N ∧
      Nat.card (Subgroup R) ≤ Nat.card (Subgroup N) * (1 + 5 * Nat.card N) := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hcard_sq : Nat.card P = 3 ^ 2 := by omega
  have hcent := normalizer_le_centralizer_of_normalizer_le_self_of_prime_sq P hcard_sq hnorm
  obtain ⟨N, hN_norm, hmul, hcop, hnot_dvd, hsub_le⟩ :=
    exists_normal_complement_natCard_subgroup_le P hcent
  rw [hcard] at hmul hcop
  have hQ_le : Nat.card {Q : Subgroup P // Q ≠ ⊥} ≤ 5 :=
    natCard_subgroup_ne_bot_le_five hcard
  refine ⟨N, hN_norm, hmul, hcop, hnot_dvd, hsub_le.trans ?_⟩
  exact Nat.mul_le_mul_left _ (Nat.add_le_add_left (Nat.mul_le_mul_right _ hQ_le) 1)

end Papers.arxiv_2210_02972
