module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gang Chen, Qing Ren, "Notes on finite
   totally $2$-closed permutation groups", arXiv:2202.09765, https://arxiv.org/abs/2202.09765.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Group.Pointwise.Set.Basic
public import Mathlib.GroupTheory.SpecificGroups.Quaternion
public import Papers.arxiv_2202_09765.Defs
public import Papers.arxiv_2202_09765.NilpotentTwoClosure

import PaperLib.GroupTheory.FiniteAbelian.InvariantFactors
import PaperLib.GroupTheory.PGroup.CyclicMaximal
import PaperLib.GroupTheory.PGroup.NormalAbelian
import PaperLib.GroupTheory.SpecificGroups.Quaternion
import Mathlib.Algebra.Group.Action.Sum
import Mathlib.Data.Nat.Choose.Dvd

/-!
# Structural Preliminaries on Finite Totally $2$-Closed Groups

Structural preliminary lemmas for the formalization of Gang Chen and Qing Ren, *Notes on finite
totally $2$-closed permutation groups* (`arXiv:2202.09765v1`), proved under standard Lean axioms.

This module establishes:
- **Core-trivial factorizations of totally $2$-closed groups**: if $G = HK$ is finite and totally
  $2$-closed with proper subgroups $H, K < G$ whose normal cores intersect trivially
  ($H_G \cap K_G = 1$), then $G$ decomposes as the internal direct product $H_G \times K_G$ and
  both normal cores $H_G$ and $K_G$ are totally $2$-closed; in particular, when $H \cap K = 1$,
  both $H$ and $K$ are normal and totally $2$-closed with $H \times K \simeq_* G$.
- **Cyclicity of finite abelian totally $2$-closed groups**: every finite commutative totally
  $2$-closed group is cyclic.
- **Huppert's theorem on finite $p$-groups with cyclic normal abelian subgroups**: in a nontrivial
  finite $p$-group whose normal abelian subgroups are all cyclic, $G$ is cyclic when $p > 2$, and
  $G$ possesses a cyclic subgroup of index $2$ when $p = 2$.
- **Total $2$-closure of prime-power cyclic groups and generalized quaternion groups**: any group
  containing a nontrivial element lying in every nontrivial subgroup has a trivial one-point
  stabilizer in every faithful action and is therefore totally $2$-closed; in particular, finite
  cyclic $p$-groups and generalized quaternion groups $Q_{2^k}$ ($k \ge 1$) are totally $2$-closed.

(Lemma 2.9 on nilpotency of $2$-closures is proved in
`Papers.arxiv_2202_09765.NilpotentTwoClosure` and re-exported here.)

## Main declarations

- `Papers.arxiv_2202_09765.normalCore_prod_of_mul_eq_univ`,
  `Papers.arxiv_2202_09765.prod_of_mul_eq_univ_of_inf_eq_bot`: direct-product decomposition and
  hereditary total $2$-closure for factorizations $G = HK$ with $H_G \cap K_G = \bot$ or
  $H \cap K = \bot$.
- `Papers.arxiv_2202_09765.isCyclic_of_isTotallyTwoClosed_commGroup`,
  `Papers.arxiv_2202_09765.isCyclic_of_isTotallyTwoClosed_of_isMulCommutative`: cyclicity of
  finite abelian totally $2$-closed groups.
- `Papers.arxiv_2202_09765.isCyclic_of_isPGroup_odd_of_forall_normal_abelian_isCyclic`,
  `Papers.arxiv_2202_09765.exists_isCyclic_index_two_of_isPGroup_two`,
  `Papers.arxiv_2202_09765.isPGroup_forall_normal_abelian_isCyclic_dichotomy`: Huppert's theorem
  for finite nontrivial $p$-groups whose normal abelian subgroups are cyclic.
- `Papers.arxiv_2202_09765.IsGeneralizedQuaternionGroup`,
  `Papers.arxiv_2202_09765.isGeneralizedQuaternionGroup_def`,
  `Papers.arxiv_2202_09765.isGeneralizedQuaternionGroup_iff`,
  `Papers.arxiv_2202_09765.twoClosure_eq_range_of_stabilizer_eq_bot`,
  `Papers.arxiv_2202_09765.isTotallyTwoClosed_of_exists_mem_forall_ne_bot`,
  `Papers.arxiv_2202_09765.isTotallyTwoClosed_of_isPGroup_isCyclic`,
  `Papers.arxiv_2202_09765.isTotallyTwoClosed_zmod_prime_pow`,
  `Papers.arxiv_2202_09765.isTotallyTwoClosed_quaternionGroup_two_pow`,
  `Papers.arxiv_2202_09765.IsGeneralizedQuaternionGroup.isTotallyTwoClosed`: generalized
  quaternion predicate, trivial-stabilizer criterion, and total $2$-closure of prime-power cyclic
  and generalized quaternion groups.

## Source correspondence

- Section 2, Lemma 2.5 (, `main.tex`, lines 336–338):
  `normalCore_prod_of_mul_eq_univ`, `prod_of_mul_eq_univ_of_inf_eq_bot`.
- Section 2, Lemma 2.6 (, `main.tex`, lines 342–351):
  `isCyclic_of_isTotallyTwoClosed_commGroup`,
  `isCyclic_of_isTotallyTwoClosed_of_isMulCommutative`.
- Section 2, Lemma 2.7 (, `main.tex`, lines 355–360):
  `isCyclic_of_isPGroup_odd_of_forall_normal_abelian_isCyclic`,
  `exists_isCyclic_index_two_of_isPGroup_two`,
  `isPGroup_forall_normal_abelian_isCyclic_dichotomy`.
- Section 2, Lemma 2.8 (, `main.tex`, lines 364–368):
  `IsGeneralizedQuaternionGroup`, `isGeneralizedQuaternionGroup_def`,
  `isGeneralizedQuaternionGroup_iff`, `twoClosure_eq_range_of_stabilizer_eq_bot`,
  `isTotallyTwoClosed_of_exists_mem_forall_ne_bot`, `isTotallyTwoClosed_of_isPGroup_isCyclic`,
  `isTotallyTwoClosed_zmod_prime_pow`, `isTotallyTwoClosed_quaternionGroup_two_pow`,
  `IsGeneralizedQuaternionGroup.isTotallyTwoClosed`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Pointwise

namespace Papers.arxiv_2202_09765

/-! ### Core-trivial factorizations of totally $2$-closed groups -/

private theorem isTotallyTwoClosed_of_prod_of_nontrivial {A B : Type*} [Group A] [Nontrivial A]
    [Group B] [Finite B] (hAB : IsTotallyTwoClosed (A × B)) : IsTotallyTwoClosed A := by
  rw [isTotallyTwoClosed_iff]
  intro Δ _ _ _
  have hΔ_ne : Nonempty Δ := by
    by_contra h_empty; rw [not_nonempty_iff] at h_empty
    obtain ⟨a₁, a₂, hne⟩ := exists_pair_ne A
    exact hne (eq_of_smul_eq_smul (α := Δ) fun δ ↦ h_empty.elim δ)
  obtain ⟨δ₀⟩ := hΔ_ne
  let actAB : MulAction (A × B) (Δ × B) :=
    { smul := fun p q ↦ (p.1 • q.1, p.2 * q.2)
      one_smul := fun ⟨δ, x⟩ ↦ Prod.ext (one_smul A δ) (one_mul x)
      mul_smul := fun ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ ⟨δ, x⟩ ↦ Prod.ext (mul_smul a₁ a₂ δ) (mul_assoc b₁ b₂ x) }
  have hfaith : @FaithfulSMul (A × B) (Δ × B) actAB.toSMul :=
    { eq_of_smul_eq_smul := fun {p₁ p₂} h ↦ by
        have ha : p₁.1 = p₂.1 := eq_of_smul_eq_smul (α := Δ) fun δ ↦ congrArg Prod.fst (h (δ, 1))
        have hb : p₁.2 = p₂.2 := by
          have hs := congrArg Prod.snd (h (δ₀, 1))
          have h1 : (actAB.smul p₁ (δ₀, (1 : B))).2 = p₁.2 := mul_one p₁.2
          have h2 : (actAB.smul p₂ (δ₀, (1 : B))).2 = p₂.2 := mul_one p₂.2
          exact h1.symm.trans (hs.trans h2)
        exact Prod.ext ha hb }
  apply le_antisymm _ (range_toPermHom_le_twoClosure A Δ)
  intro y hy
  let σ : Equiv.Perm (Δ × B) := y.prodCongr (Equiv.refl B)
  have hσ : σ ∈ @twoClosure (A × B) (Δ × B) _ actAB := by
    rw [@mem_twoClosure_iff (A × B) (Δ × B) _ actAB]
    rintro ⟨δ₁, x₁⟩ ⟨δ₂, x₂⟩
    obtain ⟨a, h₁, h₂⟩ := (mem_twoClosure_iff.mp hy) δ₁ δ₂
    exact ⟨(a, 1), Prod.ext h₁ (one_mul x₁).symm, Prod.ext h₂ (one_mul x₂).symm⟩
  have hAB_eq := @IsTotallyTwoClosed.twoClosure_eq_range (A × B) (Δ × B) _ hAB _ actAB hfaith
  rw [hAB_eq] at hσ
  obtain ⟨⟨a, _⟩, hab⟩ := hσ
  exact ⟨a, Equiv.ext fun δ ↦ congrArg Prod.fst (DFunLike.congr_fun hab (δ, 1))⟩

private noncomputable def mulEquivOfNormalInfBotMulEqUniv {G : Type*} [Group G]
    {M N : Subgroup G} [hM : M.Normal] [hN : N.Normal] (hInf : M ⊓ N = ⊥)
    (hMul : (M : Set G) * (N : Set G) = Set.univ) : M × N ≃* G := by
  have hcomm : ∀ m ∈ M, ∀ n ∈ N, m * n = n * m := fun m hm n hn ↦ by
    have hcM : m * n * m⁻¹ * n⁻¹ ∈ M := by
      simpa [mul_assoc] using mul_mem hm (hM.conj_mem m⁻¹ (inv_mem hm) n)
    have hcN : m * n * m⁻¹ * n⁻¹ ∈ N := mul_mem (hN.conj_mem n hn m) (inv_mem hn)
    have hc1 : m * n * m⁻¹ * n⁻¹ = 1 :=
      Subgroup.mem_bot.mp (hInf ▸ (⟨hcM, hcN⟩ : m * n * m⁻¹ * n⁻¹ ∈ M ⊓ N))
    exact eq_of_mul_inv_eq_one (by simpa [mul_inv_rev, mul_assoc] using hc1)
  let φ : M × N →* G :=
    { toFun := fun p ↦ p.1.1 * p.2.1
      map_one' := mul_one 1
      map_mul' := fun ⟨m₁, n₁⟩ ⟨m₂, n₂⟩ ↦ by
        change (m₁.1 * m₂.1) * (n₁.1 * n₂.1) = (m₁.1 * n₁.1) * (m₂.1 * n₂.1)
        calc (m₁.1 * m₂.1) * (n₁.1 * n₂.1)
            = m₁.1 * (m₂.1 * n₁.1) * n₂.1 := by group
          _ = m₁.1 * (n₁.1 * m₂.1) * n₂.1 := by rw [hcomm m₂.1 m₂.2 n₁.1 n₁.2]
          _ = (m₁.1 * n₁.1) * (m₂.1 * n₂.1) := by group }
  refine MulEquiv.ofBijective φ ⟨?_, ?_⟩
  · rw [injective_iff_map_eq_one]
    rintro ⟨m, n⟩ hmn
    change m.1 * n.1 = 1 at hmn
    have hmN : m.1 ∈ N := by rw [eq_inv_of_mul_eq_one_left hmn]; exact inv_mem n.2
    have hm1 : m.1 = 1 := Subgroup.mem_bot.mp (hInf ▸ (⟨m.2, hmN⟩ : m.1 ∈ M ⊓ N))
    have hn1 : n.1 = 1 := by simpa [hm1] using hmn
    exact Prod.ext (Subtype.ext hm1) (Subtype.ext hn1)
  · intro g
    have hg : g ∈ (M : Set G) * (N : Set G) := by rw [hMul]; trivial
    obtain ⟨m, hm, n, hn, rfl⟩ := Set.mem_mul.mp hg
    exact ⟨(⟨m, hm⟩, ⟨n, hn⟩), rfl⟩

/-- If $G = HK$ is a finite totally $2$-closed group where $H$ and $K$ are proper subgroups whose
normal cores satisfy $H_G \cap K_G = \bot$, then $G = H_G K_G = H_G \sqcup K_G$,
$H_G \times K_G \simeq_* G$, and both $H_G$ and $K_G$ are totally $2$-closed. -/
theorem normalCore_prod_of_mul_eq_univ {G : Type*} [Group G] [Finite G]
    (hG : IsTotallyTwoClosed G) {H K : Subgroup G} (hH : H < ⊤) (hK : K < ⊤)
    (hHK : (H : Set G) * (K : Set G) = Set.univ) (hCore : H.normalCore ⊓ K.normalCore = ⊥) :
    (H.normalCore : Set G) * (K.normalCore : Set G) = Set.univ ∧
      H.normalCore ⊔ K.normalCore = ⊤ ∧
      Nonempty (H.normalCore × K.normalCore ≃* G) ∧
      IsTotallyTwoClosed H.normalCore ∧ IsTotallyTwoClosed K.normalCore := by
  let Ω := (G ⧸ H) ⊕ (G ⧸ K)
  have hfaith : FaithfulSMul G Ω :=
    { eq_of_smul_eq_smul := fun {g₁ g₂} h ↦ by
        have hgH : g₂⁻¹ * g₁ ∈ H.normalCore := by
          rw [Subgroup.normalCore_eq_ker, MonoidHom.mem_ker]; ext q
          have hq : g₁ • q = g₂ • q := Sum.inl.inj (h (Sum.inl q))
          change (g₂⁻¹ * g₁) • q = q; rw [mul_smul, hq, inv_smul_smul]
        have hgK : g₂⁻¹ * g₁ ∈ K.normalCore := by
          rw [Subgroup.normalCore_eq_ker, MonoidHom.mem_ker]; ext q
          have hq : g₁ • q = g₂ • q := Sum.inr.inj (h (Sum.inr q))
          change (g₂⁻¹ * g₁) • q = q; rw [mul_smul, hq, inv_smul_smul]
        exact (eq_of_inv_mul_eq_one (Subgroup.mem_bot.mp
          (hCore ▸ (⟨hgH, hgK⟩ : g₂⁻¹ * g₁ ∈ H.normalCore ⊓ K.normalCore)))).symm }
  have htrans_one : ∀ (q₁ : G ⧸ H) (q₂ : G ⧸ K),
      ∃ t : G, t • ((1 : G) : G ⧸ H) = q₁ ∧ t • ((1 : G) : G ⧸ K) = q₂ := by
    intro q₁ q₂
    obtain ⟨x₁, rfl⟩ := QuotientGroup.mk_surjective q₁
    obtain ⟨x₂, rfl⟩ := QuotientGroup.mk_surjective q₂
    have hmem : x₁⁻¹ * x₂ ∈ (H : Set G) * (K : Set G) := by rw [hHK]; trivial
    obtain ⟨a, ha, b, hb, hab⟩ := Set.mem_mul.mp hmem
    refine ⟨x₁ * a, ?_, ?_⟩
    · change ((x₁ * a * 1 : G) : G ⧸ H) = (x₁ : G ⧸ H)
      rw [mul_one]; exact QuotientGroup.eq.mpr (by simpa [mul_assoc] using inv_mem ha)
    · have hxa : x₁ * a = x₂ * b⁻¹ := by
        calc x₁ * a = x₁ * (a * b) * b⁻¹ := by group
          _ = x₁ * (x₁⁻¹ * x₂) * b⁻¹ := by rw [← hab]
          _ = x₂ * b⁻¹ := by group
      change ((x₁ * a * 1 : G) : G ⧸ K) = (x₂ : G ⧸ K)
      rw [mul_one, hxa]; exact QuotientGroup.eq.mpr (by simpa [mul_assoc] using hb)
  have htrans : ∀ (a₁ b₁ : G ⧸ H) (a₂ b₂ : G ⧸ K),
      ∃ g : G, g • a₁ = b₁ ∧ g • a₂ = b₂ := by
    intro a₁ b₁ a₂ b₂
    obtain ⟨t₁, ht₁H, ht₁K⟩ := htrans_one a₁ a₂
    obtain ⟨t₂, ht₂H, ht₂K⟩ := htrans_one b₁ b₂
    exact ⟨t₂ * t₁⁻¹, by rw [← ht₁H, mul_smul, inv_smul_smul, ht₂H],
      by rw [← ht₁K, mul_smul, inv_smul_smul, ht₂K]⟩
  have hMul : (H.normalCore : Set G) * (K.normalCore : Set G) = Set.univ := by
    ext g₁; simp only [Set.mem_univ, iff_true]
    let σ : Equiv.Perm Ω := Equiv.sumCongr (Equiv.refl (G ⧸ H)) (MulAction.toPerm g₁)
    have hσ : σ ∈ twoClosure G Ω := by
      rw [mem_twoClosure_iff]
      rintro (q₁ | q₁) (q₂ | q₂)
      · exact ⟨1, by change Sum.inl q₁ = Sum.inl ((1 : G) • q₁); rw [one_smul],
          by change Sum.inl q₂ = Sum.inl ((1 : G) • q₂); rw [one_smul]⟩
      · obtain ⟨g, hg₁, hg₂⟩ := htrans q₁ q₁ q₂ (g₁ • q₂)
        exact ⟨g, by change Sum.inl q₁ = Sum.inl (g • q₁); rw [hg₁],
          by change Sum.inr (g₁ • q₂) = Sum.inr (g • q₂); rw [hg₂]⟩
      · obtain ⟨g, hg₂, hg₁⟩ := htrans q₂ q₂ q₁ (g₁ • q₁)
        exact ⟨g, by change Sum.inr (g₁ • q₁) = Sum.inr (g • q₁); rw [hg₁],
          by change Sum.inl q₂ = Sum.inl (g • q₂); rw [hg₂]⟩
      · exact ⟨g₁, rfl, rfl⟩
    rw [hG.twoClosure_eq_range] at hσ
    obtain ⟨g, hg⟩ := hσ
    have hgH : g ∈ H.normalCore := by
      rw [Subgroup.normalCore_eq_ker, MonoidHom.mem_ker]; ext q
      exact Sum.inl.inj (DFunLike.congr_fun hg (Sum.inl q))
    have hgK : g⁻¹ * g₁ ∈ K.normalCore := by
      rw [Subgroup.normalCore_eq_ker, MonoidHom.mem_ker]; ext q
      have hq : g • q = g₁ • q := Sum.inr.inj (DFunLike.congr_fun hg (Sum.inr q))
      change (g⁻¹ * g₁) • q = q; rw [mul_smul, ← hq, inv_smul_smul]
    exact Set.mem_mul.mpr ⟨g, hgH, g⁻¹ * g₁, hgK, mul_inv_cancel_left g g₁⟩
  have hSup : H.normalCore ⊔ K.normalCore = ⊤ := by
    rw [eq_top_iff]; intro x _
    have hx : x ∈ (H.normalCore : Set G) * (K.normalCore : Set G) := by rw [hMul]; trivial
    obtain ⟨a, ha, b, hb, rfl⟩ := Set.mem_mul.mp hx
    exact Subgroup.mul_mem_sup ha hb
  let e := mulEquivOfNormalInfBotMulEqUniv hCore hMul
  have hH_nt : Nontrivial H.normalCore := by
    rw [Subgroup.nontrivial_iff_ne_bot]; intro hbot
    exact hK.ne (top_unique ((by simpa [hbot] using hSup : K.normalCore = ⊤) ▸ K.normalCore_le))
  have hK_nt : Nontrivial K.normalCore := by
    rw [Subgroup.nontrivial_iff_ne_bot]; intro hbot
    exact hH.ne (top_unique ((by simpa [hbot] using hSup : H.normalCore = ⊤) ▸ H.normalCore_le))
  have hProdClosed : IsTotallyTwoClosed (H.normalCore × K.normalCore) :=
    (MulEquiv.isTotallyTwoClosed_iff e).mpr hG
  exact ⟨hMul, hSup, ⟨e⟩, isTotallyTwoClosed_of_prod_of_nontrivial hProdClosed,
    isTotallyTwoClosed_of_prod_of_nontrivial
      ((MulEquiv.isTotallyTwoClosed_iff MulEquiv.prodComm).mp hProdClosed)⟩

/-- Specialization of `normalCore_prod_of_mul_eq_univ` to $H \cap K = \bot$: if $G = HK$ is a
finite totally $2$-closed group where $H$ and $K$ are proper subgroups with $H \cap K = \bot$, then
$H = H_G$ and $K = K_G$ are normal and totally $2$-closed, and $H \times K \simeq_* G$. -/
theorem prod_of_mul_eq_univ_of_inf_eq_bot {G : Type*} [Group G] [Finite G]
    (hG : IsTotallyTwoClosed G) {H K : Subgroup G} (hH : H < ⊤) (hK : K < ⊤)
    (hHK : (H : Set G) * (K : Set G) = Set.univ) (hInf : H ⊓ K = ⊥) :
    H = H.normalCore ∧ K = K.normalCore ∧ H.Normal ∧ K.Normal ∧
      Nonempty (H × K ≃* G) ∧ IsTotallyTwoClosed H ∧ IsTotallyTwoClosed K := by
  have hCore : H.normalCore ⊓ K.normalCore = ⊥ :=
    le_bot_iff.mp ((le_inf (inf_le_left.trans H.normalCore_le)
      (inf_le_right.trans K.normalCore_le)).trans hInf.le)
  obtain ⟨hMul, _, ⟨e⟩, hTH, hTK⟩ := normalCore_prod_of_mul_eq_univ hG hH hK hHK hCore
  have hHeq : H = H.normalCore := by
    refine le_antisymm (fun x hx ↦ ?_) H.normalCore_le
    have hx_mem : x ∈ (H.normalCore : Set G) * (K.normalCore : Set G) := by rw [hMul]; trivial
    obtain ⟨a, ha, b, hb, rfl⟩ := Set.mem_mul.mp hx_mem
    have hbH : b ∈ H := by simpa [mul_assoc] using mul_mem (inv_mem (H.normalCore_le ha)) hx
    have hb1 : b = 1 := Subgroup.mem_bot.mp (hInf ▸ (⟨hbH, K.normalCore_le hb⟩ : b ∈ H ⊓ K))
    simpa [hb1] using ha
  have hKeq : K = K.normalCore := by
    refine le_antisymm (fun x hx ↦ ?_) K.normalCore_le
    have hx_mem : x ∈ (H.normalCore : Set G) * (K.normalCore : Set G) := by rw [hMul]; trivial
    obtain ⟨a, ha, b, hb, rfl⟩ := Set.mem_mul.mp hx_mem
    have haK : a ∈ K := by simpa [mul_assoc] using mul_mem hx (inv_mem (K.normalCore_le hb))
    have ha1 : a = 1 := Subgroup.mem_bot.mp (hInf ▸ (⟨H.normalCore_le ha, haK⟩ : a ∈ H ⊓ K))
    simpa [ha1] using hb
  have hHnorm : H.Normal := hHeq ▸ inferInstance
  have hKnorm : K.Normal := hKeq ▸ inferInstance
  let eHK : H × K ≃* G :=
    ((MulEquiv.subgroupCongr hHeq).prodCongr (MulEquiv.subgroupCongr hKeq)).trans e
  exact ⟨hHeq, hKeq, hHnorm, hKnorm, ⟨eHK⟩,
    (MulEquiv.isTotallyTwoClosed_iff (MulEquiv.subgroupCongr hHeq)).mpr hTH,
    (MulEquiv.isTotallyTwoClosed_iff (MulEquiv.subgroupCongr hKeq)).mpr hTK⟩

/-! ### Cyclicity of finite abelian totally $2$-closed groups -/

private def piConsMulEquiv (a : ℕ) (l : List ℕ) :
    (∀ i : Fin (a :: l).length, Multiplicative (ZMod (a :: l)[i])) ≃*
      Multiplicative (ZMod a) × ∀ i : Fin l.length, Multiplicative (ZMod l[i]) where
  toFun f := (f ⟨0, by simp⟩, fun i ↦ f i.succ)
  invFun p := Fin.cases p.1 p.2
  left_inv f := by ext i; exact Fin.cases rfl (fun _ ↦ rfl) i
  right_inv p := by rcases p with ⟨_, _⟩; ext1 <;> rfl
  map_mul' _ _ := rfl

private def piListMulEquivCongr {l₁ l₂ : List ℕ} (hl : l₁ = l₂) :
    (∀ i : Fin l₁.length, Multiplicative (ZMod l₁[i])) ≃*
      (∀ i : Fin l₂.length, Multiplicative (ZMod l₂[i])) := by
  subst hl; exact MulEquiv.refl _

/-- Every finite commutative group that is totally $2$-closed is cyclic. -/
theorem isCyclic_of_isTotallyTwoClosed_commGroup {G : Type*} [CommGroup G] [Finite G]
    (hG : IsTotallyTwoClosed G) : IsCyclic G := by
  rw [CommGroup.isCyclic_iff_length_invariantFactors_le_one]
  by_contra hgt; push Not at hgt
  obtain ⟨e₀⟩ := CommGroup.nonempty_mulEquiv_invariantFactors G
  have hchain := CommGroup.isInvariantFactorChain_invariantFactors G
  rcases hinv : CommGroup.invariantFactors G with _ | ⟨d₀, _ | ⟨d₁, rest⟩⟩
  · simp [hinv] at hgt
  · simp [hinv] at hgt
  · have hchain' : AddCommGroup.IsInvariantFactorChain (d₀ :: d₁ :: rest) := hinv ▸ hchain
    rw [AddCommGroup.isInvariantFactorChain_cons_cons_iff] at hchain'
    obtain ⟨hd₀, hdvd, hchain₁⟩ := hchain'
    have hd₁ : 0 < d₁ := hchain₁.pos List.mem_cons_self
    let e : G ≃* (Multiplicative (ZMod d₀) × Multiplicative (ZMod d₁)) ×
        ∀ i : Fin rest.length, Multiplicative (ZMod rest[i]) :=
      e₀.trans <| (piListMulEquivCongr hinv).trans <| (piConsMulEquiv d₀ (d₁ :: rest)).trans <|
        ((MulEquiv.refl _).prodCongr (piConsMulEquiv d₁ rest)).trans MulEquiv.prodAssoc.symm
    have hfin_rest : Finite (∀ i : Fin rest.length, Multiplicative (ZMod rest[i])) := by
      have : ∀ i : Fin rest.length, NeZero rest[i] := fun i ↦
        ⟨(hchain₁.pos (by
          have hi : rest[i] ∈ rest := List.getElem_mem _
          exact List.mem_cons_of_mem _ hi)).ne'⟩
      infer_instance
    have hnt_zmod : Nontrivial (Multiplicative (ZMod d₀) × Multiplicative (ZMod d₁)) := by
      have : Fact (1 < d₀) := ⟨hd₀⟩
      exact ⟨(Multiplicative.ofAdd 1, 1), (1, 1), fun h ↦
        one_ne_zero (Multiplicative.ofAdd.injective (Prod.mk.inj h).1)⟩
    have hclosed_prod : IsTotallyTwoClosed (Multiplicative (ZMod d₀) × Multiplicative (ZMod d₁)) :=
      isTotallyTwoClosed_of_prod_of_nontrivial ((MulEquiv.isTotallyTwoClosed_iff e).mp hG)
    exact not_isTotallyTwoClosed_zmod_prod hd₀ hd₁ hdvd hclosed_prod

/-- Every finite group satisfying `IsMulCommutative` that is totally $2$-closed is cyclic. -/
theorem isCyclic_of_isTotallyTwoClosed_of_isMulCommutative {G : Type*} [Group G] [Finite G]
    [IsMulCommutative G] (hG : IsTotallyTwoClosed G) : IsCyclic G :=
  @isCyclic_of_isTotallyTwoClosed_commGroup G { ‹Group G› with mul_comm := mul_comm' } ‹Finite G› hG

/-! ### Finite $p$-groups whose normal abelian subgroups are cyclic -/

private lemma prime_pow_pred_dvd_sub_one_of_odd {p k : ℕ} [hp : Fact p.Prime] (hp_odd : 2 < p)
    (hk : 1 ≤ k) {r : ℤ} (hr : ((p : ℤ) ^ k) ∣ r ^ p - 1) : ((p : ℤ) ^ (k - 1)) ∣ r - 1 := by
  have hdvd_p : (p : ℤ) ∣ r - 1 := by
    have h1 : (p : ℤ) ∣ r ^ p - 1 := dvd_trans (dvd_pow_self _ (by omega)) hr
    have hflt : (r : ZMod p) ^ p = (r : ZMod p) := ZMod.pow_card (r : ZMod p)
    have h0 : ((r - 1 : ℤ) : ZMod p) = 0 := by
      have hrp : ((r ^ p - 1 : ℤ) : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr h1
      push_cast at hrp ⊢; rwa [hflt] at hrp
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h0
  suffices ∀ m : ℕ, 1 ≤ m → m ≤ k - 1 → ((p : ℤ) ^ m) ∣ r - 1 by
    rcases eq_or_lt_of_le hk with rfl | _
    · simp
    · exact this (k - 1) (by omega) le_rfl
  intro m hm_pos hm_le
  induction m with
  | zero => omega
  | succ m ih =>
    rcases eq_or_lt_of_le (Nat.zero_le m) with rfl | hm0
    · simpa using hdvd_p
    · obtain ⟨c, hc⟩ := ih (by omega) (by omega)
      have hr_eq : r = 1 + c * (p : ℤ) ^ m := by linarith
      have hexp : r ^ p - 1 = ∑ j ∈ Finset.Ico 1 (p + 1),
          (c * (p : ℤ) ^ m) ^ j * (p.choose j : ℤ) := by
        rw [hr_eq, add_comm, add_pow]
        have hrange : Finset.range (p + 1) = insert 0 (Finset.Ico 1 (p + 1)) := by
          ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
        rw [hrange, Finset.sum_insert (by simp), pow_zero, one_pow, mul_one,
          Nat.choose_zero_right, Nat.cast_one, mul_one, add_sub_cancel_left]
        exact Finset.sum_congr rfl fun _ _ ↦ by rw [one_pow, mul_one]
      have hterm : ∀ j ∈ Finset.Ico 2 (p + 1),
          ((p : ℤ) ^ (m + 2)) ∣ (c * (p : ℤ) ^ m) ^ j * (p.choose j : ℤ) := by
        intro j hj; simp only [Finset.mem_Ico] at hj; rw [mul_pow, ← pow_mul]
        by_cases hj2 : j = 2
        · subst hj2
          obtain ⟨q, hq⟩ : (p : ℤ) ∣ (p.choose 2 : ℤ) :=
            by exact_mod_cast hp.out.dvd_choose_self (by omega) (by omega)
          refine ⟨c ^ 2 * q * (p : ℤ) ^ (m - 1), ?_⟩
          rw [hq, show (p : ℤ) ^ (m * 2) = (p : ℤ) ^ (m + 1) * (p : ℤ) ^ (m - 1) by
            rw [← pow_add]; congr 1; omega]
          rw [show (p : ℤ) ^ (m + 2) = (p : ℤ) ^ (m + 1) * p by rw [pow_succ]]; ring
        · have hj3 : 3 ≤ j := by omega
          have hle : m + 2 ≤ m * j := by nlinarith
          exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (pow_dvd_pow (p : ℤ) hle) _) _
      have hsum_split : ∑ j ∈ Finset.Ico 1 (p + 1),
            (c * (p : ℤ) ^ m) ^ j * (p.choose j : ℤ) =
          c * (p : ℤ) ^ (m + 1) + ∑ j ∈ Finset.Ico 2 (p + 1),
            (c * (p : ℤ) ^ m) ^ j * (p.choose j : ℤ) := by
        have hIco : Finset.Ico 1 (p + 1) = insert 1 (Finset.Ico 2 (p + 1)) := by
          ext j; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
        rw [hIco, Finset.sum_insert (by simp), pow_one, Nat.choose_one_right, pow_succ]; ring
      have hdvd_m2 : ((p : ℤ) ^ (m + 2)) ∣ r ^ p - 1 :=
        dvd_trans (pow_dvd_pow (p : ℤ) (by omega : m + 2 ≤ k)) hr
      have hdvd_lead : ((p : ℤ) ^ (m + 2)) ∣ c * (p : ℤ) ^ (m + 1) := by
        rw [hexp, hsum_split] at hdvd_m2
        exact (dvd_add_left (Finset.dvd_sum hterm)).mp hdvd_m2
      obtain ⟨d, hd⟩ := hdvd_lead
      have hc_dvd : (p : ℤ) ∣ c := ⟨d, by
        have hpow_ne : ((p : ℤ) ^ (m + 1)) ≠ 0 := pow_ne_zero _ (by exact_mod_cast hp.out.ne_zero)
        refine mul_right_cancel₀ hpow_ne ?_; rw [hd, pow_succ]; ring⟩
      obtain ⟨d', rfl⟩ := hc_dvd
      exact ⟨d', by rw [hc, pow_succ]; ring⟩

private lemma pow_zpow_mul_pow_of_central_commutator {G : Type*} [Group G] {a b z : G} {u : ℤ}
    (hza : Commute z a) (hzb : Commute z b) (hconj : b * a * b⁻¹ = a * z ^ u)
    (i : ℤ) (j n : ℕ) :
    (a ^ i * b ^ j) ^ n = a ^ ((n : ℤ) * i) * z ^ (u * i * (j : ℤ) * (n.choose 2 : ℤ)) *
      b ^ (n * j) := by
  have hconj_j : ∀ k : ℕ, b ^ k * a * (b ^ k)⁻¹ = a * z ^ (u * (k : ℤ)) := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      have hbz : b * z ^ (u * (k : ℤ)) * b⁻¹ = z ^ (u * (k : ℤ)) := by
        rw [(hzb.zpow_left _).symm.eq, mul_inv_cancel_right]
      calc b ^ (k + 1) * a * (b ^ (k + 1))⁻¹
          = b * (b ^ k * a * (b ^ k)⁻¹) * b⁻¹ := by rw [pow_succ', mul_inv_rev]; group
        _ = (b * a * b⁻¹) * (b * z ^ (u * (k : ℤ)) * b⁻¹) := by rw [ih]; group
        _ = a * z ^ u * z ^ (u * (k : ℤ)) := by rw [hconj, hbz]
        _ = a * z ^ (u * ((k + 1 : ℕ) : ℤ)) := by
            rw [mul_assoc, ← zpow_add]; congr 2; push_cast; ring
  have hmove : ∀ k : ℕ, b ^ k * a ^ i = a ^ i * z ^ (u * i * (k : ℤ)) * b ^ k := fun k ↦ by
    have hci : b ^ k * a ^ i * (b ^ k)⁻¹ = (a * z ^ (u * (k : ℤ))) ^ i := by
      rw [← conj_zpow, hconj_j]
    have hpow_az : (a * z ^ (u * (k : ℤ))) ^ i = a ^ i * z ^ (u * i * (k : ℤ)) := by
      rw [(hza.symm.zpow_right _).mul_zpow, ← zpow_mul, mul_assoc, mul_comm (k : ℤ) i, ← mul_assoc]
    exact (eq_mul_inv_iff_mul_eq.mp (hci.trans hpow_az).symm).symm
  induction n with
  | zero => simp
  | succ n ih =>
    have hchoose : ((n + 1).choose 2 : ℤ) = (n.choose 2 : ℤ) + (n : ℤ) := by
      rw [Nat.choose_succ_succ n 1, Nat.choose_one_right, Nat.cast_add, add_comm]
    calc (a ^ i * b ^ j) ^ (n + 1)
        = (a ^ i * b ^ j) ^ n * (a ^ i * b ^ j) := pow_succ _ n
      _ = a ^ ((n : ℤ) * i) * z ^ (u * i * (j : ℤ) * (n.choose 2 : ℤ)) *
            (b ^ (n * j) * a ^ i) * b ^ j := by rw [ih]; group
      _ = a ^ ((n : ℤ) * i) * z ^ (u * i * (j : ℤ) * (n.choose 2 : ℤ)) *
            (a ^ i * z ^ (u * i * ((n * j : ℕ) : ℤ)) * b ^ (n * j)) * b ^ j := by rw [hmove]
      _ = a ^ ((n : ℤ) * i) * a ^ i *
            (z ^ (u * i * (j : ℤ) * (n.choose 2 : ℤ)) * z ^ (u * i * ((n * j : ℕ) : ℤ))) *
            (b ^ (n * j) * b ^ j) := by
          have hcomm_za : Commute (z ^ (u * i * (j : ℤ) * (n.choose 2 : ℤ))) (a ^ i) :=
            (hza.zpow_left _).zpow_right _
          calc a ^ ((n : ℤ) * i) * z ^ (u * i * (j : ℤ) * (n.choose 2 : ℤ)) *
                (a ^ i * z ^ (u * i * ((n * j : ℕ) : ℤ)) * b ^ (n * j)) * b ^ j
              = a ^ ((n : ℤ) * i) *
                  (z ^ (u * i * (j : ℤ) * (n.choose 2 : ℤ)) * a ^ i) *
                  z ^ (u * i * ((n * j : ℕ) : ℤ)) * (b ^ (n * j) * b ^ j) := by group
            _ = a ^ ((n : ℤ) * i) *
                  (a ^ i * z ^ (u * i * (j : ℤ) * (n.choose 2 : ℤ))) *
                  z ^ (u * i * ((n * j : ℕ) : ℤ)) * (b ^ (n * j) * b ^ j) := by rw [hcomm_za.eq]
            _ = _ := by group
      _ = a ^ (((n + 1 : ℕ) : ℤ) * i) *
            z ^ (u * i * (j : ℤ) * ((n + 1).choose 2 : ℤ)) * b ^ ((n + 1) * j) := by
          rw [← zpow_add, ← zpow_add, ← pow_add, hchoose]
          congr 2 <;> [congr 1; congr 1; skip] <;> [push_cast; push_cast; skip] <;> ring

private lemma commute_pow_pred_of_conj {p m : ℕ} (hm : 2 ≤ m) {G : Type*} [Group G] {a c : G}
    (ha_ord : orderOf a = p ^ m) {u : ℤ} (hconj : c * a * c⁻¹ = a ^ (1 + u * (p : ℤ) ^ (m - 1))) :
    Commute (a ^ (p ^ (m - 1))) c := by
  have hcz : c * a ^ (p ^ (m - 1)) * c⁻¹ = a ^ (p ^ (m - 1)) := by
    rw [← conj_pow, hconj, ← zpow_natCast, ← zpow_mul]
    have hexp : (1 + u * (p : ℤ) ^ (m - 1)) * ((p ^ (m - 1) : ℕ) : ℤ) =
        ((p ^ (m - 1) : ℕ) : ℤ) + ((p ^ m : ℕ) : ℤ) * (u * (p : ℤ) ^ (m - 2)) := by
      push_cast
      have hmul : (u * (p : ℤ) ^ (m - 1)) * (p : ℤ) ^ (m - 1) =
          (p : ℤ) ^ m * (u * (p : ℤ) ^ (m - 2)) := by
        have hadd : (p : ℤ) ^ (m - 1) * (p : ℤ) ^ (m - 1) = (p : ℤ) ^ m * (p : ℤ) ^ (m - 2) := by
          rw [← pow_add, ← pow_add]; congr 1; omega
        calc (u * (p : ℤ) ^ (m - 1)) * (p : ℤ) ^ (m - 1)
            = u * ((p : ℤ) ^ (m - 1) * (p : ℤ) ^ (m - 1)) := by ring
          _ = u * ((p : ℤ) ^ m * (p : ℤ) ^ (m - 2)) := by rw [hadd]
          _ = (p : ℤ) ^ m * (u * (p : ℤ) ^ (m - 2)) := by ring
      linarith
    have hpow_pm : a ^ ((p ^ m : ℕ) : ℤ) = 1 := by
      rw [zpow_natCast, ← ha_ord, pow_orderOf_eq_one]
    rw [hexp, zpow_add, zpow_mul, hpow_pm, one_zpow, mul_one, zpow_natCast]
  exact eq_mul_inv_iff_mul_eq.mp hcz.symm

private lemma not_forall_normal_abelian_isCyclic_of_mod_step {p m : ℕ} [hp : Fact p.Prime]
    {G : Type*} [Group G] [Finite G] (hm : 2 ≤ m) (hpm : 2 < p ∨ (p = 2 ∧ 3 ≤ m))
    {A : Subgroup G} [hAnorm : A.Normal] {a c : G} (hA_eq : A = Subgroup.zpowers a)
    (ha_ord : orderOf a = p ^ m) (hc_notMem : c ∉ A) (hcp : c ^ p = 1) {u : ℤ}
    (hconj : c * a * c⁻¹ = a ^ (1 + u * (p : ℤ) ^ (m - 1)))
    (hBnorm : (A ⊔ Subgroup.zpowers c).Normal) :
    ¬ ∀ E : Subgroup G, E.Normal → IsMulCommutative E → IsCyclic E := by
  classical
  intro hAb
  let z : G := a ^ (p ^ (m - 1))
  have hz_ord : orderOf z = p := by
    rw [orderOf_pow, ha_ord, Nat.gcd_eq_right (pow_dvd_pow p (by omega : m - 1 ≤ m)),
      Nat.pow_div (by omega) hp.out.pos, show m - (m - 1) = 1 by omega, pow_one]
  have hzp : z ^ p = 1 := hz_ord ▸ pow_orderOf_eq_one z
  have hza : Commute z a := (Commute.refl a).pow_left _
  have hconj_z : c * a * c⁻¹ = a * z ^ u := by
    rw [hconj, zpow_add, zpow_one, mul_comm u, zpow_mul]
    have hz_eq : a ^ ((p : ℤ) ^ (m - 1)) = z := by
      change a ^ (((p ^ (m - 1) : ℕ) : ℤ)) = a ^ (p ^ (m - 1))
      rw [zpow_natCast]
    rw [hz_eq]
  have hzc : Commute z c := commute_pow_pred_of_conj hm ha_ord hconj
  let B : Subgroup G := A ⊔ Subgroup.zpowers c
  let E : Subgroup G := Subgroup.zpowers z ⊔ Subgroup.zpowers c
  have hzA : z ∈ A := by rw [hA_eq]; exact Subgroup.npow_mem_zpowers a _
  have hEB : E ≤ B := sup_le_sup (Subgroup.zpowers_le.mpr hzA) le_rfl
  have hE_carrier : ∀ x : G, x ∈ E ↔ ∃ i j : ℤ, x = z ^ i * c ^ j := by
    let S : Subgroup G :=
      { carrier := { x : G | ∃ i j : ℤ, x = z ^ i * c ^ j }
        one_mem' := ⟨0, 0, by simp⟩
        mul_mem' := fun ⟨i₁, j₁, h₁⟩ ⟨i₂, j₂, h₂⟩ ↦ ⟨i₁ + i₂, j₁ + j₂, by
          rw [h₁, h₂, zpow_add, zpow_add]
          have hc' : Commute (c ^ j₁) (z ^ i₂) := (hzc.symm.zpow_left j₁).zpow_right i₂
          calc (z ^ i₁ * c ^ j₁) * (z ^ i₂ * c ^ j₂)
              = z ^ i₁ * (c ^ j₁ * z ^ i₂) * c ^ j₂ := by group
            _ = z ^ i₁ * (z ^ i₂ * c ^ j₁) * c ^ j₂ := by rw [hc'.eq]
            _ = (z ^ i₁ * z ^ i₂) * (c ^ j₁ * c ^ j₂) := by group⟩
        inv_mem' := fun ⟨i, j, h⟩ ↦ ⟨-i, -j, by
          rw [h, mul_inv_rev, ← zpow_neg, ← zpow_neg, ((hzc.zpow_left (-i)).zpow_right (-j)).eq]⟩ }
    have hES : E = S := le_antisymm
      (sup_le (Subgroup.zpowers_le.mpr ⟨1, 0, by simp⟩) (Subgroup.zpowers_le.mpr ⟨0, 1, by simp⟩))
      (fun x ⟨i, j, hx⟩ ↦ hx ▸ Subgroup.mul_mem_sup
        (Subgroup.zpow_mem_zpowers z i) (Subgroup.zpow_mem_zpowers c j))
    intro x
    exact Iff.of_eq (congrArg (x ∈ ·) (congrArg SetLike.coe hES))
  have hEcomm : IsMulCommutative E :=
    ⟨⟨fun ⟨x₁, hx₁⟩ ⟨x₂, hx₂⟩ ↦ Subtype.ext <| by
      obtain ⟨i₁, j₁, rfl⟩ := (hE_carrier x₁).mp hx₁
      obtain ⟨i₂, j₂, rfl⟩ := (hE_carrier x₂).mp hx₂
      have hc₁ : Commute (z ^ i₁ * c ^ j₁) (z ^ i₂) :=
        Commute.mul_left (Commute.zpow_zpow_self z i₁ i₂) ((hzc.symm.zpow_left j₁).zpow_right i₂)
      have hc₂ : Commute (z ^ i₁ * c ^ j₁) (c ^ j₂) :=
        Commute.mul_left ((hzc.zpow_left i₁).zpow_right j₂) (Commute.zpow_zpow_self c j₁ j₂)
      exact (hc₁.mul_right hc₂).eq⟩⟩
  have hE_exp : ∀ x ∈ E, x ^ p = 1 := by
    intro x hx
    obtain ⟨i, j, rfl⟩ := (hE_carrier x).mp hx
    rw [((hzc.zpow_left i).zpow_right j).mul_pow, ← zpow_natCast, ← zpow_mul, mul_comm i,
      zpow_mul, zpow_natCast, hzp, one_zpow, one_mul, ← zpow_natCast, ← zpow_mul, mul_comm j,
      zpow_mul, zpow_natCast, hcp, one_zpow]
  have hE_iff : ∀ x : G, x ∈ E ↔ x ∈ B ∧ x ^ p = 1 := by
    intro x
    refine ⟨fun hx ↦ ⟨hEB hx, hE_exp x hx⟩, fun ⟨hxB, hxp⟩ ↦ ?_⟩
    have hx_mul : x ∈ (A : Set G) * (Subgroup.zpowers c : Set G) := by
      have hsup : (B : Set G) = (A : Set G) * (Subgroup.zpowers c : Set G) :=
        Subgroup.normal_mul A (Subgroup.zpowers c)
      rwa [← hsup]
    obtain ⟨a', ha', c', hc', rfl⟩ := Set.mem_mul.mp hx_mul
    rw [hA_eq] at ha'
    obtain ⟨i, rfl⟩ := Subgroup.mem_zpowers_iff.mp ha'
    obtain ⟨j₀, rfl⟩ := Subgroup.mem_zpowers_iff.mp hc'
    let j : ℕ := (j₀ % (p : ℤ)).toNat
    have hj_eq : c ^ j₀ = c ^ j := by
      have hp_pos : (0 : ℤ) < p := by exact_mod_cast hp.out.pos
      have hmod := Int.emod_add_mul_ediv j₀ p
      have hnn : 0 ≤ j₀ % (p : ℤ) := Int.emod_nonneg j₀ hp_pos.ne'
      conv_lhs => rw [← hmod, zpow_add, zpow_mul, zpow_natCast, hcp, one_zpow, mul_one]
      rw [← Int.toNat_of_nonneg hnn, zpow_natCast]
    rw [hj_eq] at hxp ⊢
    rw [pow_zpow_mul_pow_of_central_commutator hza hzc hconj_z i j p, pow_mul, hcp, one_pow,
      mul_one] at hxp
    have ha_pow : a ^ ((p : ℤ) * i + ((p ^ (m - 1) : ℕ) : ℤ) *
        (u * i * (j : ℤ) * (p.choose 2 : ℤ))) = 1 := by
      have hz_eq : z ^ (u * i * (j : ℤ) * (p.choose 2 : ℤ)) =
          a ^ (((p ^ (m - 1) : ℕ) : ℤ) * (u * i * (j : ℤ) * (p.choose 2 : ℤ))) := by
        calc z ^ (u * i * (j : ℤ) * (p.choose 2 : ℤ))
            = (a ^ ((p ^ (m - 1) : ℕ) : ℤ)) ^ (u * i * (j : ℤ) * (p.choose 2 : ℤ)) := by
                rw [zpow_natCast]
          _ = a ^ (((p ^ (m - 1) : ℕ) : ℤ) * (u * i * (j : ℤ) * (p.choose 2 : ℤ))) := by
                rw [← zpow_mul]
      rwa [zpow_add, ← hz_eq]
    have hdvd_tot : ((p ^ m : ℕ) : ℤ) ∣ (p : ℤ) * i + ((p ^ (m - 1) : ℕ) : ℤ) *
        (u * i * (j : ℤ) * (p.choose 2 : ℤ)) :=
      ha_ord ▸ orderOf_dvd_iff_zpow_eq_one.mpr ha_pow
    have hdvd_i : ((p ^ (m - 1) : ℕ) : ℤ) ∣ i := by
      rcases hpm with hp_gt2 | ⟨hp2, hm3⟩
      · obtain ⟨q, hq⟩ : (p : ℤ) ∣ (p.choose 2 : ℤ) :=
          by exact_mod_cast hp.out.dvd_choose_self (by omega) (by omega)
        have hdvd_sec : ((p ^ m : ℕ) : ℤ) ∣ ((p ^ (m - 1) : ℕ) : ℤ) *
            (u * i * (j : ℤ) * (p.choose 2 : ℤ)) := ⟨u * i * (j : ℤ) * q, by
          rw [hq]; push_cast
          rw [show (p : ℤ) ^ m = (p : ℤ) ^ (m - 1) * p by rw [← pow_succ]; congr 1; omega]; ring⟩
        obtain ⟨r, hr⟩ := (dvd_add_left hdvd_sec).mp hdvd_tot
        refine ⟨r, ?_⟩
        refine mul_left_cancel₀ (by exact_mod_cast hp.out.ne_zero : (p : ℤ) ≠ 0) ?_
        rw [hr]; push_cast
        rw [show (p : ℤ) ^ m = p * (p : ℤ) ^ (m - 1) by rw [← pow_succ']; congr 1; omega]; ring
      · subst hp2
        have h4_tot : (4 : ℤ) ∣ (2 : ℤ) * i + ((2 ^ (m - 1) : ℕ) : ℤ) *
            (u * i * (j : ℤ) * ((2 : ℕ).choose 2 : ℤ)) :=
          dvd_trans (by exact_mod_cast (pow_dvd_pow 2 (by omega : 2 ≤ m))) hdvd_tot
        have h4_sec : (4 : ℤ) ∣ ((2 ^ (m - 1) : ℕ) : ℤ) *
            (u * i * (j : ℤ) * ((2 : ℕ).choose 2 : ℤ)) :=
          dvd_mul_of_dvd_left (by exact_mod_cast (pow_dvd_pow 2 (by omega : 2 ≤ m - 1))) _
        obtain ⟨i', hi'⟩ : (2 : ℤ) ∣ i := by
          obtain ⟨q, hq⟩ := (dvd_add_left h4_sec).mp h4_tot; exact ⟨q, by omega⟩
        have hdvd_sec2 : ((2 ^ m : ℕ) : ℤ) ∣ ((2 ^ (m - 1) : ℕ) : ℤ) *
            (u * i * (j : ℤ) * ((2 : ℕ).choose 2 : ℤ)) :=
          ⟨u * i' * (j : ℤ) * ((2 : ℕ).choose 2 : ℤ), by
            rw [hi']; push_cast
            rw [show (2 : ℤ) ^ m = (2 : ℤ) ^ (m - 1) * 2 by rw [← pow_succ]; congr 1; omega]; ring⟩
        obtain ⟨r, hr⟩ := (dvd_add_left hdvd_sec2).mp hdvd_tot
        refine ⟨r, ?_⟩
        have h2m : ((2 ^ m : ℕ) : ℤ) = 2 * ((2 ^ (m - 1) : ℕ) : ℤ) := by
          push_cast; rw [← pow_succ']; congr 1; omega
        rw [h2m, mul_assoc] at hr
        exact mul_left_cancel₀ (by decide : (2 : ℤ) ≠ 0) hr
    obtain ⟨q, rfl⟩ := hdvd_i
    rw [zpow_mul, zpow_natCast]
    exact (hE_carrier _).mpr ⟨q, j, by rw [zpow_natCast]⟩
  have hEnorm : E.Normal :=
    ⟨fun x hx g ↦ (hE_iff _).mpr ⟨hBnorm.conj_mem x (hEB hx) g, by
      rw [conj_pow, (hE_iff x).mp hx |>.2, mul_one, mul_inv_cancel]⟩⟩
  have hEcyc : IsCyclic E := hAb E hEnorm hEcomm
  obtain ⟨e₀, he₀⟩ := isCyclic_iff_exists_zpowers_eq_top.mp hEcyc
  have he₀_pow : (e₀ : E) ^ p = 1 := Subtype.ext (hE_exp e₀.1 e₀.2)
  have hE_le_p : Nat.card E ≤ p := by
    have hcardE : Nat.card E = orderOf e₀ := by
      rw [← Nat.card_zpowers, he₀, Subgroup.card_top]
    rw [hcardE]
    exact Nat.le_of_dvd hp.out.pos (orderOf_dvd_of_pow_eq_one he₀_pow)
  have hlt : Subgroup.zpowers z < E := lt_of_le_of_ne le_sup_left fun heq ↦
    hc_notMem ((Subgroup.zpowers_le.mpr hzA)
      (heq.symm ▸ (le_sup_right (b := Subgroup.zpowers c) (Subgroup.mem_zpowers c))))
  have hcard_lt : p < Nat.card E := by
    let _ := Fintype.ofFinite G
    rw [← hz_ord, ← Nat.card_zpowers, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    exact Set.card_lt_card (SetLike.coe_ssubset_coe.mpr hlt)
  omega

private lemma exists_selfCentralizing_cyclic_normal {p : ℕ} [hp : Fact p.Prime] {G : Type*}
    [Group G] [Finite G] [Nontrivial G] (hG : IsPGroup p G)
    (hAb : ∀ A : Subgroup G, A.Normal → IsMulCommutative A → IsCyclic A) :
    ∃ (A : Subgroup G) (m : ℕ), A.Normal ∧ IsCyclic A ∧
      Subgroup.centralizer (A : Set G) = A ∧ 1 ≤ m ∧ Nat.card A = p ^ m ∧
      (∀ g₁ g₂ : G, ∃ a ∈ A, g₁ * g₂ * (g₂ * g₁)⁻¹ = a) := by
  obtain ⟨A, hAnorm, hAcomm, hCA⟩ := hG.exists_normal_isMulCommutative_centralizer_eq_self
  have hAcyc : IsCyclic A := hAb A hAnorm hAcomm
  obtain ⟨m, hAm⟩ := (hG.to_subgroup A).exists_card_eq
  have hm1 : 1 ≤ m := by
    by_contra h0; have hm0 : m = 0 := by omega
    rw [hm0, pow_zero] at hAm
    have hAbot : A = ⊥ := Subgroup.card_eq_one.mp hAm
    have htop_eq_bot : (⊤ : Subgroup G) = ⊥ := by
      have h := hCA; rw [hAbot, Subgroup.coe_bot] at h
      exact (Subgroup.centralizer_eq_top_iff_subset.mpr (by simp)).symm.trans h
    exact bot_ne_top htop_eq_bot.symm
  let φ := Subgroup.quotientConjNormalHom A
  have hφ_inj : Function.Injective φ := Subgroup.quotientConjNormalHom_injective hCA
  let eAut := IsCyclic.mulAutMulEquiv A
  have hcomm_mod : ∀ g₁ g₂ : G, ∃ a ∈ A, g₁ * g₂ * (g₂ * g₁)⁻¹ = a := by
    intro g₁ g₂
    have hq : (g₁ : G ⧸ A) * (g₂ : G ⧸ A) = (g₂ : G ⧸ A) * (g₁ : G ⧸ A) :=
      hφ_inj (eAut.injective (by rw [map_mul, map_mul, mul_comm, ← map_mul, ← map_mul]))
    have hdiv : (g₂ * g₁) * (g₁ * g₂)⁻¹ ∈ A := by
      have h1 : ((g₂ * g₁ : G) : G ⧸ A) = ((g₁ * g₂ : G) : G ⧸ A) := hq.symm
      simpa [div_eq_mul_inv] using QuotientGroup.eq_iff_div_mem.mp h1
    exact ⟨g₁ * g₂ * (g₂ * g₁)⁻¹, by simpa [mul_inv_rev, mul_assoc] using inv_mem hdiv, rfl⟩
  exact ⟨A, m, hAnorm, hAcyc, hCA, hm1, hAm, hcomm_mod⟩

private lemma normal_sup_zpowers_of_comm_mod {G : Type*} [Group G] {A : Subgroup G}
    [hAnorm : A.Normal] (hcomm : ∀ g₁ g₂ : G, ∃ a ∈ A, g₁ * g₂ * (g₂ * g₁)⁻¹ = a)
    {a₀ : A} {k : ℤ} {b : G} :
    (A ⊔ Subgroup.zpowers (a₀.1 ^ k * b)).Normal := by
  let c : G := a₀.1 ^ k * b
  have hmul : ((A ⊔ Subgroup.zpowers c : Subgroup G) : Set G) =
      (A : Set G) * (Subgroup.zpowers c : Set G) := Subgroup.normal_mul A (Subgroup.zpowers c)
  refine ⟨fun x hx g ↦ ?_⟩
  have hx_mul : x ∈ (A : Set G) * (Subgroup.zpowers c : Set G) := hmul ▸ hx
  obtain ⟨u, huA, v, hv, rfl⟩ := Set.mem_mul.mp hx_mul
  obtain ⟨r, rfl⟩ := Subgroup.mem_zpowers_iff.mp hv
  have hconj_v : g * c ^ r * g⁻¹ ∈ A ⊔ Subgroup.zpowers c := by
    obtain ⟨w, hwA, hw⟩ := hcomm g (c ^ r)
    have hEq : g * c ^ r * g⁻¹ = w * c ^ r := by
      calc g * c ^ r * g⁻¹ = (g * c ^ r * (c ^ r * g)⁻¹) * c ^ r := by group
        _ = w * c ^ r := by rw [hw]
    rw [hEq]
    exact Subgroup.mul_mem_sup hwA (Subgroup.zpow_mem_zpowers c r)
  have hEq : g * (u * c ^ r) * g⁻¹ = (g * u * g⁻¹) * (g * c ^ r * g⁻¹) := by group
  rw [hEq]
  exact mul_mem ((le_sup_left : A ≤ A ⊔ Subgroup.zpowers c) (hAnorm.conj_mem u huA g)) hconj_v

/-- For an odd prime $p > 2$, every finite nontrivial $p$-group whose normal abelian subgroups are
all cyclic is itself cyclic. -/
theorem isCyclic_of_isPGroup_odd_of_forall_normal_abelian_isCyclic {p : ℕ} [hp : Fact p.Prime]
    (hp_odd : 2 < p) {G : Type*} [Group G] [Finite G] [Nontrivial G] (hG : IsPGroup p G)
    (hAb : ∀ A : Subgroup G, A.Normal → IsMulCommutative A → IsCyclic A) : IsCyclic G := by
  obtain ⟨A, m, hAnorm, hAcyc, hCA, hm1, hAm, hcomm_mod⟩ :=
    exists_selfCentralizing_cyclic_normal hG hAb
  by_cases htop : A = ⊤
  · let e : A ≃* G := (MulEquiv.subgroupCongr htop).trans Subgroup.topEquiv
    exact isCyclic_of_surjective e e.surjective
  · exfalso
    have hQnt : Nontrivial (G ⧸ A) := QuotientGroup.nontrivial_iff.mpr htop
    have hm2 : 2 ≤ m := by
      by_contra hlt; have hm_eq : m = 1 := by omega
      have hdvd := Subgroup.natCard_quotient_dvd_natCard_mulAut_of_centralizer_eq_self hCA
      rw [IsCyclic.card_mulAut, hAm, hm_eq, pow_one, Nat.totient_prime hp.out] at hdvd
      obtain ⟨r, hr⟩ := (hG.to_quotient A).exists_card_eq; rw [hr] at hdvd
      have hcop : Nat.Coprime (p ^ r) (p - 1) := by
        refine ((Nat.Prime.coprime_iff_not_dvd hp.out).mpr fun hd ↦ ?_).pow_left r
        have := Nat.le_of_dvd (by omega : 0 < p - 1) hd; omega
      have h1 : p ^ r = 1 := Nat.eq_one_of_dvd_one (hcop.dvd_of_dvd_mul_right (by simpa using hdvd))
      have : Subsingleton (G ⧸ A) := (Nat.card_eq_one_iff_unique.mp (hr.trans h1)).1
      exact not_nontrivial (G ⧸ A) hQnt
    obtain ⟨q, hq_ord⟩ := exists_prime_orderOf_dvd_card' (G := G ⧸ A) p
      ((hG.to_quotient A).card_eq_or_dvd.resolve_left Finite.one_lt_card.ne')
    obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective q
    have hb_notMem : b ∉ A := fun h ↦ by
      rw [(QuotientGroup.eq_one_iff b).mpr h, orderOf_one] at hq_ord
      exact hp.out.ne_one hq_ord.symm
    have hbp_mem : b ^ p ∈ A := by
      rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_pow, ← hq_ord, pow_orderOf_eq_one]
    obtain ⟨a₀, ha₀⟩ := isCyclic_iff_exists_zpowers_eq_top.mp hAcyc
    let a : G := a₀.1
    have hA_eq : A = Subgroup.zpowers a := by
      ext g; refine ⟨fun hg ↦ ?_, fun hg ↦ Subgroup.zpowers_le.mpr a₀.2 hg⟩
      obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp (ha₀.symm ▸ Subgroup.mem_top (⟨g, hg⟩ : A))
      exact Subgroup.mem_zpowers_iff.mpr ⟨k, congrArg Subtype.val hk⟩
    have ha_ord : orderOf a = p ^ m := by rw [← Nat.card_zpowers, ← hA_eq, hAm]
    obtain ⟨r, hr⟩ := Subgroup.mem_zpowers_iff.mp (hA_eq ▸ hAnorm.conj_mem a a₀.2 b)
    have hconj_b : b * a * b⁻¹ = a ^ r := hr.symm
    have hconj_pow : ∀ n : ℕ, b ^ n * a * (b ^ n)⁻¹ = a ^ (r ^ n) := fun n ↦ by
      induction n with
      | zero => simp
      | succ n ih =>
        calc b ^ (n + 1) * a * (b ^ (n + 1))⁻¹
            = b * (b ^ n * a * (b ^ n)⁻¹) * b⁻¹ := by rw [pow_succ', mul_inv_rev]; group
          _ = (b * a * b⁻¹) ^ (r ^ n) := by rw [ih, conj_zpow]
          _ = a ^ (r ^ (n + 1)) := by rw [hconj_b, ← zpow_mul, pow_succ']
    have hrp_dvd : ((p : ℤ) ^ m) ∣ r ^ p - 1 := by
      have hcomm_bp : b ^ p * a * (b ^ p)⁻¹ = a := by
        obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp (hA_eq ▸ hbp_mem); rw [← hk]; group
      have h1 : a ^ (r ^ p - 1) = 1 := by
        rw [zpow_sub, zpow_one, ← hconj_pow p, hcomm_bp, mul_inv_cancel]
      simpa [ha_ord] using orderOf_dvd_iff_zpow_eq_one.mpr h1
    obtain ⟨u, hu⟩ := prime_pow_pred_dvd_sub_one_of_odd hp_odd hm1 hrp_dvd
    have hr_eq : r = 1 + u * (p : ℤ) ^ (m - 1) := by linarith
    have hu_ndvd : ¬ (p : ℤ) ∣ u := by
      rintro ⟨u', rfl⟩
      have hpm_dvd : ((p ^ m : ℕ) : ℤ) ∣ r - 1 := ⟨u', by
        rw [hu]; push_cast
        rw [show (p : ℤ) ^ m = (p : ℤ) * (p : ℤ) ^ (m - 1) by rw [← pow_succ']; congr 1; omega]
        ring⟩
      obtain ⟨d, hd⟩ := hpm_dvd
      have hfix : b * a * b⁻¹ = a := by
        calc b * a * b⁻¹ = a ^ (1 + (r - 1)) := by rw [hconj_b]; congr 1; ring
          _ = a * (a ^ (p ^ m)) ^ d := by rw [zpow_add, zpow_one, hd, zpow_mul, zpow_natCast]
          _ = a := by rw [← ha_ord, pow_orderOf_eq_one, one_zpow, mul_one]
      have hb_cent : b ∈ Subgroup.centralizer (A : Set G) := by
        rw [Subgroup.mem_centralizer_iff, hA_eq]; intro y hy
        obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hy
        have hca : Commute a b := eq_mul_inv_iff_mul_eq.mp hfix.symm
        exact hca.zpow_left k
      exact hb_notMem (hCA ▸ hb_cent)
    obtain ⟨s, hs⟩ := Subgroup.mem_zpowers_iff.mp (hA_eq ▸ hbp_mem)
    have hbp_eq : b ^ p = a ^ s := hs.symm
    have hp_dvd_s : (p : ℤ) ∣ s := by
      have hbs : b * a ^ s * b⁻¹ = a ^ s := by rw [← hbp_eq]; group
      have h1 : a ^ (s * (r - 1)) = 1 := by
        calc a ^ (s * (r - 1)) = (b * a * b⁻¹) ^ s * (a ^ s)⁻¹ := by
              rw [hconj_b, mul_sub, mul_one, zpow_sub, mul_comm s r, zpow_mul]
          _ = 1 := by rw [conj_zpow, hbs, mul_inv_cancel]
      have hdvd : ((p : ℤ) ^ m) ∣ s * (u * (p : ℤ) ^ (m - 1)) := by
        have h2 := orderOf_dvd_iff_zpow_eq_one.mpr h1
        rwa [ha_ord, Nat.cast_pow, hu, mul_comm ((p : ℤ) ^ (m - 1)) u] at h2
      obtain ⟨d, hd⟩ := hdvd
      have hsu : (p : ℤ) ∣ s * u := ⟨d, by
        have hpne : (p : ℤ) ^ (m - 1) ≠ 0 := pow_ne_zero _ (by exact_mod_cast hp.out.ne_zero)
        refine mul_right_cancel₀ hpne ?_
        calc s * u * (p : ℤ) ^ (m - 1) = s * (u * (p : ℤ) ^ (m - 1)) := by ring
          _ = (p : ℤ) ^ m * d := hd
          _ = (p : ℤ) * d * (p : ℤ) ^ (m - 1) := by
              rw [show (p : ℤ) ^ m = (p : ℤ) * (p : ℤ) ^ (m - 1) by
                rw [← pow_succ']; congr 1; omega]; ring⟩
      exact ((Int.prime_iff_natAbs_prime.mpr (by simpa using hp.out)).dvd_or_dvd hsu).resolve_right
        hu_ndvd
    obtain ⟨t, ht⟩ := hp_dvd_s
    let c : G := a ^ (-t) * b
    have hc_notMem : c ∉ A := fun hcA ↦ by
      have hbA : a₀.1 ^ t * c ∈ A := mul_mem (A.zpow_mem a₀.2 t) hcA
      exact hb_notMem (by simpa [c, a, ← mul_assoc, ← zpow_add] using hbA)
    have hconj_c : c * a * c⁻¹ = a ^ (1 + u * (p : ℤ) ^ (m - 1)) := by
      calc (a ^ (-t) * b) * a * (a ^ (-t) * b)⁻¹
          = a ^ (-t) * (b * a * b⁻¹) * a ^ t := by group
        _ = a ^ (-t) * a ^ r * a ^ t := by rw [hconj_b]
        _ = a ^ r := by rw [← zpow_add, ← zpow_add]; congr 1; ring
        _ = a ^ (1 + u * (p : ℤ) ^ (m - 1)) := by rw [hr_eq]
    let z : G := a ^ (p ^ (m - 1))
    have hzp : z ^ p = 1 := by
      rw [← pow_mul, ← pow_succ, show m - 1 + 1 = m by omega, ← ha_ord, pow_orderOf_eq_one]
    have hza : Commute z a := (Commute.refl a).pow_left _
    have hzb : Commute z b := commute_pow_pred_of_conj hm2 ha_ord (hr_eq ▸ hconj_b)
    have hconj_bz : b * a * b⁻¹ = a * z ^ u := by
      rw [hconj_b, hr_eq, zpow_add, zpow_one, mul_comm u, zpow_mul]
      have hz_eq : a ^ ((p : ℤ) ^ (m - 1)) = z := by
        change a ^ (((p ^ (m - 1) : ℕ) : ℤ)) = a ^ (p ^ (m - 1))
        rw [zpow_natCast]
      rw [hz_eq]
    have hcp : c ^ p = 1 := by
      have hpow := pow_zpow_mul_pow_of_central_commutator hza hzb hconj_bz (-t) 1 p
      rw [pow_one, mul_one] at hpow
      obtain ⟨q, hq⟩ : (p : ℤ) ∣ (p.choose 2 : ℤ) :=
        by exact_mod_cast hp.out.dvd_choose_self (by omega) (by omega)
      have hz_vanish : z ^ (u * (-t) * (1 : ℤ) * (p.choose 2 : ℤ)) = 1 := by
        rw [hq, show u * (-t) * (1 : ℤ) * ((p : ℤ) * q) = (p : ℤ) * (u * -t * q) by ring,
          zpow_mul, zpow_natCast, hzp, one_zpow]
      change (a ^ (-t) * b) ^ p = 1
      rw [hpow]
      have hz1 : z ^ (u * -t * ↑(1 : ℕ) * ↑(p.choose 2)) = 1 := by simpa using hz_vanish
      rw [hz1, mul_one, hbp_eq, ht, ← zpow_add, show (p : ℤ) * -t + p * t = 0 by ring, zpow_zero]
    have hBnorm : (A ⊔ Subgroup.zpowers c).Normal := normal_sup_zpowers_of_comm_mod hcomm_mod
    exact not_forall_normal_abelian_isCyclic_of_mod_step hm2 (Or.inl hp_odd) hA_eq ha_ord
      hc_notMem hcp hconj_c hBnorm hAb

/-- Every finite nontrivial $2$-group whose normal abelian subgroups are all cyclic possesses a
cyclic subgroup of index $2$. -/
theorem exists_isCyclic_index_two_of_isPGroup_two {G : Type*}
    [Group G] [Finite G] [Nontrivial G] (hG : IsPGroup 2 G)
    (hAb : ∀ A : Subgroup G, A.Normal → IsMulCommutative A → IsCyclic A) :
    ∃ A : Subgroup G, IsCyclic A ∧ A.index = 2 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨A, m, hAnorm, hAcyc, hCA, hm1, hAm, hcomm_mod⟩ :=
    exists_selfCentralizing_cyclic_normal hG hAb
  by_cases htop : A = ⊤
  · let etop : A ≃* G := (MulEquiv.subgroupCongr htop).trans Subgroup.topEquiv
    have hGcyc : IsCyclic G := isCyclic_of_surjective etop etop.surjective
    have hGcard : Nat.card G = 2 ^ m := (Nat.card_congr etop.symm.toEquiv).trans hAm
    obtain ⟨g₀, hg₀⟩ := isCyclic_iff_exists_zpowers_eq_top.mp hGcyc
    have hg₀_ord : orderOf g₀ = 2 ^ m := by rw [← Nat.card_zpowers, hg₀, Subgroup.card_top, hGcard]
    let H : Subgroup G := Subgroup.zpowers (g₀ ^ 2)
    refine ⟨H, inferInstance, ?_⟩
    have hHcard : Nat.card H = 2 ^ (m - 1) := by
      rw [Nat.card_zpowers, orderOf_pow, hg₀_ord,
        Nat.gcd_eq_right (dvd_pow_self 2 (by omega : m ≠ 0)),
        show 2 ^ m / 2 = 2 ^ (m - 1) by
          conv_lhs => rw [← Nat.sub_add_cancel hm1, pow_succ]
          exact Nat.mul_div_cancel _ (by decide)]
    have hmul := H.card_mul_index
    rw [hHcard, hGcard, show 2 ^ m = 2 ^ (m - 1) * 2 by rw [← pow_succ]; congr 1; omega] at hmul
    exact Nat.eq_of_mul_eq_mul_left (by positivity) hmul
  · refine ⟨A, hAcyc, ?_⟩
    have hQnt : Nontrivial (G ⧸ A) := QuotientGroup.nontrivial_iff.mpr htop
    have h1_lt_Q : 1 < Nat.card (G ⧸ A) := Finite.one_lt_card
    have hm2 : 2 ≤ m := by
      by_contra hlt; have hm_eq : m = 1 := by omega
      have hdvd := Subgroup.natCard_quotient_dvd_natCard_mulAut_of_centralizer_eq_self hCA
      rw [IsCyclic.card_mulAut, hAm, hm_eq] at hdvd
      have hle1 := Nat.le_of_dvd (by decide) (by simpa using hdvd : Nat.card (G ⧸ A) ∣ 1)
      omega
    by_cases hm_eq2 : m = 2
    · have hdvd := Subgroup.natCard_quotient_dvd_natCard_mulAut_of_centralizer_eq_self hCA
      rw [IsCyclic.card_mulAut, hAm, hm_eq2, show Nat.totient (2 ^ 2) = 2 by decide] at hdvd
      have hle2 : Nat.card (G ⧸ A) ≤ 2 := Nat.le_of_dvd (by decide) hdvd
      rw [Subgroup.index_eq_card]; omega
    · have hm3 : 3 ≤ m := by omega
      let eZ : Multiplicative (ZMod (2 ^ m)) ≃* A := hAm ▸ zmodCyclicMulEquiv hAcyc
      let a₀ : A := eZ (Multiplicative.ofAdd 1)
      let a : G := a₀.1
      have ha₀_zpow : ∀ z : ℤ, a₀ ^ z = eZ (Multiplicative.ofAdd (z : ZMod (2 ^ m))) := fun z ↦ by
        have h1 : (Multiplicative.ofAdd (1 : ZMod (2 ^ m))) ^ z =
            Multiplicative.ofAdd (z : ZMod (2 ^ m)) := by
          change Multiplicative.ofAdd (z • (1 : ZMod (2 ^ m))) = _; simp
        rw [← map_zpow, h1]
      have hA_eq : A = Subgroup.zpowers a := by
        ext g; refine ⟨fun hg ↦ ?_, fun hg ↦ Subgroup.zpowers_le.mpr a₀.2 hg⟩
        obtain ⟨z, hz⟩ := ZMod.intCast_surjective (Multiplicative.toAdd (eZ.symm ⟨g, hg⟩))
        refine Subgroup.mem_zpowers_iff.mpr ⟨z, ?_⟩
        have hsub : a₀ ^ z = ⟨g, hg⟩ := by rw [ha₀_zpow, hz, ofAdd_toAdd, eZ.apply_symm_apply]
        exact congrArg Subtype.val hsub
      have ha_ord : orderOf a = 2 ^ m := by rw [← Nat.card_zpowers, ← hA_eq, hAm]
      let toZMod : MulAut A → ZMod (2 ^ m) := fun α ↦ Multiplicative.toAdd (eZ.symm (α a₀))
      have htoZMod_spec : ∀ (α : MulAut A) (z : ℤ),
          eZ.symm (α (a₀ ^ z)) = Multiplicative.ofAdd (toZMod α * (z : ZMod (2 ^ m))) := by
        intro α z
        have hαa₀ : α a₀ = a₀ ^ (ZMod.cast (toZMod α) : ℤ) := by
          rw [ha₀_zpow, ZMod.intCast_zmod_cast, ofAdd_toAdd, eZ.apply_symm_apply]
        rw [map_zpow, hαa₀, ← zpow_mul, ha₀_zpow, Int.cast_mul, ZMod.intCast_zmod_cast,
          eZ.symm_apply_apply]
      have htoZMod_mul : ∀ α β : MulAut A, toZMod (α * β) = toZMod α * toZMod β := by
        intro α β
        have hβ : β a₀ = a₀ ^ (ZMod.cast (toZMod β) : ℤ) := by
          rw [ha₀_zpow, ZMod.intCast_zmod_cast, ofAdd_toAdd, eZ.apply_symm_apply]
        change Multiplicative.toAdd (eZ.symm (α (β a₀))) = _
        rw [hβ, htoZMod_spec, toAdd_ofAdd, ZMod.intCast_zmod_cast]
      let autUnits : MulAut A →* (ZMod (2 ^ m))ˣ :=
        { toFun := fun α ↦
            { val := toZMod α
              inv := toZMod α⁻¹
              val_inv := by rw [← htoZMod_mul, mul_inv_cancel]; simp [toZMod, a₀]
              inv_val := by rw [← htoZMod_mul, inv_mul_cancel]; simp [toZMod, a₀] }
          map_one' := Units.ext (by simp [toZMod, a₀])
          map_mul' := fun α β ↦ Units.ext (htoZMod_mul α β) }
      have haut_inj : Function.Injective autUnits := by
        intro α β hαβ
        have heq : toZMod α = toZMod β := congrArg Units.val hαβ
        ext x
        obtain ⟨z, hz⟩ := ZMod.intCast_surjective (Multiplicative.toAdd (eZ.symm x))
        have hx : x = a₀ ^ z := by rw [ha₀_zpow, hz, ofAdd_toAdd, eZ.apply_symm_apply]
        rw [hx]
        exact congrArg Subtype.val (eZ.symm.injective (by rw [htoZMod_spec, htoZMod_spec, heq]))
      let ψ : G ⧸ A →* (ZMod (2 ^ m))ˣ := autUnits.comp (Subgroup.quotientConjNormalHom A)
      have hψ_inj : Function.Injective ψ :=
        haut_inj.comp (Subgroup.quotientConjNormalHom_injective hCA)
      have hψ_conj : ∀ g : G, g * a * g⁻¹ =
          a ^ (ZMod.cast ((ψ (g : G ⧸ A) : (ZMod (2 ^ m))ˣ) : ZMod (2 ^ m)) : ℤ) := by
        intro g
        have h1 : (Subgroup.quotientConjNormalHom A (g : G ⧸ A)) a₀ =
            a₀ ^ (ZMod.cast (toZMod (Subgroup.quotientConjNormalHom A (g : G ⧸ A))) : ℤ) := by
          rw [ha₀_zpow, ZMod.intCast_zmod_cast, ofAdd_toAdd, eZ.apply_symm_apply]
        have hlhs : ((Subgroup.quotientConjNormalHom A (g : G ⧸ A) a₀ : A) : G) = g * a * g⁻¹ := by
          rw [Subgroup.quotientConjNormalHom_mk]; rfl
        have hrhs : ((a₀ ^ (ZMod.cast
            (toZMod (Subgroup.quotientConjNormalHom A (g : G ⧸ A))) : ℤ) : A) : G) =
            a ^ (ZMod.cast ((ψ (g : G ⧸ A) : (ZMod (2 ^ m))ˣ) : ZMod (2 ^ m)) : ℤ) := rfl
        exact hlhs.symm.trans ((congrArg Subtype.val h1).trans hrhs)
      have hno_half : ∀ q : G ⧸ A,
          ((ψ q : (ZMod (2 ^ m))ˣ) : ZMod (2 ^ m)) ≠ (2 : ZMod (2 ^ m)) ^ (m - 1) + 1 := by
        intro q hq_val
        obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective q
        have hq2 : (b : G ⧸ A) ^ 2 = 1 := by
          apply hψ_inj; ext
          rw [map_pow, Units.val_pow_eq_pow_val, hq_val, map_one, Units.val_one]
          exact (ZMod.sq_eq_one_two_pow_iff hm3 _).mpr (Or.inr (Or.inr (Or.inl rfl)))
        have hq_ne1 : (b : G ⧸ A) ≠ 1 := by
          intro h1; rw [h1, map_one, Units.val_one] at hq_val
          have hdvd : 2 ^ m ∣ 2 ^ (m - 1) :=
            (ZMod.natCast_eq_zero_iff _ _).mp (by push_cast; linear_combination -hq_val)
          have hle := Nat.le_of_dvd (by positivity) hdvd
          have : 2 ^ (m - 1) < 2 ^ m := (Nat.pow_lt_pow_iff_right (by decide)).mpr (by omega)
          omega
        have hb_notMem : b ∉ A := fun hbA ↦ hq_ne1 ((QuotientGroup.eq_one_iff b).mpr hbA)
        have hb2_mem : b ^ 2 ∈ A := by rwa [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff] at hq2
        have hconj_b : b * a * b⁻¹ = a ^ (1 + (2 : ℤ) ^ (m - 1)) := by
          rw [hψ_conj b, hq_val, zpow_eq_zpow_iff_modEq, ha_ord, ← ZMod.intCast_eq_intCast_iff,
            ZMod.intCast_zmod_cast]
          push_cast; ring
        obtain ⟨s, hs⟩ := Subgroup.mem_zpowers_iff.mp (hA_eq ▸ hb2_mem)
        have hb2_eq : b ^ 2 = a ^ s := hs.symm
        have hs_even : ∃ t : ℤ, s = 2 * t := by
          have hbs : b * a ^ s * b⁻¹ = a ^ s := by rw [← hb2_eq]; group
          have h1 : a ^ (s * (2 : ℤ) ^ (m - 1)) = 1 := by
            have hadd : a ^ (s * (1 + (2 : ℤ) ^ (m - 1))) =
                a ^ s * a ^ (s * (2 : ℤ) ^ (m - 1)) := by rw [mul_add, mul_one, zpow_add]
            calc a ^ (s * (2 : ℤ) ^ (m - 1))
                = (a ^ s)⁻¹ * (a ^ s * a ^ (s * (2 : ℤ) ^ (m - 1))) := by group
              _ = (a ^ s)⁻¹ * (a ^ (1 + (2 : ℤ) ^ (m - 1))) ^ s := by
                    rw [← hadd, ← zpow_mul, mul_comm s]
              _ = 1 := by rw [← hconj_b, conj_zpow, hbs, inv_mul_cancel]
          obtain ⟨d, hd⟩ : ((2 ^ m : ℕ) : ℤ) ∣ s * (2 : ℤ) ^ (m - 1) :=
            ha_ord ▸ orderOf_dvd_iff_zpow_eq_one.mpr h1
          refine ⟨d, mul_right_cancel₀ (by positivity : ((2 : ℤ) ^ (m - 1)) ≠ 0) ?_⟩
          rw [hd]; push_cast
          rw [show (2 : ℤ) ^ m = 2 * (2 : ℤ) ^ (m - 1) by rw [← pow_succ']; congr 1; omega]; ring
        obtain ⟨t, ht⟩ := hs_even
        have hcop : Nat.Coprime (1 + 2 ^ (m - 2)) (2 ^ (m - 1)) := by
          refine (Nat.coprime_pow_right_iff (by omega : 0 < m - 1) _ _).mpr ?_
          refine ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr fun hd2 ↦ ?_).symm
          have h2d : 2 ∣ 2 ^ (m - 2) := dvd_pow_self 2 (by omega)
          have h1 : 2 ∣ 1 := (Nat.dvd_add_left h2d).mp hd2
          omega
        let u_odd : (ZMod (2 ^ (m - 1)))ˣ := ZMod.unitOfCoprime (1 + 2 ^ (m - 2)) hcop
        let j : ZMod (2 ^ (m - 1)) :=
          -(t : ZMod (2 ^ (m - 1))) * ((u_odd⁻¹ : _) : ZMod (2 ^ (m - 1)))
        let k : ℤ := ZMod.cast j
        let c : G := a ^ k * b
        have hc_notMem : c ∉ A := fun hcA ↦ by
          have hbA : a₀.1 ^ (-k) * c ∈ A := mul_mem (A.zpow_mem a₀.2 (-k)) hcA
          exact hb_notMem (by simpa [c, a, ← mul_assoc, ← zpow_add] using hbA)
        have hconj_c : c * a * c⁻¹ = a ^ (1 + 1 * (2 : ℤ) ^ (m - 1)) := by
          calc (a ^ k * b) * a * (a ^ k * b)⁻¹
              = a ^ k * (b * a * b⁻¹) * a ^ (-k) := by rw [zpow_neg]; group
            _ = a ^ (1 + 1 * (2 : ℤ) ^ (m - 1)) := by
                rw [hconj_b, ← zpow_add, ← zpow_add]; congr 1; ring
        have hcp : c ^ 2 = 1 := by
          have hbk : b * a ^ k * b⁻¹ = a ^ ((1 + (2 : ℤ) ^ (m - 1)) * k) := by
            rw [← conj_zpow, hconj_b, ← zpow_mul]
          have hcsq : c ^ 2 = a ^ ((2 + (2 : ℤ) ^ (m - 1)) * k + s) := by
            calc (a ^ k * b) ^ 2 = a ^ k * (b * a ^ k * b⁻¹) * b ^ 2 := by rw [sq, sq]; group
              _ = a ^ k * a ^ ((1 + (2 : ℤ) ^ (m - 1)) * k) * a ^ s := by rw [hbk, hb2_eq]
              _ = a ^ ((2 + (2 : ℤ) ^ (m - 1)) * k + s) := by
                  rw [← zpow_add, ← zpow_add]; congr 1; ring
          rw [hcsq]
          have hdiv_m1 : ((2 ^ (m - 1) : ℕ) : ℤ) ∣ (1 + (2 : ℤ) ^ (m - 2)) * k + t := by
            rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast
            have hk_cast : (k : ZMod (2 ^ (m - 1))) = j := ZMod.intCast_zmod_cast j
            have hu_val : ((u_odd : ZMod (2 ^ (m - 1))) *
                ((u_odd⁻¹ : (ZMod (2 ^ (m - 1)))ˣ) : ZMod (2 ^ (m - 1)))) = 1 := Units.mul_inv u_odd
            have hu_eq : (1 + (2 : ZMod (2 ^ (m - 1))) ^ (m - 2)) =
                (u_odd : ZMod (2 ^ (m - 1))) := by
              change _ = ((1 + 2 ^ (m - 2) : ℕ) : ZMod (2 ^ (m - 1))); push_cast; rfl
            rw [hk_cast, hu_eq]; dsimp only [j]
            linear_combination -(t : ZMod (2 ^ (m - 1))) * hu_val
          obtain ⟨q₀, hq₀⟩ := hdiv_m1
          have hexp_eq : (2 + (2 : ℤ) ^ (m - 1)) * k + s = ((2 ^ m : ℕ) : ℤ) * q₀ := by
            have h2pow : (2 : ℤ) ^ (m - 1) = 2 * (2 : ℤ) ^ (m - 2) := by
              rw [← pow_succ']; congr 1; omega
            have h2m : ((2 ^ m : ℕ) : ℤ) = 2 * ((2 ^ (m - 1) : ℕ) : ℤ) := by
              push_cast; rw [← pow_succ']; congr 1; omega
            rw [ht, h2pow, h2m]; push_cast at hq₀ ⊢; linear_combination 2 * hq₀
          rw [hexp_eq, zpow_mul, zpow_natCast, ← ha_ord, pow_orderOf_eq_one, one_zpow]
        have hBnorm : (A ⊔ Subgroup.zpowers c).Normal := normal_sup_zpowers_of_comm_mod hcomm_mod
        exact not_forall_normal_abelian_isCyclic_of_mod_step hm2 (Or.inr ⟨rfl, hm3⟩) hA_eq ha_ord
          hc_notMem hcp hconj_c hBnorm hAb
      let π₈ : ZMod (2 ^ m) →+* ZMod 8 :=
        ZMod.castHom (show 8 ∣ 2 ^ m from pow_dvd_pow 2 hm3) (ZMod 8)
      have hsq_mod8 : ∀ u : (ZMod (2 ^ m))ˣ, π₈ ((u : ZMod (2 ^ m)) ^ 2) = 1 := by
        intro u
        let u8 : (ZMod 8)ˣ := Units.map π₈.toMonoidHom u
        have hu8 : ∀ v : (ZMod 8)ˣ, (v : ZMod 8) ^ 2 = 1 := by decide
        simpa [u8, map_pow] using hu8 u8
      have hπ8_neg1 : π₈ (-1) ≠ 1 := by rw [map_neg, map_one]; decide
      have hπ8_sd : π₈ ((2 : ZMod (2 ^ m)) ^ (m - 1) - 1) ≠ 1 := by
        by_cases hm_eq3 : m = 3
        · subst hm_eq3; change ZMod.castHom dvd_rfl (ZMod 8) ((2 : ZMod 8) ^ 2 - 1) ≠ 1; decide
        · have hm4 : 4 ≤ m := by omega
          have h0 : π₈ ((2 : ZMod (2 ^ m)) ^ (m - 1)) = 0 := by
            rw [map_pow, map_ofNat]
            have hdvd8 : 8 ∣ 2 ^ (m - 1) := pow_dvd_pow 2 (by omega : 3 ≤ m - 1)
            have hz : ((2 ^ (m - 1) : ℕ) : ZMod 8) = 0 :=
              (ZMod.natCast_eq_zero_iff (2 ^ (m - 1)) 8).mpr hdvd8
            simpa using hz
          rw [map_sub, h0, map_one, zero_sub]; decide
      have hexp2 : ∀ q : G ⧸ A, q ^ 2 = 1 := by
        intro q; by_contra hq2
        obtain ⟨j, hj⟩ := (hG.to_quotient A) q
        obtain ⟨r, _, hr⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp (orderOf_dvd_of_pow_eq_one hj)
        have hr2 : 2 ≤ r := by
          by_contra hlt; rcases (by omega : r = 0 ∨ r = 1) with hr0 | hr1
          · exact hq2 (by rw [orderOf_eq_one_iff.mp (hr.trans (by simp [hr0])), one_pow])
          · have hord2 : orderOf q = 2 := by rw [hr, hr1, pow_one]
            exact hq2 (hord2 ▸ pow_orderOf_eq_one q)
        let w : G ⧸ A := q ^ (2 ^ (r - 2))
        have hw_ord : orderOf w = 4 := by
          rw [orderOf_pow, hr, Nat.gcd_eq_right (pow_dvd_pow 2 (by omega : r - 2 ≤ r)),
            Nat.pow_div (by omega) (by decide), show r - (r - 2) = 2 by omega]
        have hw2_ne1 : w ^ 2 ≠ 1 := fun h1 ↦ by
          have := Nat.le_of_dvd (by decide) (hw_ord ▸ orderOf_dvd_of_pow_eq_one h1); omega
        have hw4 : (w ^ 2) ^ 2 = 1 := by
          rw [← pow_mul, show 2 * 2 = 4 by rfl, ← hw_ord, pow_orderOf_eq_one]
        have hu_sq : (((ψ (w ^ 2) : (ZMod (2 ^ m))ˣ) : ZMod (2 ^ m))) ^ 2 = 1 := by
          rw [← Units.val_pow_eq_pow_val, ← map_pow, hw4, map_one, Units.val_one]
        have hmod8 : π₈ ((ψ (w ^ 2) : (ZMod (2 ^ m))ˣ) : ZMod (2 ^ m)) = 1 := by
          rw [map_pow, Units.val_pow_eq_pow_val]; exact hsq_mod8 (ψ w)
        rcases (ZMod.sq_eq_one_two_pow_iff hm3 _).mp hu_sq with h1 | hn1 | hhalf | hsd
        · exact hw2_ne1 (hψ_inj (Units.ext (h1.trans (by simp))))
        · exact hπ8_neg1 (hn1 ▸ hmod8)
        · exact hno_half (w ^ 2) hhalf
        · exact hπ8_sd (hsd ▸ hmod8)
      have huniq_ne1 : ∀ q₁ q₂ : G ⧸ A, q₁ ≠ 1 → q₂ ≠ 1 → q₁ = q₂ := by
        intro q₁ q₂ h₁ h₂
        have hcand : ∀ q : G ⧸ A, q ≠ 1 →
            ((ψ q : (ZMod (2 ^ m))ˣ) : ZMod (2 ^ m)) = -1 ∨
              ((ψ q : (ZMod (2 ^ m))ˣ) : ZMod (2 ^ m)) = (2 : ZMod (2 ^ m)) ^ (m - 1) - 1 := by
          intro q hq
          have hsq : (((ψ q : (ZMod (2 ^ m))ˣ) : ZMod (2 ^ m))) ^ 2 = 1 := by
            rw [← Units.val_pow_eq_pow_val, ← map_pow, hexp2 q, map_one, Units.val_one]
          rcases (ZMod.sq_eq_one_two_pow_iff hm3 _).mp hsq with hu1 | hun1 | huhalf | husd
          · exact absurd (hψ_inj (Units.ext (hu1.trans (by simp)))) hq
          · exact Or.inl hun1
          · exact absurd huhalf (hno_half q)
          · exact Or.inr husd
        have h2zero : (2 : ZMod (2 ^ m)) * (2 : ZMod (2 ^ m)) ^ (m - 1) = 0 := by
          rw [← pow_succ', show m - 1 + 1 = m by omega]; exact_mod_cast ZMod.natCast_self (2 ^ m)
        rcases hcand q₁ h₁ with hv₁ | hv₁ <;> rcases hcand q₂ h₂ with hv₂ | hv₂
        · exact hψ_inj (Units.ext (hv₁.trans hv₂.symm))
        · exfalso; refine hno_half (q₁ * q₂) ?_
          rw [map_mul, Units.val_mul, hv₁, hv₂]; linear_combination -h2zero
        · exfalso; refine hno_half (q₁ * q₂) ?_
          rw [map_mul, Units.val_mul, hv₁, hv₂]; linear_combination -h2zero
        · exact hψ_inj (Units.ext (hv₁.trans hv₂.symm))
      classical
      obtain ⟨q₀, hq₀⟩ := exists_ne (1 : G ⧸ A)
      let eBool : Bool ≃ G ⧸ A :=
        { toFun := fun b ↦ if b then q₀ else 1
          invFun := fun q ↦ decide (q = q₀)
          left_inv := fun b ↦ by cases b <;> simp [hq₀.symm]
          right_inv := fun q ↦ by
            by_cases hq1 : q = 1
            · subst hq1; simp [hq₀.symm]
            · rw [huniq_ne1 q q₀ hq1 hq₀]; simp }
      rw [Subgroup.index_eq_card, ← Nat.card_congr eBool]; simp

/-- **Huppert's normal-abelian-cyclic dichotomy**: for any prime $p$ and any finite nontrivial
$p$-group $G$ whose normal abelian subgroups are all cyclic, either $p > 2$ and $G$ is cyclic, or
$p = 2$ and $G$ has a cyclic subgroup of index $2$. -/
theorem isPGroup_forall_normal_abelian_isCyclic_dichotomy {p : ℕ} [hp : Fact p.Prime] {G : Type*}
    [Group G] [Finite G] [Nontrivial G] (hG : IsPGroup p G)
    (hAb : ∀ A : Subgroup G, A.Normal → IsMulCommutative A → IsCyclic A) :
    (2 < p ∧ IsCyclic G) ∨ (p = 2 ∧ ∃ A : Subgroup G, IsCyclic A ∧ A.index = 2) := by
  rcases lt_or_eq_of_le hp.out.two_le with hp2 | hp2
  · exact Or.inl ⟨hp2, isCyclic_of_isPGroup_odd_of_forall_normal_abelian_isCyclic hp2 hG hAb⟩
  · subst hp2
    exact Or.inr ⟨rfl, exists_isCyclic_index_two_of_isPGroup_two hG hAb⟩

/-! ### Generalized quaternion groups and trivial one-point stabilizers -/

/-- A group $G$ is a *generalized quaternion group* if $G \simeq_* Q_{2^k}$
(`QuaternionGroup (2 ^ k)`) for some integer $k \ge 1$ (so $|G| = 2^{k+2} \ge 8$). -/
def IsGeneralizedQuaternionGroup (G : Type*) [Group G] : Prop :=
  ∃ k : ℕ, 1 ≤ k ∧ Nonempty (G ≃* QuaternionGroup (2 ^ k))

/-- Definitional unfolding of `IsGeneralizedQuaternionGroup`. -/
theorem isGeneralizedQuaternionGroup_def (G : Type*) [Group G] :
    IsGeneralizedQuaternionGroup G =
      (∃ k : ℕ, 1 ≤ k ∧ Nonempty (G ≃* QuaternionGroup (2 ^ k))) :=
  rfl

/-- Equivalence unfolding `IsGeneralizedQuaternionGroup`. -/
@[simp, grind =]
theorem isGeneralizedQuaternionGroup_iff {G : Type*} [Group G] :
    IsGeneralizedQuaternionGroup G ↔
      ∃ k : ℕ, 1 ≤ k ∧ Nonempty (G ≃* QuaternionGroup (2 ^ k)) :=
  Iff.rfl

/-- If a group action of $G$ on $\Omega$ possesses a point $\alpha_0 \in \Omega$ with trivial
stabilizer $G_{\alpha_0} = \bot$, then the $2$-closure `twoClosure G Ω` equals the permutation
image of $G$. -/
theorem twoClosure_eq_range_of_stabilizer_eq_bot {G Ω : Type*} [Group G] [MulAction G Ω]
    (h : ∃ α₀ : Ω, MulAction.stabilizer G α₀ = ⊥) :
    twoClosure G Ω = (MulAction.toPermHom G Ω).range := by
  obtain ⟨α₀, hstab⟩ := h
  apply le_antisymm _ (range_toPermHom_le_twoClosure G Ω)
  intro x hx
  rw [mem_twoClosure_iff] at hx
  obtain ⟨g₀, hα₀, -⟩ := hx α₀ α₀
  refine ⟨g₀, Equiv.ext fun β ↦ ?_⟩
  obtain ⟨g, h₁, h₂⟩ := hx α₀ β
  have hg_mem : g₀⁻¹ * g ∈ MulAction.stabilizer G α₀ := by
    rw [MulAction.mem_stabilizer_iff, mul_smul, ← h₁, hα₀, inv_smul_smul]
  have hg_eq : g = g₀ := (eq_of_inv_mul_eq_one (Subgroup.mem_bot.mp (hstab ▸ hg_mem))).symm
  change (MulAction.toPermHom G Ω g₀) β = x β
  rw [MulAction.toPermHom_apply, MulAction.toPerm_apply, ← hg_eq]
  exact h₂.symm

/-- Any group $G$ containing a nontrivial element $m \ne 1$ that belongs to every nontrivial
subgroup $H \le G$ is totally $2$-closed: in every faithful $G$-set $\Omega$, some point is moved
by $m$ and therefore has trivial stabilizer. -/
theorem isTotallyTwoClosed_of_exists_mem_forall_ne_bot {G : Type*} [Group G]
    (h : ∃ m : G, m ≠ 1 ∧ ∀ H : Subgroup G, H ≠ ⊥ → m ∈ H) :
    IsTotallyTwoClosed G := by
  rw [isTotallyTwoClosed_iff]
  intro Ω _ _ _
  obtain ⟨m, hm1, hmH⟩ := h
  have hex : ∃ α₀ : Ω, m • α₀ ≠ α₀ := by
    by_contra hall; push Not at hall
    exact hm1 (eq_of_smul_eq_smul (α := Ω) fun α ↦ (hall α).trans (one_smul G α).symm)
  obtain ⟨α₀, hα₀⟩ := hex
  refine twoClosure_eq_range_of_stabilizer_eq_bot ⟨α₀, ?_⟩
  by_contra hne
  exact hα₀ (MulAction.mem_stabilizer_iff.mp (hmH _ hne))

/-- Every finite cyclic $p$-group ($p$ prime) is totally $2$-closed. -/
theorem isTotallyTwoClosed_of_isPGroup_isCyclic {p : ℕ} [hp : Fact p.Prime] {G : Type*} [Group G]
    [Finite G] [hcyc : IsCyclic G] (hG : IsPGroup p G) : IsTotallyTwoClosed G := by
  obtain ⟨k, hk⟩ := hG.exists_card_eq
  rcases eq_or_lt_of_le (Nat.zero_le k) with rfl | hk_pos
  · have : Subsingleton G := (Nat.card_eq_one_iff_unique.mp (by simpa using hk)).1
    exact isTotallyTwoClosed_of_subsingleton
  · obtain ⟨g₀, hg₀⟩ := isCyclic_iff_exists_zpowers_eq_top.mp hcyc
    have hg₀_ord : orderOf g₀ = p ^ k := by rw [← Nat.card_zpowers, hg₀, Subgroup.card_top, hk]
    let m : G := g₀ ^ (p ^ (k - 1))
    have hm_ord : orderOf m = p := by
      rw [orderOf_pow, hg₀_ord, Nat.gcd_eq_right (pow_dvd_pow p (by omega : k - 1 ≤ k)),
        Nat.pow_div (by omega) hp.out.pos, show k - (k - 1) = 1 by omega, pow_one]
    have hm1 : m ≠ 1 := fun h1 ↦ hp.out.ne_one (by simpa [h1] using hm_ord.symm)
    refine isTotallyTwoClosed_of_exists_mem_forall_ne_bot ⟨m, hm1, fun H hH ↦ ?_⟩
    have : Nontrivial H := (Subgroup.nontrivial_iff_ne_bot H).mpr hH
    obtain ⟨x, hx_ord⟩ := exists_prime_orderOf_dvd_card' (G := H) p
      ((hG.to_subgroup H).card_eq_or_dvd.resolve_left Finite.one_lt_card.ne')
    have hxG_ord : orderOf (x : G) = p := (Subgroup.orderOf_coe x).trans hx_ord
    obtain ⟨r, hr⟩ := Subgroup.mem_zpowers_iff.mp (hg₀.symm ▸ Subgroup.mem_top x.1)
    have hrp : g₀ ^ ((p : ℤ) * r) = 1 := by
      rw [mul_comm, zpow_mul, hr, zpow_natCast, ← hxG_ord, pow_orderOf_eq_one]
    have hdvd_pr : ((p ^ k : ℕ) : ℤ) ∣ (p : ℤ) * r :=
      hg₀_ord ▸ orderOf_dvd_iff_zpow_eq_one.mpr hrp
    have hdvd_r : ((p ^ (k - 1) : ℕ) : ℤ) ∣ r := by
      obtain ⟨q, hq⟩ := hdvd_pr; refine ⟨q, ?_⟩
      refine mul_left_cancel₀ (by exact_mod_cast hp.out.ne_zero : (p : ℤ) ≠ 0) ?_
      rw [hq]; push_cast
      rw [show (p : ℤ) ^ k = p * (p : ℤ) ^ (k - 1) by rw [← pow_succ']; congr 1; omega]; ring
    obtain ⟨q, rfl⟩ := hdvd_r
    have hx_eq : (x : G) = m ^ q := by rw [← hr, zpow_mul, zpow_natCast]
    have hq_ndvd : ¬ (p : ℤ) ∣ q := by
      rintro ⟨q', rfl⟩
      have hx1 : (x : G) = 1 := by
        rw [hx_eq, zpow_mul, zpow_natCast, ← hm_ord, pow_orderOf_eq_one, one_zpow]
      rw [hx1, orderOf_one] at hxG_ord; exact hp.out.ne_one hxG_ord.symm
    obtain ⟨u, v, huv⟩ : IsCoprime q (p : ℤ) :=
      ((Int.prime_iff_natAbs_prime.mpr (by simpa using hp.out)).coprime_iff_not_dvd.mpr
        hq_ndvd).symm
    have hm_eq : m = (x : G) ^ u := by
      calc m = m ^ (1 : ℤ) := (zpow_one m).symm
        _ = m ^ (u * q + v * (p : ℤ)) := by rw [huv]
        _ = (m ^ q) ^ u * (m ^ p) ^ v := by
            rw [zpow_add, mul_comm u q, zpow_mul, mul_comm v, zpow_mul, zpow_natCast]
        _ = (x : G) ^ u := by rw [← hx_eq, ← hm_ord, pow_orderOf_eq_one, one_zpow, mul_one]
    rw [hm_eq]; exact H.zpow_mem x.2 u

/-- For every prime $p$ and $k \in \mathbb{N}$, the cyclic group
`Multiplicative (ZMod (p ^ k))` of order $p^k$ is totally $2$-closed. -/
theorem isTotallyTwoClosed_zmod_prime_pow (p k : ℕ) [hp : Fact p.Prime] :
    IsTotallyTwoClosed (Multiplicative (ZMod (p ^ k))) := by
  have : NeZero (p ^ k) := ⟨pow_ne_zero k hp.out.ne_zero⟩
  have hcard : Nat.card (Multiplicative (ZMod (p ^ k))) = p ^ k := by
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  exact isTotallyTwoClosed_of_isPGroup_isCyclic (IsPGroup.of_card hcard)

/-- For every $k : \mathbb{N}$, the quaternion group `QuaternionGroup (2 ^ k)` is totally
$2$-closed. -/
theorem isTotallyTwoClosed_quaternionGroup_two_pow (k : ℕ) :
    IsTotallyTwoClosed (QuaternionGroup (2 ^ k)) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hn : 2 ^ k ≠ 0 := by positivity
  have hP : IsPGroup 2 (QuaternionGroup (2 ^ k)) :=
    IsPGroup.of_card (QuaternionGroup.nat_card_two_pow k)
  let m : QuaternionGroup (2 ^ k) := QuaternionGroup.a (2 ^ k)
  have hm_ord : orderOf m = 2 := (QuaternionGroup.orderOf_eq_two_iff hn).mpr (by simp [m])
  have hm1 : m ≠ 1 := fun h1 ↦ by simp [h1] at hm_ord
  refine isTotallyTwoClosed_of_exists_mem_forall_ne_bot ⟨m, hm1, fun H hH ↦ ?_⟩
  have : Finite (QuaternionGroup (2 ^ k)) :=
    Nat.finite_of_card_ne_zero (by rw [QuaternionGroup.nat_card_two_pow]; positivity)
  have : Nontrivial H := (Subgroup.nontrivial_iff_ne_bot H).mpr hH
  obtain ⟨x, hx_ord⟩ := exists_prime_orderOf_dvd_card' (G := H) 2
    ((hP.to_subgroup H).card_eq_or_dvd.resolve_left Finite.one_lt_card.ne')
  have hxG : (x : QuaternionGroup (2 ^ k)) = m := by
    have hx := (QuaternionGroup.orderOf_eq_two_iff hn).mp ((Subgroup.orderOf_coe x).trans hx_ord)
    simpa [m] using hx
  exact hxG ▸ x.2

/-- Every generalized quaternion group is totally $2$-closed. -/
theorem IsGeneralizedQuaternionGroup.isTotallyTwoClosed {G : Type*} [Group G]
    (hG : IsGeneralizedQuaternionGroup G) : IsTotallyTwoClosed G := by
  obtain ⟨k, -, ⟨e⟩⟩ := hG
  exact (MulEquiv.isTotallyTwoClosed_iff e).mpr (isTotallyTwoClosed_quaternionGroup_two_pow k)

end Papers.arxiv_2202_09765
