module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Burrell, William Cocke, Ryan
   McCulloch, "On groups with few subgroups not in the Chermak-Delgado lattice",
   arXiv:2211.14910, https://arxiv.org/abs/2211.14910, DOI:
   https://doi.org/10.1007/s40598-023-00237-2. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2211_14910.NonNilpotentFive
public import Papers.arxiv_2211_14910.SubgroupConditions

import TauCeti.GroupTheory.Perm.FinThree.Basic

/-!
# Formalization Notes and Sharp Repairs for `arXiv:2211.14910v1`

Self-contained formalization of the counterexamples, sharp repairs, and intended-domain
inhabitation checks for the three compiled-source statement discrepancies in Burrell–Cocke–McCulloch
(`arXiv:2211.14910v1`):

1. **Four-Sylow non-nilpotent characterization**: the compiled claim asserts that a finite
   non-nilpotent group has exactly $4$ nontrivial Sylow subgroups iff it is a $\{2, 3\}$-group
   with a normal Sylow $3$-subgroup, omitting the condition $n_2(G) = 3$. On `DihedralGroup 9`,
   both stated conditions hold yet there are $10 \neq 4$ nontrivial Sylow subgroups ($n_2 = 9$).
2. **Five-Sylow prime-factor claim**: the compiled opening sentence of Section 4 asserts that any
   finite non-nilpotent group with $4$ or $5$ nontrivial Sylow subgroups is a $\{2, 3\}$-group,
   omitting the three-prime $\{2, 3, r\}$ branch ($r \ge 5$ prime) with
   $(n_2, n_3, n_r) = (3, 1, 1)$, witnessed by
   $\mathrm{Sym}(\mathrm{Fin}\, 3) \times \mathrm{Multiplicative}(\mathbb{Z}/5\mathbb{Z})$.
   Under the ambient hypothesis $\delta_{\mathcal{CD}}(G) = 5$, this three-prime branch is
   eliminated.
3. **Subgroup condition quantification over $K = \bot$**: the compiled second condition of
   `lem: lt5_conds` quantifies over every subgroup $K \le G$ without excluding $K = \bot$, whereas
   $\bot$ has trivial center and admits no subgroup of prime order $p$ (witnessed in
   `ModularMaximalCyclicGroup 3 0`). The repaired condition restricts to nontrivial $K \ne \bot$.

## Main declarations

- `Papers.arxiv_2211_14910.erratum_nonNilpotent_four_sylow_counterexample`,
  `Papers.arxiv_2211_14910.erratum_nonNilpotent_four_sylow_repair`,
  `Papers.arxiv_2211_14910.erratum_nonNilpotent_four_sylow_inhabited`: Erratum 1 counterexample,
  sharp repair, and intended-domain non-vacuity check.
- `Papers.arxiv_2211_14910.erratum_nonNilpotent_five_sylow_counterexample`,
  `Papers.arxiv_2211_14910.erratum_nonNilpotent_five_sylow_repair`,
  `Papers.arxiv_2211_14910.erratum_nonNilpotent_five_sylow_inhabited`: Erratum 2 counterexample,
  sharp repair, and intended-domain non-vacuity check.
- `Papers.arxiv_2211_14910.erratum_lt5_conds_two_counterexample`,
  `Papers.arxiv_2211_14910.erratum_lt5_conds_two_repair`,
  `Papers.arxiv_2211_14910.erratum_lt5_conds_two_inhabited`: Erratum 3 counterexample, sharp
  repair, and intended-domain non-vacuity check.

## Source correspondence

- `main.tex` (line 188, `arXiv:2211.14910v1`):
  `erratum_nonNilpotent_four_sylow_counterexample`, `erratum_nonNilpotent_four_sylow_repair`,
  `erratum_nonNilpotent_four_sylow_inhabited`.
- `s3_alternative.tex` (line 4, `arXiv:2211.14910v1`):
  `erratum_nonNilpotent_five_sylow_counterexample`, `erratum_nonNilpotent_five_sylow_repair`,
  `erratum_nonNilpotent_five_sylow_inhabited`.
- `computation_conditions.tex` (line 17, `arXiv:2211.14910v1`,
  `lem: lt5_conds` 2)): `erratum_lt5_conds_two_counterexample`, `erratum_lt5_conds_two_repair`,
  `erratum_lt5_conds_two_inhabited`.

## Formalization Notes

- **Erratum 1** (`main.tex`, line 188, `arXiv:2211.14910v1`):
  statement discrepancy omitting $n_2(G) = 3$ from the characterization of finite non-nilpotent
  groups with $4$ nontrivial Sylow subgroups. Counterexample: `DihedralGroup 9`.
- **Erratum 2** (`s3_alternative.tex`, line 4, `arXiv:2211.14910v1`):
  statement discrepancy asserting that finite non-nilpotent groups with $4$ or $5$ Sylow subgroups
  are $\{2, 3\}$-groups, omitting the $\{2, 3, r\}$ branch with $(n_2, n_3, n_r) = (3, 1, 1)$ at
  $5$ Sylow subgroups. Counterexample:
  $\mathrm{Sym}(\mathrm{Fin}\, 3) \times \mathrm{Multiplicative}(\mathbb{Z}/5\mathbb{Z})$.
- **Erratum 3** (`computation_conditions.tex`, line 17,
  `arXiv:2211.14910v1`): statement discrepancy quantifying Condition 2) of `lem: lt5_conds` over
  all $K \le G$ without excluding $K = \bot$. Counterexample:
  $K = \bot \le \mathrm{ModularMaximalCyclicGroup}\; 3\; 0$.
-/

public section

namespace Papers.arxiv_2211_14910

/-! ### 1. Erratum 1: Four-Sylow Non-Nilpotent Characterization (`main.tex`, line 188) -/

section FourSylowErratum

/-- **Erratum 1 counterexample**: `DihedralGroup 9` of order $18 = 2 \cdot 3^2$ is a finite
non-nilpotent $\{2, 3\}$-group with a normal Sylow $3$-subgroup, yet it has $10 \neq 4$ nontrivial
Sylow subgroups ($n_2 = 9$). -/
theorem erratum_nonNilpotent_four_sylow_counterexample :
    let G := DihedralGroup 9
    ¬ Group.IsNilpotent G ∧
      (Nat.card G).primeFactors = {2, 3} ∧
      (∀ P : Sylow 3 G, (P : Subgroup G).Normal) ∧
      Nat.card (nontrivialSylowSubgroups G) = 10 ∧
      Nat.card (nontrivialSylowSubgroups G) ≠ 4 := by
  obtain ⟨hnil, hpf, hnorm, h10⟩ := dihedralGroup_nine_sylow_witness
  exact ⟨hnil, hpf, hnorm, h10, by omega⟩

/-- **Erratum 1 sharp repair**: a finite non-nilpotent group $G$ has exactly four nontrivial Sylow
subgroups if and only if $\lvert G \rvert$ has prime factors $\{2, 3\}$ with $n_2(G) = 3$ and
$n_3(G) = 1$. -/
theorem erratum_nonNilpotent_four_sylow_repair {G : Type*} [Group G] [Finite G]
    (hnil : ¬ Group.IsNilpotent G) :
    Nat.card (nontrivialSylowSubgroups G) = 4 ↔
      (Nat.card G).primeFactors = {2, 3} ∧
        Nat.card (Sylow 2 G) = 3 ∧ Nat.card (Sylow 3 G) = 1 :=
  natCard_nontrivialSylowSubgroups_eq_four_iff hnil

/-- **Erratum 1 non-vacuity check**: the symmetric group $\mathrm{Sym}(\mathrm{Fin}\, 3)$ is
non-nilpotent, satisfies the repaired conditions $\mathrm{primeFactors} = \{2, 3\}$, $n_2 = 3$,
$n_3 = 1$, and therefore has $4$ nontrivial Sylow subgroups with normal Sylow $3$-subgroup. -/
theorem erratum_nonNilpotent_four_sylow_inhabited :
    let G := Equiv.Perm (Fin 3)
    ¬ Group.IsNilpotent G ∧
      (Nat.card G).primeFactors = {2, 3} ∧
      Nat.card (Sylow 2 G) = 3 ∧
      Nat.card (Sylow 3 G) = 1 ∧
      (∀ P : Sylow 3 G, (P : Subgroup G).Normal) ∧
      Nat.card (nontrivialSylowSubgroups G) = 4 := by
  let G := Equiv.Perm (Fin 3)
  have hG_card : Nat.card G = 6 := by rw [Nat.card_perm, Nat.card_fin]; rfl
  have hpf : (Nat.card G).primeFactors = {2, 3} := by
    have h6 : (6 : ℕ) = 2 * 3 := rfl
    rw [hG_card, h6, Nat.primeFactors_mul (by decide) (by decide),
      Nat.Prime.primeFactors Nat.prime_two, Nat.Prime.primeFactors Nat.prime_three]
    ext x
    simp
  have hfac : ∀ {p : ℕ}, p.Prime → p ∣ 6 → ¬ p ^ 2 ∣ 6 → (Nat.card G).factorization p = 1 := by
    intro p hp hp1 hp2
    have ha := (hp.pow_dvd_iff_le_factorization (by decide : (6 : ℕ) ≠ 0)).mp
      (by rw [pow_one]; exact hp1)
    have hb := mt (hp.pow_dvd_iff_le_factorization (by decide : (6 : ℕ) ≠ 0)).mpr hp2
    rw [hG_card]
    omega
  have hfac2 : (Nat.card G).factorization 2 = 1 := hfac Nat.prime_two (by decide) (by decide)
  have hfac3 : (Nat.card G).factorization 3 = 1 := hfac Nat.prime_three (by decide) (by decide)
  have h3_card : Nat.card (Sylow 3 G) = 1 := by
    have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    have : Finite (Sylow 3 G) :=
      Finite.of_injective (fun P : Sylow 3 G ↦ (P : Subgroup G)) (fun _ _ h ↦ Sylow.ext h)
    let N₃ : Subgroup G := alternatingGroup (Fin 3)
    have hN₃_card : Nat.card N₃ = 3 := TauCeti.card_alternatingGroup_fin_three
    have : N₃.Normal := alternatingGroup.normal
    have : Unique (Sylow 3 G) :=
      Sylow.unique_of_normal (Sylow.ofCard N₃ (by rw [hN₃_card, hfac3, pow_one])) ‹_›
    exact Nat.card_unique
  have h2_card : Nat.card (Sylow 2 G) = 3 := by
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have : Finite (Sylow 2 G) :=
      Finite.of_injective (fun P : Sylow 2 G ↦ (P : Subgroup G)) (fun _ _ h ↦ Sylow.ext h)
    let Qfun : Fin 3 → Sylow 2 G := fun a ↦
      Sylow.ofCard (MulAction.stabilizer G a)
        (by rw [TauCeti.card_stabilizer_perm_fin_three, hfac2, pow_one])
    have hdec1 : ∀ b : Fin 3, Equiv.swap (b + 1) (b + 2) ≠ (1 : G) := by decide
    have hdec2 : ∀ a b : Fin 3,
        Equiv.swap (b + 1) (b + 2) = Equiv.swap (a + 1) (a + 2) → a = b := by decide
    have hQ_inj : Function.Injective Qfun := fun a b heq ↦ by
      have hsub := congrArg (fun P : Sylow 2 G ↦ (P : Subgroup G)) heq
      change MulAction.stabilizer G a = MulAction.stabilizer G b at hsub
      have hmem : Equiv.swap (b + 1) (b + 2) ∈ MulAction.stabilizer G a := by
        rw [hsub]
        exact (TauCeti.mem_stabilizer_perm_fin_three_iff b _).mpr (Or.inr rfl)
      rcases (TauCeti.mem_stabilizer_perm_fin_three_iff a _).mp hmem with h1 | hsw
      · exact absurd h1 (hdec1 b)
      · exact hdec2 a b hsw
    have h2_ge : 3 ≤ Nat.card (Sylow 2 G) := by
      simpa only [Nat.card_fin] using Nat.card_le_card_of_injective Qfun hQ_inj
    have h2_le : Nat.card (Sylow 2 G) ≤ 3 := by
      have hdvd := (Qfun 0).card_dvd_index
      have hmul := (Qfun 0 : Subgroup G).card_mul_index
      have hqcard : Nat.card (Qfun 0) = 2 := by
        rw [(Qfun 0).card_eq_multiplicity, hfac2, pow_one]
      rw [hqcard, hG_card] at hmul
      have hidx : (Qfun 0 : Subgroup G).index = 3 := by omega
      rw [hidx] at hdvd
      exact Nat.le_of_dvd (by decide) hdvd
    exact le_antisymm h2_le h2_ge
  have hnil : ¬ Group.IsNilpotent G := fun hnil ↦ by
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    let S₂ : Sylow 2 G :=
      Sylow.ofCard (MulAction.stabilizer G (0 : Fin 3))
        (by rw [TauCeti.card_stabilizer_perm_fin_three, hfac2, pow_one])
    exact TauCeti.not_normal_stabilizer_perm_fin_three 0
      ((Group.isNilpotent_of_finite_tfae.out 1 4 rfl rfl).mp hnil 2 ⟨Nat.prime_two⟩ S₂)
  have h4 : Nat.card (nontrivialSylowSubgroups G) = 4 :=
    (erratum_nonNilpotent_four_sylow_repair hnil).mpr ⟨hpf, h2_card, h3_card⟩
  have hnorm3 : ∀ P : Sylow 3 G, (P : Subgroup G).Normal :=
    normal_sylow_three_of_natCard_nontrivialSylowSubgroups_eq_four hnil h4
  exact ⟨hnil, hpf, h2_card, h3_card, hnorm3, h4⟩

end FourSylowErratum

/-! ### 2. Erratum 2: Five-Sylow Non-Nilpotent Structure (`s3_alternative.tex`, line 4) -/

section FiveSylowErratum

/-- **Erratum 2 counterexample**:
$\mathrm{Sym}(\mathrm{Fin}\, 3) \times \mathrm{Multiplicative}(\mathbb{Z}/5\mathbb{Z})$ is a finite
non-nilpotent group with $5$ nontrivial Sylow subgroups, yet its order $30$ has prime factors
$\{2, 3, 5\} \neq \{2, 3\}$. -/
theorem erratum_nonNilpotent_five_sylow_counterexample :
    let G := Equiv.Perm (Fin 3) × Multiplicative (ZMod 5)
    ¬ Group.IsNilpotent G ∧
      Nat.card (nontrivialSylowSubgroups G) = 5 ∧
      (Nat.card G).primeFactors = {2, 3, 5} ∧
      (Nat.card G).primeFactors ≠ {2, 3} := by
  obtain ⟨hnil, h5, hpf⟩ := perm_fin_three_prod_zmod_five_sylow_witness
  refine ⟨hnil, h5, hpf, fun h23 ↦ ?_⟩
  rw [hpf] at h23
  have h5mem : (5 : ℕ) ∈ ({2, 3} : Finset ℕ) := h23 ▸ by simp
  simp at h5mem

/-- **Erratum 2 sharp repair**: every finite non-nilpotent group with at most $5$ nontrivial Sylow
subgroups falls into one of three configurations—$(n_2, n_3) = (3, 1)$ or $(1, 4)$ on $\{2, 3\}$,
or $(n_2, n_3, n_r) = (3, 1, 1)$ on $\{2, 3, r\}$ for a prime $r \ge 5$—and when
$\delta_{\mathcal{CD}}(G) = 5$ the three-prime $(3, 1, 1)$ branch cannot occur, reducing any
non-nilpotent group with $\delta_{\mathcal{CD}}(G) = 5$ to the two $\{2, 3\}$-group branches. -/
theorem erratum_nonNilpotent_five_sylow_repair {G : Type*} [Group G] [Finite G] :
    (¬ Group.IsNilpotent G → Nat.card (nontrivialSylowSubgroups G) ≤ 5 →
      ((Nat.card G).primeFactors = {2, 3} ∧ Nat.card (Sylow 2 G) = 3 ∧
          Nat.card (Sylow 3 G) = 1) ∨
        ((Nat.card G).primeFactors = {2, 3} ∧ Nat.card (Sylow 2 G) = 1 ∧
          Nat.card (Sylow 3 G) = 4) ∨
        (∃ r : ℕ, r.Prime ∧ 5 ≤ r ∧ (Nat.card G).primeFactors = {2, 3, r} ∧
          Nat.card (Sylow 2 G) = 3 ∧ Nat.card (Sylow 3 G) = 1 ∧
          Nat.card (Sylow r G) = 1)) ∧
    (deltaCD G = 5 →
      ¬ ∃ r : ℕ, r.Prime ∧ 5 ≤ r ∧ (Nat.card G).primeFactors = {2, 3, r} ∧
        Nat.card (Sylow 2 G) = 3 ∧ Nat.card (Sylow 3 G) = 1 ∧
        Nat.card (Sylow r G) = 1) ∧
    (¬ Group.IsNilpotent G → deltaCD G = 5 →
      ((Nat.card G).primeFactors = {2, 3} ∧ Nat.card (Sylow 2 G) = 3 ∧
          Nat.card (Sylow 3 G) = 1) ∨
        ((Nat.card G).primeFactors = {2, 3} ∧ Nat.card (Sylow 2 G) = 1 ∧
          Nat.card (Sylow 3 G) = 4)) := by
  refine ⟨fun hnil h5 ↦ nonNilpotent_le_five_nontrivialSylow_structure hnil h5,
    fun hdelta ⟨r, hr, h5r, hpf, h2, h3, hr1⟩ ↦
      not_three_one_one_of_deltaCD_eq_five hdelta hr h5r hpf h2 h3 hr1,
    fun hnil hdelta ↦ ?_⟩
  have h5 : Nat.card (nontrivialSylowSubgroups G) ≤ 5 :=
    (natCard_nontrivialSylowSubgroups_le_deltaCD G).trans hdelta.le
  rcases nonNilpotent_le_five_nontrivialSylow_structure hnil h5 with
    h1 | h2 | ⟨r, hr, h5r, hpf, h2, h3, hr1⟩
  · exact Or.inl h1
  · exact Or.inr h2
  · exact False.elim (not_three_one_one_of_deltaCD_eq_five hdelta hr h5r hpf h2 h3 hr1)

/-- **Erratum 2 non-vacuity check**:
$\mathrm{Sym}(\mathrm{Fin}\, 3) \times \mathrm{Multiplicative}(\mathbb{Z}/5\mathbb{Z})$ inhabits
the three-prime $(3, 1, 1)$ branch of `erratum_nonNilpotent_five_sylow_repair` (and hence
has $\delta_{\mathcal{CD}} \neq 5$), while $\mathrm{Sym}(\mathrm{Fin}\, 3)$ inhabits the
$\delta_{\mathcal{CD}}(G) = 5$ $\{2, 3\}$-group configuration. -/
theorem erratum_nonNilpotent_five_sylow_inhabited :
    let G₁ := Equiv.Perm (Fin 3) × Multiplicative (ZMod 5)
    let G₂ := Equiv.Perm (Fin 3)
    (∃ r : ℕ, r.Prime ∧ 5 ≤ r ∧ (Nat.card G₁).primeFactors = {2, 3, r} ∧
        Nat.card (Sylow 2 G₁) = 3 ∧ Nat.card (Sylow 3 G₁) = 1 ∧
        Nat.card (Sylow r G₁) = 1) ∧
      deltaCD G₁ ≠ 5 ∧
      ¬ Group.IsNilpotent G₂ ∧
      deltaCD G₂ = 5 ∧
      (Nat.card G₂).primeFactors = {2, 3} ∧
      Nat.card (Sylow 2 G₂) = 3 ∧
      Nat.card (Sylow 3 G₂) = 1 := by
  let G₁ := Equiv.Perm (Fin 3) × Multiplicative (ZMod 5)
  obtain ⟨hnil₁, h5₁, hpf₁, hne23₁⟩ := erratum_nonNilpotent_five_sylow_counterexample
  have hthree₁ : ∃ r : ℕ, r.Prime ∧ 5 ≤ r ∧ (Nat.card G₁).primeFactors = {2, 3, r} ∧
      Nat.card (Sylow 2 G₁) = 3 ∧ Nat.card (Sylow 3 G₁) = 1 ∧ Nat.card (Sylow r G₁) = 1 := by
    rcases (erratum_nonNilpotent_five_sylow_repair).1 hnil₁ h5₁.le with
      ⟨hbad, -⟩ | ⟨hbad, -⟩ | h311
    · exact absurd hbad hne23₁
    · exact absurd hbad hne23₁
    · exact h311
  have hdelta₁ : deltaCD G₁ ≠ 5 := fun h5 ↦
    (erratum_nonNilpotent_five_sylow_repair).2.1 h5 hthree₁
  obtain ⟨hnil₂, hpf₂, h2₂, h3₂, -⟩ := erratum_nonNilpotent_four_sylow_inhabited
  exact ⟨hthree₁, hdelta₁, hnil₂, deltaCD_perm_fin_three, hpf₂, h2₂, h3₂⟩

end FiveSylowErratum

/-! ### 3. Erratum 3: Nontriviality Guard in Condition 2) (`computation_conditions.tex`, line 17) -/

section SubgroupConditionErratum

/-- **Erratum 3 counterexample**: `ModularMaximalCyclicGroup 3 0` satisfies the standing assumptions
$p = 3$ prime, $3$-group, nonabelian, and $3 \le \delta_{\mathcal{CD}}(G) \le 4$, yet at
$K = \bot$ there is no subgroup $Z \le Z(K)$ of order $3$. -/
theorem erratum_lt5_conds_two_counterexample :
    let G := ModularMaximalCyclicGroup 3 0
    Nat.Prime 3 ∧ IsPGroup 3 G ∧ ¬ IsMulCommutative G ∧
      3 ≤ deltaCD G ∧ deltaCD G ≤ 4 ∧
      ¬ ∃ Z : Subgroup (⊥ : Subgroup G),
          Z ≤ Subgroup.center (⊥ : Subgroup G) ∧ Nat.card Z = 3 := by
  obtain ⟨hp, hP, hnc, h4, hno⟩ := lt5_conds_two_bot_counterexample
  exact ⟨hp, hP, hnc, by omega, by omega, hno⟩

/-- **Erratum 3 sharp repair**: for any finite nonabelian $p$-group ($p$ prime) with
$3 \le \delta_{\mathcal{CD}}(G) \le 4$ and every nontrivial subgroup $K \ne \bot$, there exists a
subgroup $Z \le Z(K)$ of order $p$ such that at most $0$ (if $p > 2$) or $1$ (if $p = 2$) subgroups
$H \le K$ satisfy $p^2 \le \lvert H \rvert$ and $\neg(Z < H)$. -/
theorem erratum_lt5_conds_two_repair {G : Type*} [Group G] [Finite G] {p : ℕ}
    (hp : p.Prime) (hP : IsPGroup p G) (hnc : ¬ IsMulCommutative G)
    (h3 : 3 ≤ deltaCD G) (h4 : deltaCD G ≤ 4) :
    ∀ K : Subgroup G, K ≠ ⊥ →
      ∃ Z : Subgroup K, Z ≤ Subgroup.center K ∧ Nat.card Z = p ∧
        Nat.card {H : Subgroup K // p ^ 2 ≤ Nat.card H ∧ ¬ Z < H} ≤
          if p = 2 then 1 else 0 :=
  fun _ hK_ne ↦ lt5_conds_two hp hP hnc h3 h4 hK_ne

/-- **Erratum 3 non-vacuity check**: $K = \top \le \mathrm{ModularMaximalCyclicGroup}\; 3\; 0$
satisfies every hypothesis (including $K \ne \bot$) and the conclusion of
`erratum_lt5_conds_two_repair`. -/
theorem erratum_lt5_conds_two_inhabited :
    let G := ModularMaximalCyclicGroup 3 0
    let K : Subgroup G := ⊤
    Nat.Prime 3 ∧ IsPGroup 3 G ∧ ¬ IsMulCommutative G ∧
      3 ≤ deltaCD G ∧ deltaCD G ≤ 4 ∧ K ≠ ⊥ ∧
      ∃ Z : Subgroup K, Z ≤ Subgroup.center K ∧ Nat.card Z = 3 ∧
        Nat.card {H : Subgroup K // 3 ^ 2 ≤ Nat.card H ∧ ¬ Z < H} ≤
          if (3 : ℕ) = 2 then 1 else 0 := by
  let G := ModularMaximalCyclicGroup 3 0
  obtain ⟨hp, hP, hnc, h3, h4, -⟩ := erratum_lt5_conds_two_counterexample
  have hnt : Nontrivial G := by
    by_contra hsub
    rw [not_nontrivial_iff_subsingleton] at hsub
    exact hnc inferInstance
  have htop_ne : (⊤ : Subgroup G) ≠ ⊥ := top_ne_bot
  exact ⟨hp, hP, hnc, h3, h4, htop_ne, erratum_lt5_conds_two_repair hp hP hnc h3 h4 ⊤ htop_ne⟩

end SubgroupConditionErratum

end Papers.arxiv_2211_14910
