module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dimitris Kousoulidis and Fulvio Forni,
   "Polyhedral Estimation of L_1 and L_infty Incremental Gains of Nonlinear Systems",
   arXiv:2207.04334 (v1), https://arxiv.org/abs/2207.04334v1. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2207_04334.ExampleCertificates



/-!
# Integer-Scaled Polyhedral Certificates for Section 5.1 (DC Motor)

Kernel-verified (`decide`) symmetric `IsLinftyGainFeasible` certificates for the uncertain DC motor
speed system (`m = 4, 6, 8, 10` facets) and closed-loop DC motor position synthesis (`m = 12`).
-/

public section

namespace Papers.arxiv_2207_04334

open Matrix
open scoped Matrix


/-- Section 5 integer-scaled certificate datum `spdCertAZ`. -/
@[expose] def spdCertAZ : Fin 8 → Matrix (Fin 2) (Fin 2) ℤ
  | ⟨0, _⟩ =>
    !![-16000, 1600;
       -4, -3200]
  | ⟨1, _⟩ =>
    !![-16000, 102400;
       -256, -3200]
  | ⟨2, _⟩ =>
    !![-1024000, 1600;
       -4, -3200]
  | ⟨3, _⟩ =>
    !![-1024000, 102400;
       -256, -3200]
  | ⟨4, _⟩ =>
    !![-250, 25;
       -4, -3200]
  | ⟨5, _⟩ =>
    !![-250, 1600;
       -256, -3200]
  | ⟨6, _⟩ =>
    !![-16000, 25;
       -4, -3200]
  | ⟨7, _⟩ =>
    !![-16000, 1600;
       -256, -3200]

/-- Section 5 integer-scaled certificate datum `spdCertBZ`. -/
@[expose] def spdCertBZ : Matrix (Fin 2) (Fin 1) ℤ :=
  !![0;
     1]

/-- Section 5 integer-scaled certificate datum `spdCertCZ`. -/
@[expose] def spdCertCZ : Matrix (Fin 1) (Fin 2) ℤ :=
  !![1, 0]

/-- Section 5 integer-scaled certificate datum `spdCertA`. -/
@[expose] noncomputable def spdCertA (i : Fin 8) : Matrix (Fin 2) (Fin 2) ℝ :=
  matOfInt 1600 (spdCertAZ i)

/-- Section 5 integer-scaled certificate datum `spdCertB`. -/
@[expose] noncomputable def spdCertB : Matrix (Fin 2) (Fin 1) ℝ := matOfInt 1 spdCertBZ

/-- Section 5 integer-scaled certificate datum `spdCertC`. -/
@[expose] noncomputable def spdCertC : Matrix (Fin 1) (Fin 2) ℝ := matOfInt 1 spdCertCZ

theorem spdCertA_apply (i : Fin 8) :
    spdCertA i =
      ![!![-10, 1; -(1 / 400), -2], !![-10, 64; -(4 / 25), -2],
        !![-640, 1; -(1 / 400), -2], !![-640, 64; -(4 / 25), -2],
        !![-(5 / 32), 1 / 64; -(1 / 400), -2], !![-(5 / 32), 1; -(4 / 25), -2],
        !![-10, 1 / 64; -(1 / 400), -2], !![-10, 1; -(4 / 25), -2]] i := by
  fin_cases i <;> ext r c <;> fin_cases r <;> fin_cases c <;>
    simp [spdCertA, spdCertAZ, matOfInt_apply] <;> norm_num

theorem spdCertB_eq : spdCertB = !![0; 1] := by
  ext r c; fin_cases r <;> fin_cases c <;> simp [spdCertB, spdCertBZ, matOfInt_apply]

theorem spdCertC_eq : spdCertC = !![1, 0] := by
  ext r c; fin_cases r; fin_cases c <;> simp [spdCertC, spdCertCZ, matOfInt_apply]

/-- Section 5 integer-scaled certificate datum `spdM4DH`. -/
def spdM4DH : ℤ := 32
/-- Section 5 integer-scaled certificate datum `spdM4EzZ`. -/
def spdM4EzZ : ℤ := 32
/-- Section 5 integer-scaled certificate datum `spdM4DEz`. -/
def spdM4DEz : ℤ := 5
/-- Section 5 integer-scaled certificate datum `spdM4EwZ`. -/
def spdM4EwZ : ℤ := 122
/-- Section 5 integer-scaled certificate datum `spdM4DEw`. -/
def spdM4DEw : ℤ := 125
/-- Section 5 integer-scaled certificate datum `spdM4DP`. -/
def spdM4DP : Fin 1 → ℤ :=
  ![5]
/-- Section 5 integer-scaled certificate datum `spdM4DM`. -/
def spdM4DM : Fin 8 → Fin 2 → ℤ
  | ⟨0, _⟩ =>
    ![125, 64]
  | ⟨1, _⟩ =>
    ![125, 1]
  | ⟨2, _⟩ =>
    ![125, 64]
  | ⟨3, _⟩ =>
    ![125, 1]
  | ⟨4, _⟩ =>
    ![125, 4096]
  | ⟨5, _⟩ =>
    ![125, 32]
  | ⟨6, _⟩ =>
    ![125, 4096]
  | ⟨7, _⟩ =>
    ![125, 64]
/-- Section 5 integer-scaled certificate datum `spdM4HhZ`. -/
def spdM4HhZ : Matrix (Fin 2) (Fin 2) ℤ :=
  !![0, 32;
     -5, 0]
/-- Section 5 integer-scaled certificate datum `spdM4PposZ`. -/
def spdM4PposZ : Matrix (Fin 1) (Fin 2) ℤ :=
  !![0, 0]
/-- Section 5 integer-scaled certificate datum `spdM4PnegZ`. -/
def spdM4PnegZ : Matrix (Fin 1) (Fin 2) ℤ :=
  !![0, 32]
/-- Section 5 integer-scaled certificate datum `spdM4M11Z`. -/
def spdM4M11Z : Fin 8 → Matrix (Fin 2) (Fin 2) ℤ
  | ⟨0, _⟩ =>
    !![-250, 65;
       315, -640]
  | ⟨1, _⟩ =>
    !![-250, 128;
       0, -10]
  | ⟨2, _⟩ =>
    !![-250, 65;
       20475, -40960]
  | ⟨3, _⟩ =>
    !![-250, 128;
       315, -640]
  | ⟨4, _⟩ =>
    !![-250, 65;
       315, -640]
  | ⟨5, _⟩ =>
    !![-250, 128;
       0, -5]
  | ⟨6, _⟩ =>
    !![-250, 65;
       20475, -40960]
  | ⟨7, _⟩ =>
    !![-250, 128;
       315, -640]
/-- Section 5 integer-scaled certificate datum `spdM4M12Z`. -/
def spdM4M12Z : Fin 8 → Matrix (Fin 2) (Fin 2) ℤ
  | ⟨0, _⟩ =>
    !![0, 63;
       325, 0]
  | ⟨1, _⟩ =>
    !![0, 0;
       10, 0]
  | ⟨2, _⟩ =>
    !![0, 63;
       20485, 0]
  | ⟨3, _⟩ =>
    !![0, 0;
       325, 0]
  | ⟨4, _⟩ =>
    !![0, 63;
       325, 0]
  | ⟨5, _⟩ =>
    !![0, 0;
       5, 0]
  | ⟨6, _⟩ =>
    !![0, 63;
       20485, 0]
  | ⟨7, _⟩ =>
    !![0, 0;
       325, 0]
private theorem spdM4_check :
    CheckIntSymLinfty 1600 1 1 spdM4DH spdM4DEz spdM4DEw
      spdM4DP spdM4DM spdCertAZ spdCertBZ spdCertCZ spdM4HhZ
      spdM4PposZ spdM4PnegZ spdM4M11Z spdM4M12Z
      spdM4EzZ spdM4EwZ :=
  checkIntSymLinfty_of_bool (by decide)
theorem spdM4_gain_le :
    ((spdM4EzZ : ℝ) / spdM4DEz) / ((spdM4EwZ : ℝ) / spdM4DEw) ≤
      66 / 10 := by
  norm_num [spdM4EzZ, spdM4DEz, spdM4EwZ, spdM4DEw]
theorem spdM4_isLinftyGainFeasible :
    let Hh := matOfInt spdM4DH spdM4HhZ
    let H : Matrix (Fin 2 ⊕ Fin 2) (Fin 2) ℝ := vStack Hh (-Hh)
    let P : Matrix (Fin 1 ⊕ Fin 1) (Fin 2 ⊕ Fin 2) ℝ :=
      vStack (hStack (matOfIntRows spdM4DP spdM4PposZ)
          (matOfIntRows spdM4DP spdM4PnegZ))
        (hStack (matOfIntRows spdM4DP spdM4PnegZ)
          (matOfIntRows spdM4DP spdM4PposZ))
    let M : Fin 8 → Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ := fun i ↦
      vStack (hStack (matOfIntRows (spdM4DM i) (spdM4M11Z i))
          (matOfIntRows (spdM4DM i) (spdM4M12Z i)))
        (hStack (matOfIntRows (spdM4DM i) (spdM4M12Z i))
          (matOfIntRows (spdM4DM i) (spdM4M11Z i)))
    IsLinftyGainFeasible spdCertA spdCertB spdCertC H
      ((spdM4EzZ : ℝ) / spdM4DEz) ((spdM4EwZ : ℝ) / spdM4DEw) P M :=
  isLinftyGainFeasible_of_intSym spdM4_check

/-- Section 5 integer-scaled certificate datum `spdM6DH`. -/
def spdM6DH : ℤ := 1000000
/-- Section 5 integer-scaled certificate datum `spdM6EzZ`. -/
def spdM6EzZ : ℤ := 500000
/-- Section 5 integer-scaled certificate datum `spdM6DEz`. -/
def spdM6DEz : ℤ := 87881
/-- Section 5 integer-scaled certificate datum `spdM6EwZ`. -/
def spdM6EwZ : ℤ := 95762
/-- Section 5 integer-scaled certificate datum `spdM6DEw`. -/
def spdM6DEw : ℤ := 87881
/-- Section 5 integer-scaled certificate datum `spdM6DP`. -/
def spdM6DP : Fin 1 → ℤ :=
  ![87881]
/-- Section 5 integer-scaled certificate datum `spdM6DM`. -/
def spdM6DM : Fin 8 → Fin 3 → ℤ
  | ⟨0, _⟩ =>
    ![1704360, 87881000000, 87881]
  | ⟨1, _⟩ =>
    ![213045, 21970250000, 87881]
  | ⟨2, _⟩ =>
    ![1704360, 87881000000, 87881]
  | ⟨3, _⟩ =>
    ![213045, 10985125000, 87881]
  | ⟨4, _⟩ =>
    ![109079040, 281219200000, 87881]
  | ⟨5, _⟩ =>
    ![13634880, 281219200000, 87881]
  | ⟨6, _⟩ =>
    ![109079040, 2249753600000, 87881]
  | ⟨7, _⟩ =>
    ![1704360, 35152400000, 87881]
/-- Section 5 integer-scaled certificate datum `spdM6HhZ`. -/
def spdM6HhZ : Matrix (Fin 3) (Fin 2) ℤ :=
  !![175762, 0;
     42609, 852180;
     0, 1000000]
/-- Section 5 integer-scaled certificate datum `spdM6PposZ`. -/
def spdM6PposZ : Matrix (Fin 1) (Fin 3) ℤ :=
  !![500000, 0, 0]
/-- Section 5 integer-scaled certificate datum `spdM6PnegZ`. -/
def spdM6PnegZ : Matrix (Fin 1) (Fin 3) ℤ :=
  !![0, 0, 0]
/-- Section 5 integer-scaled certificate datum `spdM6M11Z`. -/
def spdM6M11Z : Fin 8 → Matrix (Fin 3) (Fin 3) ℤ
  | ⟨0, _⟩ =>
    !![-17128818, 8740171, 0;
       0, -883204050000, 704105038269;
       39375, 0, -175762]
  | ⟨1, _⟩ =>
    !![-2812194, 2812193, 0;
       0, -290007300000, 269605617399;
       0, 0, -175762]
  | ⟨2, _⟩ =>
    !![-1090875618, 545613571, 0;
       0, -56248234050000, 51977105670969;
       39375, 0, -175762]
  | ⟨3, _⟩ =>
    !![-137030544, 69921368, 0;
       0, -7065632400000, 6543927887787;
       0, 0, -175762]
  | ⟨4, _⟩ =>
    !![-17128818, 8740171, 0;
       122234568750, -562218697500, 89421726519;
       39375, 0, -175762]
  | ⟨5, _⟩ =>
    !![-2812194, 2812193, 0;
       0, -943841940000, 509854100949;
       0, 0, -175762]
  | ⟨6, _⟩ =>
    !![-1090875618, 545613571, 0;
       0, -22610023680000, 17977908008421;
       39375, 0, -175762]
  | ⟨7, _⟩ =>
    !![-17128818, 8740171, 0;
       0, -464011680000, 384188016573;
       0, 0, -175762]
/-- Section 5 integer-scaled certificate datum `spdM6M12Z`. -/
def spdM6M12Z : Fin 8 → Matrix (Fin 3) (Fin 3) ℤ
  | ⟨0, _⟩ =>
    !![0, 8388647, 0;
       0, 0, 97492550571;
       40625, 0, 0]
  | ⟨1, _⟩ =>
    !![0, 1, 0;
       0, 0, 67311;
       80000, 0, 0]
  | ⟨2, _⟩ =>
    !![0, 545262047, 0;
       0, 0, 4189521917871;
       40625, 0, 0]
  | ⟨3, _⟩ =>
    !![0, 67109176, 0;
       0, 0, 511503704568;
       80000, 0, 0]
  | ⟨4, _⟩ =>
    !![0, 8388647, 0;
       0, 0, 89421726519;
       40625, 0, 0]
  | ⟨5, _⟩ =>
    !![0, 1, 0;
       0, 0, 172847163339;
       80000, 0, 0]
  | ⟨6, _⟩ =>
    !![0, 545262047, 0;
       0, 0, 2542990265883;
       40625, 0, 0]
  | ⟨7, _⟩ =>
    !![0, 8388647, 0;
       0, 0, 47181078963;
       80000, 0, 0]
private theorem spdM6_check :
    CheckIntSymLinfty 1600 1 1 spdM6DH spdM6DEz spdM6DEw
      spdM6DP spdM6DM spdCertAZ spdCertBZ spdCertCZ spdM6HhZ
      spdM6PposZ spdM6PnegZ spdM6M11Z spdM6M12Z
      spdM6EzZ spdM6EwZ :=
  checkIntSymLinfty_of_bool (by decide)
theorem spdM6_gain_le :
    ((spdM6EzZ : ℝ) / spdM6DEz) / ((spdM6EwZ : ℝ) / spdM6DEw) ≤
      523 / 100 := by
  norm_num [spdM6EzZ, spdM6DEz, spdM6EwZ, spdM6DEw]
theorem spdM6_isLinftyGainFeasible :
    let Hh := matOfInt spdM6DH spdM6HhZ
    let H : Matrix (Fin 3 ⊕ Fin 3) (Fin 2) ℝ := vStack Hh (-Hh)
    let P : Matrix (Fin 1 ⊕ Fin 1) (Fin 3 ⊕ Fin 3) ℝ :=
      vStack (hStack (matOfIntRows spdM6DP spdM6PposZ)
          (matOfIntRows spdM6DP spdM6PnegZ))
        (hStack (matOfIntRows spdM6DP spdM6PnegZ)
          (matOfIntRows spdM6DP spdM6PposZ))
    let M : Fin 8 → Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) ℝ := fun i ↦
      vStack (hStack (matOfIntRows (spdM6DM i) (spdM6M11Z i))
          (matOfIntRows (spdM6DM i) (spdM6M12Z i)))
        (hStack (matOfIntRows (spdM6DM i) (spdM6M12Z i))
          (matOfIntRows (spdM6DM i) (spdM6M11Z i)))
    IsLinftyGainFeasible spdCertA spdCertB spdCertC H
      ((spdM6EzZ : ℝ) / spdM6DEz) ((spdM6EwZ : ℝ) / spdM6DEw) P M :=
  isLinftyGainFeasible_of_intSym spdM6_check

/-- Section 5 integer-scaled certificate datum `spdM8DH`. -/
def spdM8DH : ℤ := 1000000
/-- Section 5 integer-scaled certificate datum `spdM8EzZ`. -/
def spdM8EzZ : ℤ := 1000000
/-- Section 5 integer-scaled certificate datum `spdM8DEz`. -/
def spdM8DEz : ℤ := 184249
/-- Section 5 integer-scaled certificate datum `spdM8EwZ`. -/
def spdM8EwZ : ℤ := 533489795153750
/-- Section 5 integer-scaled certificate datum `spdM8DEw`. -/
def spdM8DEw : ℤ := 471476346405789
/-- Section 5 integer-scaled certificate datum `spdM8DP`. -/
def spdM8DP : Fin 1 → ℤ :=
  ![184249]
/-- Section 5 integer-scaled certificate datum `spdM8DM`. -/
def spdM8DM : Fin 8 → Fin 4 → ℤ
  | ⟨0, _⟩ =>
    ![1773667693950, 29762101525647565888000000, 86869045348920217461, 850624]
  | ⟨1, _⟩ =>
    ![886833846975, 232516418169121608500000, 86869045348920217461, 13291]
  | ⟨2, _⟩ =>
    ![1773667693950, 29762101525647565888000000, 86869045348920217461, 850624]
  | ⟨3, _⟩ =>
    ![886833846975, 465032836338243217000000, 86869045348920217461, 13291]
  | ⟨4, _⟩ =>
    ![8895390243729430268006400, 5029081028328416, 86869045348920217461, 54439936]
  | ⟨5, _⟩ =>
    ![56757366206400, 29762101525647565888000000, 86869045348920217461, 850624]
  | ⟨6, _⟩ =>
    ![113514732412800, 14881050762823782944000000, 86869045348920217461, 54439936]
  | ⟨7, _⟩ =>
    ![1773667693950, 465032836338243217000000, 86869045348920217461, 850624]
/-- Section 5 integer-scaled certificate datum `spdM8HhZ`. -/
def spdM8HhZ : Matrix (Fin 4) (Fin 2) ℤ :=
  !![51339, 850624;
     17754, 985125;
     0, 1000000;
     -184249, 0]
/-- Section 5 integer-scaled certificate datum `spdM8PposZ`. -/
def spdM8PposZ : Matrix (Fin 1) (Fin 4) ℤ :=
  !![0, 0, 0, 0]
/-- Section 5 integer-scaled certificate datum `spdM8PnegZ`. -/
def spdM8PnegZ : Matrix (Fin 1) (Fin 4) ℤ :=
  !![0, 0, 0, 1000000]
/-- Section 5 integer-scaled certificate datum `spdM8M11Z`. -/
def spdM8M11Z : Fin 8 → Matrix (Fin 4) (Fin 4) ℤ
  | ⟨0, _⟩ =>
    !![-23927788339200, 19955462501915, 0, 0;
       0, -301749576463169017890000000, 253862231937053498221414901, 0;
       0, 0, -173738090697840434922, 38310910148285811836;
       4186665, 0, 0, -8557579]
  | ⟨1, _⟩ =>
    !![-16698974210550, 15845390538304, 0, 0;
       0, -4389444785037895590000000, 4130246750301904575708763, 0;
       0, 0, -173738090697840434922, 75439672427741695586;
       0, 0, 0, -184249]
  | ⟨2, _⟩ =>
    !![-1617050758151700, 1504322369600165, 0, 0;
       0, -19051873537621135527330000000, 18864532146133907631747454901, 0;
       0, 0, -173738090697840434922, 38310910148285811836;
       272133225, 0, 0, -544450699]
  | ⟨3, _⟩ =>
    !![-813260459116800, 758028844087429, 0, 0;
       0, -301749576463169017890000000, 299052210909929654987761901, 0;
       0, 0, -173738090697840434922, 75439672427741695586;
       4186665, 0, 0, -8557579]
  | ⟨4, _⟩ =>
    !![-17782391784729253630881075, 2377798047464729636363261, 0, 0;
       4227022422579474, -13706644861047369, 1936855835496145, 0;
       0, 0, -173738090697840434922, 38310910148285811836;
       4186665, 0, 0, -8557579]
  | ⟨5, _⟩ =>
    !![-180296425884150, 93144398341531, 0, 0;
       0, -268878245591757408810000000, 221235381588998012983947401, 0;
       0, 0, -173738090697840434922, 75439672427741695586;
       0, 0, 0, -184249]
  | ⟨6, _⟩ =>
    !![-1528507314999900, 1271562814417535, 0, 0;
       0, -150874788231584508945000000, 126801080929149249682032217, 0;
       0, 0, -173738090697840434922, 38310910148285811836;
       272133225, 0, 0, -544450699]
  | ⟨7, _⟩ =>
    !![-30526809712200, 26103995371583, 0, 0;
       0, -8778889570075791180000000, 8000423421848810294067059, 0;
       0, 0, -173738090697840434922, 75439672427741695586;
       4186665, 0, 0, -8557579]
/-- Section 5 integer-scaled certificate datum `spdM8M12Z`. -/
def spdM8M12Z : Fin 8 → Matrix (Fin 4) (Fin 4) ℤ
  | ⟨0, _⟩ =>
    !![0, 2265158492793, 0, 0;
       0, 0, 14711564604194889278585099, 0;
       0, 0, 0, 37132219282271339336;
       4370914, 0, 0, 0]
  | ⟨1, _⟩ =>
    !![0, 0, 0, 0;
       0, 0, 12254095986089369362, 0;
       0, 0, 0, 3457002815455586;
       184249, 0, 0, 0]
  | ⟨2, _⟩ =>
    !![0, 111021221207043, 0, 0;
       0, 0, 154165611565307265192545099, 0;
       0, 0, 0, 37132219282271339336;
       272317474, 0, 0, 0]
  | ⟨3, _⟩ =>
    !![0, 54378031357125, 0, 0;
       0, 0, 2178993991959353052394349, 0;
       0, 0, 0, 3457002815455586;
       4370914, 0, 0, 0]
  | ⟨4, _⟩ =>
    !![0, 2377798047464729636363261, 0, 4464921448978384980202809;
       0, 0, 1936855835496145, 0;
       0, 0, 0, 37132219282271339336;
       4370914, 0, 0, 0]
  | ⟨5, _⟩ =>
    !![0, 32522672518875, 0, 0;
       0, 0, 14467084080838765436052599, 0;
       0, 0, 0, 3457002815455586;
       184249, 0, 0, 0]
  | ⟨6, _⟩ =>
    !![0, 147685790534877, 0, 0;
       0, 0, 7485817341474944067967783, 0;
       0, 0, 0, 37132219282271339336;
       272317474, 0, 0, 0]
  | ⟨7, _⟩ =>
    !![0, 2715646996125, 0, 0;
       0, 0, 260094586946971036089191, 0;
       0, 0, 0, 3457002815455586;
       4370914, 0, 0, 0]
private theorem spdM8_check :
    CheckIntSymLinfty 1600 1 1 spdM8DH spdM8DEz spdM8DEw
      spdM8DP spdM8DM spdCertAZ spdCertBZ spdCertCZ spdM8HhZ
      spdM8PposZ spdM8PnegZ spdM8M11Z spdM8M12Z
      spdM8EzZ spdM8EwZ :=
  checkIntSymLinfty_of_bool (by decide)
theorem spdM8_gain_le :
    ((spdM8EzZ : ℝ) / spdM8DEz) / ((spdM8EwZ : ℝ) / spdM8DEw) ≤
      48 / 10 := by
  norm_num [spdM8EzZ, spdM8DEz, spdM8EwZ, spdM8DEw]
theorem spdM8_isLinftyGainFeasible :
    let Hh := matOfInt spdM8DH spdM8HhZ
    let H : Matrix (Fin 4 ⊕ Fin 4) (Fin 2) ℝ := vStack Hh (-Hh)
    let P : Matrix (Fin 1 ⊕ Fin 1) (Fin 4 ⊕ Fin 4) ℝ :=
      vStack (hStack (matOfIntRows spdM8DP spdM8PposZ)
          (matOfIntRows spdM8DP spdM8PnegZ))
        (hStack (matOfIntRows spdM8DP spdM8PnegZ)
          (matOfIntRows spdM8DP spdM8PposZ))
    let M : Fin 8 → Matrix (Fin 4 ⊕ Fin 4) (Fin 4 ⊕ Fin 4) ℝ := fun i ↦
      vStack (hStack (matOfIntRows (spdM8DM i) (spdM8M11Z i))
          (matOfIntRows (spdM8DM i) (spdM8M12Z i)))
        (hStack (matOfIntRows (spdM8DM i) (spdM8M12Z i))
          (matOfIntRows (spdM8DM i) (spdM8M11Z i)))
    IsLinftyGainFeasible spdCertA spdCertB spdCertC H
      ((spdM8EzZ : ℝ) / spdM8DEz) ((spdM8EwZ : ℝ) / spdM8DEw) P M :=
  isLinftyGainFeasible_of_intSym spdM8_check

/-- Section 5 integer-scaled certificate datum `spdM10DH`. -/
def spdM10DH : ℤ := 1000000
/-- Section 5 integer-scaled certificate datum `spdM10EzZ`. -/
def spdM10EzZ : ℤ := 1000000
/-- Section 5 integer-scaled certificate datum `spdM10DEz`. -/
def spdM10DEz : ℤ := 183331
/-- Section 5 integer-scaled certificate datum `spdM10EwZ`. -/
def spdM10EwZ : ℤ := 953309414725
/-- Section 5 integer-scaled certificate datum `spdM10DEw`. -/
def spdM10DEw : ℤ := 773114967709
/-- Section 5 integer-scaled certificate datum `spdM10DP`. -/
def spdM10DP : Fin 1 → ℤ :=
  ![183331]
/-- Section 5 integer-scaled certificate datum `spdM10DM`. -/
def spdM10DM : Fin 8 → Fin 5 → ℤ
  | ⟨0, _⟩ =>
    ![644224, 1536091730000, 988543453461112850000000, 6068024758554399200,
      3034012379277199600000000]
  | ⟨1, _⟩ =>
    ![10066, 96005733125, 61783965841319553125000, 379251547409649950,
      968493017886397558301320000]
  | ⟨2, _⟩ =>
    ![644224, 1536091730000, 988543453461112850000000, 6068024758554399200,
      3034012379277199600000000]
  | ⟨3, _⟩ =>
    ![10066, 96005733125, 61783965841319553125000, 379251547409649950, 189625773704824975000000]
  | ⟨4, _⟩ =>
    ![41230336, 725688013542700436480000, 494793579333760000, 6068024758554399200,
      1936986035772795116602640000]
  | ⟨5, _⟩ =>
    ![644224, 11338875211604694320000, 1977086906922225700000000, 379251547409649950,
      968493017886397558301320000]
  | ⟨6, _⟩ =>
    ![41230336, 98309870720000, 63266781021511222400000000, 6068024758554399200,
      12136049517108798400000000]
  | ⟨7, _⟩ =>
    ![644224, 1536091730000, 988543453461112850000000, 379251547409649950,
      94812886852412487500000]
/-- Section 5 integer-scaled certificate datum `spdM10HhZ`. -/
def spdM10HhZ : Matrix (Fin 5) (Fin 2) ℤ :=
  !![183331, 0;
     82671, 644224;
     25573, 942512;
     0, 1000000;
     -137354, 341654]
/-- Section 5 integer-scaled certificate datum `spdM10PposZ`. -/
def spdM10PposZ : Matrix (Fin 1) (Fin 5) ℤ :=
  !![1000000, 0, 0, 0, 0]
/-- Section 5 integer-scaled certificate datum `spdM10PnegZ`. -/
def spdM10PnegZ : Matrix (Fin 1) (Fin 5) ℤ :=
  !![0, 0, 0, 0, 0]
/-- Section 5 integer-scaled certificate datum `spdM10M11Z`. -/
def spdM10M11Z : Fin 8 → Matrix (Fin 5) (Fin 5) ℤ
  | ⟨0, _⟩ =>
    !![-6524911, 3354121, 0, 0, 0;
       0, -18746668310643, 14187481055878, 0, 0;
       0, 0, -9976518301416796626000000, 8196242133696673880969581, 0;
       0, 0, 0, -12173783491562748498, 2400946776328084249;
       10586795985142579075241123, 0, 0, 7869480005439293409857754, -30321256805545020951000000]
  | ⟨1, _⟩ =>
    !![-183331, 183331, 0, 0, 0;
       0, -1529203346622, 1452938593444, 0, 0;
       0, 0, -982174725635868035250000, 910368692759670293379049, 0;
       0, 0, 0, -909438992635100292, 441786520394875771;
       6647211226373517700963008689, 0, 0, 0, -26856023888808814054671120000]
  | ⟨2, _⟩ =>
    !![-412386031, 206284681, 0, 0, 0;
       0, -1245961618754643, 1047206764421878, 0, 0;
       0, 0, -632758893981917892126000000, 613077361207637445891917581, 0;
       0, 0, 0, -12173783491562748498, 2400946776328084249;
       639777218847145162151645123, 0, 0, 660916433226069875257049754,
       -1941749055750180768951000000]
  | ⟨3, _⟩ =>
    !![-6524911, 3354121, 0, 0, 0;
       0, -78230137749372, 66016643803819, 0, 0;
       0, 0, -39906073205667186504000000, 38715438634880968544063299, 0;
       0, 0, 0, -909438992635100292, 441786520394875771;
       40782066866650621152281417, 0, 0, 39641006937015055912520916, -121285027222180083804000000]
  | ⟨4, _⟩ =>
    !![-6524911, 3354121, 0, 0, 0;
       596318621350043736682075, -1449920949111561693289375, 138566204177839829579426, 0, 0;
       0, 339897465519268167, -1221703456535337909, 153381215318822327, 0;
       0, 0, 0, -12173783491562748498, 2400946776328084249;
       188148452215508945433549103, 0, 0, 0, -3886139570497267976827383750]
  | ⟨5, _⟩ =>
    !![-183331, 183331, 0, 0, 0;
       2396034048381894524575, -21222672449370208969375, 4909647955136045523584, 0, 0;
       0, 0, -11967641980332117893625000, 8636621827921054811265293, 0;
       0, 0, 0, -909438992635100292, 441786520394875771;
       644025481083983317439, 0, 0, 0, -2326346002226482912509960000]
  | ⟨6, _⟩ =>
    !![-412386031, 206284681, 0, 0, 0;
       0, -1196456992745427, 900951733793542, 0, 0;
       0, 0, -638497171290674984064000000, 523763175871923255656292109, 0;
       0, 0, 0, -12173783491562748498, 2400946776328084249;
       41526739397144561618055767, 0, 0, 33118809108608683005248466, -121285027222180083804000000]
  | ⟨7, _⟩ =>
    !![-6524911, 3354121, 0, 0, 0;
       0, -21137474410227, 16199963712454, 0, 0;
       0, 0, -15714795610173888564000000, 13769578399490851968303709, 0;
       0, 0, 0, -909438992635100292, 441786520394875771;
       318610447174852513548721, 0, 0, 233230723788576956444433, -910394894070174777000000]
/-- Section 5 integer-scaled certificate datum `spdM10M12Z`. -/
def spdM10M12Z : Fin 8 → Matrix (Fin 5) (Fin 5) ℤ
  | ⟨0, _⟩ =>
    !![0, 3170790, 0, 0, 0;
       0, 0, 3338951203917, 0, 0;
       0, 0, 0, 631402029473445809450419, 0;
       0, 0, 0, 0, 2290501780941084249;
       10586795985142579075241123, 0, 0, 0, 0]
  | ⟨1, _⟩ =>
    !![0, 0, 0, 0, 0;
       0, 0, 0, 0, 0;
       0, 0, 0, 1399235780433397201, 0;
       0, 0, 0, 0, 6538846875771;
       19800800786246298773763149489, 0, 0, 0, 0]
  | ⟨2, _⟩ =>
    !![0, 206101350, 0, 0, 0;
       0, 0, 197534618281917, 0, 0;
       0, 0, 0, 18532658636033769298502419, 0;
       0, 0, 0, 0, 2290501780941084249;
       639777218847145162151645123, 0, 0, 0, 0]
  | ⟨3, _⟩ =>
    !![0, 3170790, 0, 0, 0;
       0, 0, 12137229192375, 0, 0;
       0, 0, 0, 1118829937145800651462951, 0;
       0, 0, 0, 0, 6538846875771;
       40782066866650621152281417, 0, 0, 0, 0]
  | ⟨4, _⟩ =>
    !![0, 3170790, 0, 0, 0;
       0, 0, 138566204177839829579426, 0, 0;
       0, 0, 0, 153381215318822327, 0;
       0, 0, 0, 0, 2290501780941084249;
       2881967365903763871503911003, 0, 0, 0, 0]
  | ⟨5, _⟩ =>
    !![0, 0, 0, 0, 0;
       0, 0, 4909647955136045523584, 0, 0;
       0, 0, 0, 1033271875917709211199707, 0;
       0, 0, 0, 0, 6538846875771;
       1918333482012004248581680739, 0, 0, 0, 0]
  | ⟨6, _⟩ =>
    !![0, 206101350, 0, 0, 0;
       0, 0, 217410151697613, 0, 0;
       0, 0, 0, 41206050570964404530587891, 0;
       0, 0, 0, 0, 2290501780941084249;
       41526739397144561618055767, 0, 0, 0, 0]
  | ⟨7, _⟩ =>
    !![0, 3170790, 0, 0, 0;
       0, 0, 3717274646925, 0, 0;
       0, 0, 0, 796343072436359660116291, 0;
       0, 0, 0, 0, 6538846875771;
       318610447174852513548721, 0, 0, 0, 0]
private theorem spdM10_check :
    CheckIntSymLinfty 1600 1 1 spdM10DH spdM10DEz spdM10DEw
      spdM10DP spdM10DM spdCertAZ spdCertBZ spdCertCZ spdM10HhZ
      spdM10PposZ spdM10PnegZ spdM10M11Z spdM10M12Z
      spdM10EzZ spdM10EwZ :=
  checkIntSymLinfty_of_bool (by decide)
theorem spdM10_gain_le :
    ((spdM10EzZ : ℝ) / spdM10DEz) / ((spdM10EwZ : ℝ) / spdM10DEw) ≤
      443 / 100 := by
  norm_num [spdM10EzZ, spdM10DEz, spdM10EwZ, spdM10DEw]
theorem spdM10_isLinftyGainFeasible :
    let Hh := matOfInt spdM10DH spdM10HhZ
    let H : Matrix (Fin 5 ⊕ Fin 5) (Fin 2) ℝ := vStack Hh (-Hh)
    let P : Matrix (Fin 1 ⊕ Fin 1) (Fin 5 ⊕ Fin 5) ℝ :=
      vStack (hStack (matOfIntRows spdM10DP spdM10PposZ)
          (matOfIntRows spdM10DP spdM10PnegZ))
        (hStack (matOfIntRows spdM10DP spdM10PnegZ)
          (matOfIntRows spdM10DP spdM10PposZ))
    let M : Fin 8 → Matrix (Fin 5 ⊕ Fin 5) (Fin 5 ⊕ Fin 5) ℝ := fun i ↦
      vStack (hStack (matOfIntRows (spdM10DM i) (spdM10M11Z i))
          (matOfIntRows (spdM10DM i) (spdM10M12Z i)))
        (hStack (matOfIntRows (spdM10DM i) (spdM10M12Z i))
          (matOfIntRows (spdM10DM i) (spdM10M11Z i)))
    IsLinftyGainFeasible spdCertA spdCertB spdCertC H
      ((spdM10EzZ : ℝ) / spdM10DEz) ((spdM10EwZ : ℝ) / spdM10DEw) P M :=
  isLinftyGainFeasible_of_intSym spdM10_check

/-- Section 5 integer-scaled certificate datum `posNoSpeedCertAZ`. -/
@[expose] def posNoSpeedCertAZ : Fin 4 → Matrix (Fin 3) (Fin 3) ℤ
  | ⟨0, _⟩ =>
    !![0, 12250, 0;
       0, -171500, 12250;
       -534100, -175, -67130]
  | ⟨1, _⟩ =>
    !![0, 12250, 0;
       0, -171500, 24010;
       -534100, -343, -67130]
  | ⟨2, _⟩ =>
    !![0, 12250, 0;
       0, -87500, 6250;
       -534100, -175, -67130]
  | ⟨3, _⟩ =>
    !![0, 12250, 0;
       0, -87500, 12250;
       -534100, -343, -67130]

/-- Section 5 integer-scaled certificate datum `posFullCertAZ`. -/
@[expose] def posFullCertAZ : Fin 4 → Matrix (Fin 3) (Fin 3) ℤ
  | ⟨0, _⟩ =>
    !![0, 12250, 0;
       0, -171500, 12250;
       -673750, -74655, -59045]
  | ⟨1, _⟩ =>
    !![0, 12250, 0;
       0, -171500, 24010;
       -673750, -74823, -59045]
  | ⟨2, _⟩ =>
    !![0, 12250, 0;
       0, -87500, 6250;
       -673750, -74655, -59045]
  | ⟨3, _⟩ =>
    !![0, 12250, 0;
       0, -87500, 12250;
       -673750, -74823, -59045]

/-- Section 5 integer-scaled certificate datum `posCertBZ`. -/
@[expose] def posCertBZ : Matrix (Fin 3) (Fin 1) ℤ :=
  !![0;
     1;
     0]

/-- Section 5 integer-scaled certificate datum `posCertCZ`. -/
@[expose] def posCertCZ : Matrix (Fin 1) (Fin 3) ℤ :=
  !![1, 0, 0]

/-- Section 5 integer-scaled certificate datum `posNoSpeedCertA`. -/
@[expose] noncomputable def posNoSpeedCertA (i : Fin 4) : Matrix (Fin 3) (Fin 3) ℝ :=
  matOfInt 12250 (posNoSpeedCertAZ i)

/-- Section 5 integer-scaled certificate datum `posFullCertA`. -/
@[expose] noncomputable def posFullCertA (i : Fin 4) : Matrix (Fin 3) (Fin 3) ℝ :=
  matOfInt 12250 (posFullCertAZ i)

/-- Section 5 integer-scaled certificate datum `posCertB`. -/
@[expose] noncomputable def posCertB : Matrix (Fin 3) (Fin 1) ℝ := matOfInt 1 posCertBZ

/-- Section 5 integer-scaled certificate datum `posCertC`. -/
@[expose] noncomputable def posCertC : Matrix (Fin 1) (Fin 3) ℝ := matOfInt 1 posCertCZ

theorem posNoSpeedCertA_apply (i : Fin 4) :
    posNoSpeedCertA i =
      ![!![0, 1, 0; 0, -14, 1; -(218 / 5), -(1 / 70), -(137 / 25)],
        !![0, 1, 0; 0, -14, 49 / 25; -(218 / 5), -(7 / 250), -(137 / 25)],
        !![0, 1, 0; 0, -(50 / 7), 25 / 49; -(218 / 5), -(1 / 70), -(137 / 25)],
        !![0, 1, 0; 0, -(50 / 7), 1; -(218 / 5), -(7 / 250), -(137 / 25)]] i := by
  fin_cases i <;> ext r c <;> fin_cases r <;> fin_cases c <;>
    simp [posNoSpeedCertA, posNoSpeedCertAZ, matOfInt_apply] <;> norm_num

theorem posFullCertA_apply (i : Fin 4) :
    posFullCertA i =
      ![!![0, 1, 0; 0, -14, 1; -55, -(2133 / 350), -(241 / 50)],
        !![0, 1, 0; 0, -14, 49 / 25; -55, -(1527 / 250), -(241 / 50)],
        !![0, 1, 0; 0, -(50 / 7), 25 / 49; -55, -(2133 / 350), -(241 / 50)],
        !![0, 1, 0; 0, -(50 / 7), 1; -55, -(1527 / 250), -(241 / 50)]] i := by
  fin_cases i <;> ext r c <;> fin_cases r <;> fin_cases c <;>
    simp [posFullCertA, posFullCertAZ, matOfInt_apply] <;> norm_num

theorem posCertB_eq : posCertB = !![0; 1; 0] := by
  ext r c; fin_cases r <;> fin_cases c <;> simp [posCertB, posCertBZ, matOfInt_apply]

theorem posCertC_eq : posCertC = !![1, 0, 0] := by
  ext r c; fin_cases r; fin_cases c <;> simp [posCertC, posCertCZ, matOfInt_apply]

/-- Section 5 integer-scaled certificate datum `posNoSpeedDH`. -/
def posNoSpeedDH : ℤ := 1000000
/-- Section 5 integer-scaled certificate datum `posNoSpeedEzZ`. -/
def posNoSpeedEzZ : ℤ := 2100529583500000
/-- Section 5 integer-scaled certificate datum `posNoSpeedDEz`. -/
def posNoSpeedDEz : ℤ := 1482312312161509
/-- Section 5 integer-scaled certificate datum `posNoSpeedEwZ`. -/
def posNoSpeedEwZ : ℤ := 5450116220217257900000
/-- Section 5 integer-scaled certificate datum `posNoSpeedDEw`. -/
def posNoSpeedDEw : ℤ := 960295627472349702413
/-- Section 5 integer-scaled certificate datum `posNoSpeedDP`. -/
def posNoSpeedDP : Fin 1 → ℤ :=
  ![1482312312161509]
/-- Section 5 integer-scaled certificate datum `posNoSpeedDM`. -/
def posNoSpeedDM : Fin 4 → Fin 6 → ℤ
  | ⟨0, _⟩ =>
    ![259404654628264075, 531533414622081342538449343748920, 61109721748240435608100,
      15787991391951780383034718717259319511800, 1992841244683976105935260831720229703800,
      15787991391951780383034718717259319511800]
  | ⟨1, _⟩ =>
    ![926445195100943125, 317672582866294300, 52168106311533633479639737198443109000,
      12166009948607252865752964169335508751000, 13541118073060379236865706259797316046500,
      11277136708536985987881941940899513937000]
  | ⟨2, _⟩ =>
    ![259404654628264075, 3113191312089684140, 3444404174681667368879934242035414388350,
      13949888712787832741546825822041607926600, 13949888712787832741546825822041607926600,
      360659085211584355305105669786953131600]
  | ⟨3, _⟩ =>
    ![926445195100943125, 7669836980412580682062627043106000,
      365176744180735434357478160389101763000, 85162069640250770060270749185348561257000,
      38902473807759659906132824480747582354000, 3864204484409832378268989319145926410000]
/-- Section 5 integer-scaled certificate datum `posNoSpeedHhZ`. -/
def posNoSpeedHhZ : Matrix (Fin 6) (Fin 3) ℤ :=
  !![705300, 0, -92;
     560648, 302291, 44190;
     710515, -337887, 124969;
     -323829, 743395, -128792;
     1000000, 113385, 36762;
     -399246, -77817, -76052]
/-- Section 5 integer-scaled certificate datum `posNoSpeedPposZ`. -/
def posNoSpeedPposZ : Matrix (Fin 1) (Fin 6) ℤ :=
  !![2096588395500000, 0, 0, 0, 3419617000000, 0]
/-- Section 5 integer-scaled certificate datum `posNoSpeedPnegZ`. -/
def posNoSpeedPnegZ : Matrix (Fin 1) (Fin 6) ℤ :=
  !![0, 0, 0, 521571000000, 0, 0]
/-- Section 5 integer-scaled certificate datum `posNoSpeedM11Z`. -/
def posNoSpeedM11Z : Fin 4 → Matrix (Fin 6) (Fin 6) ℤ
  | ⟨0, _⟩ =>
    !![-723326978336909824, 4863166902291, 0, 160227801499618040, 563089450503487202, 0;
       0, -4552020163124905567153232234129185, 2586997003620862507140502653442193, 0,
       256139056971056782140238871399163, 0;
       0, 115628060269884848854257, -787124301916159472711410, 74933514096848834740737, 0, 0;
       65400335949333720816133738799606738820106, 0, 0,
       -220314846164100504603045055671326648960280, 8063132024085698324030007390299531847657,
       72177035248897457498173548669498091278560;
       4719951576450897393194912149913460384506, 0, 0, 0,
       -6702477062973173788426791402639679448688, 73175250714407807501178832888942030261;
       49503396025736457299031770818224763745263, 0, 0, 6210699548400310343115704660908729828920,
       0, -80919276508090617677037244605628395312040]
  | ⟨1, _⟩ =>
    !![-2583315245620668136, 17368460513481, 0, 572243174153757800, 2011037334545883374, 0;
       0, -3752259245600177551, 678388063562007218, 0, 0, 0;
       0, 185016986690851281950030308943698929105, -649356023003575668114006890043170079176,
       145448032766252270850180060826008503957, 73402122144765542702277526167638543257, 0;
       0, 38315150141359595820952410426299442123296, 0,
       -191145047564706899263211320165102405673848, 40071353914203068172601234276851056508295, 0;
       0, 0, 7029476757931264986489533732182516758932, 0,
       -27763507778102982841440520954855293669884, 4365786731359091681498119035442264558511;
       33054450990767416601524535930970049576997, 0, 0, 5433980513384711616554829478411904264424,
       0, -48418851431149312833869809174434890421176]
  | ⟨2, _⟩ =>
    !![-723326978336909824, 4863166902291, 0, 160227801499618040, 563089450503487202, 0;
       0, -14246217901730932307, 5053599459847397242, 0, 0, 0;
       0, 0, -36420824631386142075023863990675257975004,
       5659236941705700095718299907747716063226, 0, 0;
       22253875377817487914581925722692071440038, 0, 0,
       -109814036198892581547172478023413165611880, 27890358818860864591378699772596683499279, 0;
       10662580002293077065879852180166310855942, 0, 0, 7732908090914155857888154076242819754680,
       -27375383047719142073131853010243023518416, 1489497438217167234570773156016603747;
       1163871709697738163496527525310045135001, 0, 0, 0, 0,
       -1975286312869592030866098200031262290532]
  | ⟨3, _⟩ =>
    !![-2583315245620668136, 17368460513481, 0, 572243174153757800, 2011037334545883374, 0;
       0, -49565431320663448258092889690089756, 128912432702858221898780132226513, 0, 0, 0;
       0, 277048392680888776271343806902942596735, -3104320088676229948880974532736062251832,
       1033183038949348952012623671019495425659, 60619677648463156255010850835419611479, 0;
       0, 417799224064555291641205296786747787223072, 0,
       -814876790894246916550699668161407216156936, 4773289220155042677836759868602801024665, 0;
       0, 17313475942242019432634335312990351695131, 0,
       13193576904555776428199321310215354238072, -67788090401110234107559730163261865090513,
       6123421143465219513767432676915812225155;
       12035939274168358052779403366400866900045, 0, 0, 0, 0,
       -18878618815005269585780311408589544006836]
/-- Section 5 integer-scaled certificate datum `posNoSpeedM12Z`. -/
def posNoSpeedM12Z : Fin 4 → Matrix (Fin 6) (Fin 6) ℤ
  | ⟨0, _⟩ =>
    !![0, 4863166902291, 0, 0, 0, 0;
       0, 0, 796964396248934954723260598328153, 0, 0, 0;
       0, 0, 0, 74933514096848834740737, 0, 404441359497087496735669;
       0, 0, 0, 0, 8063132024085698324030007390299531847657, 0;
       0, 0, 0, 553758419431250092387420843016640760760, 0,
       73175250714407807501178832888942030261;
       18232461720100515279008143963545974264877, 0, 0, 0, 0, 0]
  | ⟨1, _⟩ =>
    !![0, 17368460513481, 0, 0, 0, 0;
       0, 0, 0, 0, 0, 2528859560016444543;
       0, 0, 0, 145448032766252270850180060826008503957, 0, 0;
       21357502708577543734552324409296910530462, 0, 0, 0,
       40071353914203068172601234276851056508295, 0;
       0, 0, 0, 3288590268323650006386891283811108078180, 0,
       4365786731359091681498119035442264558511;
       4949906202816231218732140077232274099055, 0, 0, 0, 0, 0]
  | ⟨2, _⟩ =>
    !![0, 4863166902291, 0, 0, 0, 0;
       0, 0, 2828877857472502992, 0, 0, 1022626688598119331;
       0, 0, 0, 9301862890636496604609367479698724559512, 0,
       14854518264980554382456008833165102316231;
       0, 0, 0, 0, 813741325641368433383221071179374804463, 0;
       0, 0, 0, 0, 0, 1489497438217167234570773156016603747;
       331765413965644673753402968646442506247, 320365182097646035447635787167583584524, 0, 0, 0,
       0]
  | ⟨3, _⟩ =>
    !![0, 17368460513481, 0, 0, 0, 0;
       1286418598793516483864434276052302, 0, 128912432702858221898780132226513, 0, 0,
       34862512796689648778531775877402628;
       0, 0, 0, 1033183038949348952012623671019495425659, 0, 0;
       28223180184836176016292034206826246860034, 0, 0, 0,
       4773289220155042677836759868602801024665, 0;
       0, 0, 0, 0, 0, 6123421143465219513767432676915812225155;
       2305169946394139193152683878008376665619, 2830895232565309930899667890174681890172, 0, 0,
       0, 0]
private theorem posNoSpeed_check :
    CheckIntSymLinfty 12250 1 1 posNoSpeedDH posNoSpeedDEz posNoSpeedDEw
      posNoSpeedDP posNoSpeedDM posNoSpeedCertAZ posCertBZ posCertCZ posNoSpeedHhZ
      posNoSpeedPposZ posNoSpeedPnegZ posNoSpeedM11Z posNoSpeedM12Z
      posNoSpeedEzZ posNoSpeedEwZ :=
  checkIntSymLinfty_of_bool (by decide)
theorem posNoSpeed_gain_le :
    ((posNoSpeedEzZ : ℝ) / posNoSpeedDEz) / ((posNoSpeedEwZ : ℝ) / posNoSpeedDEw) ≤
      26 / 100 := by
  norm_num [posNoSpeedEzZ, posNoSpeedDEz, posNoSpeedEwZ, posNoSpeedDEw]
theorem posNoSpeed_isLinftyGainFeasible :
    let Hh := matOfInt posNoSpeedDH posNoSpeedHhZ
    let H : Matrix (Fin 6 ⊕ Fin 6) (Fin 3) ℝ := vStack Hh (-Hh)
    let P : Matrix (Fin 1 ⊕ Fin 1) (Fin 6 ⊕ Fin 6) ℝ :=
      vStack (hStack (matOfIntRows posNoSpeedDP posNoSpeedPposZ)
          (matOfIntRows posNoSpeedDP posNoSpeedPnegZ))
        (hStack (matOfIntRows posNoSpeedDP posNoSpeedPnegZ)
          (matOfIntRows posNoSpeedDP posNoSpeedPposZ))
    let M : Fin 4 → Matrix (Fin 6 ⊕ Fin 6) (Fin 6 ⊕ Fin 6) ℝ := fun i ↦
      vStack (hStack (matOfIntRows (posNoSpeedDM i) (posNoSpeedM11Z i))
          (matOfIntRows (posNoSpeedDM i) (posNoSpeedM12Z i)))
        (hStack (matOfIntRows (posNoSpeedDM i) (posNoSpeedM12Z i))
          (matOfIntRows (posNoSpeedDM i) (posNoSpeedM11Z i)))
    IsLinftyGainFeasible posNoSpeedCertA posCertB posCertC H
      ((posNoSpeedEzZ : ℝ) / posNoSpeedDEz) ((posNoSpeedEwZ : ℝ) / posNoSpeedDEw) P M :=
  isLinftyGainFeasible_of_intSym posNoSpeed_check

/-- Section 5 integer-scaled certificate datum `posFullDH`. -/
def posFullDH : ℤ := 1000000
/-- Section 5 integer-scaled certificate datum `posFullEzZ`. -/
def posFullEzZ : ℤ := 7887820442000000
/-- Section 5 integer-scaled certificate datum `posFullDEz`. -/
def posFullDEz : ℤ := 4848450760568213
/-- Section 5 integer-scaled certificate datum `posFullEwZ`. -/
def posFullEwZ : ℤ := 3709986179490235051250
/-- Section 5 integer-scaled certificate datum `posFullDEw`. -/
def posFullDEw : ℤ := 406550486893723985813
/-- Section 5 integer-scaled certificate datum `posFullDP`. -/
def posFullDP : Fin 1 → ℤ :=
  ![4848450760568213]
/-- Section 5 integer-scaled certificate datum `posFullDM`. -/
def posFullDM : Fin 4 → Fin 6 → ℤ
  | ⟨0, _⟩ =>
    ![11732097049961414339555317772518321600, 6167778213327678577295816204741086400,
      6881330266078129353318975551221860641600, 11732097049961414339555317772518321600,
      63714116566105273080764077186496800, 1626201947574895943252000]
  | ⟨1, _⟩ =>
    ![58660485249807071697776588862591608000, 30838891066638392886479081023705432000,
      22924976281650338307189722612473413608000, 58660485249807071697776588862591608000,
      74870533338903298210647800487484000, 34406651330390646766594877756109303208000]
  | ⟨2, _⟩ =>
    ![11732097049961414339555317772518321600, 43174447493293750041070713433187604800,
      6881330266078129353318975551221860641600, 11732097049961414339555317772518321600,
      22598064917246546000, 1626201947574895943252000]
  | ⟨3, _⟩ =>
    ![58660485249807071697776588862591608000, 30838891066638392886479081023705432000,
      15769120139114026960436901240246097352000, 58660485249807071697776588862591608000,
      547614238972622850159318232500000, 55192620993840277665435536973630371896000]
/-- Section 5 integer-scaled certificate datum `posFullHhZ`. -/
def posFullHhZ : Matrix (Fin 6) (Fin 3) ℤ :=
  !![642203, 1, 2411;
     518935, 251091, 8581;
     660775, -474169, 109772;
     687186, -257, 114092;
     1000000, 71962, 33766;
     -253800, 423827, -74679]
/-- Section 5 integer-scaled certificate datum `posFullPposZ`. -/
def posFullPposZ : Matrix (Fin 1) (Fin 6) ℤ :=
  !![7724382592000000, 0, 104817000000, 0, 0, 0]
/-- Section 5 integer-scaled certificate datum `posFullPnegZ`. -/
def posFullPnegZ : Matrix (Fin 1) (Fin 6) ℤ :=
  !![0, 0, 0, 163333033000000, 0, 0]
/-- Section 5 integer-scaled certificate datum `posFullM11Z`. -/
def posFullM11Z : Fin 4 → Matrix (Fin 6) (Fin 6) ℤ
  | ⟨0, _⟩ =>
    !![-130879442898518053901941876560365941312, 1079016668048666102883002472474893, 0, 0,
       102201180216423050366315114475041771088, 0;
       0, -85381736755186868218947339226608361664, 13844861057804172580904081040909945651,
       6914329022292879836956520769969069440, 36645227692868477992612986862819465776, 0;
       0, 0, -96241612625256630429233945420260403578624,
       49271757902821187610347163097860938643071, 0, 0;
       0, 0, 0, -55154115484660752152793447018404241728, 14144004603314951193630913529785701, 0;
       97683910627628367941995764746332800, 0, 1068900008030731665823103396693184, 0,
       -181764600158012413290417157919697904, 20585652894070642879660890512828103;
       3554756156795317897625550, 0, 0, 0, 4341274666358551861216431, -22734529182336604006239866]
  | ⟨1, _⟩ =>
    !![-654363581445937909896774073024946322752, 5917504610867392136705847927945409, 0, 0,
       510978974943904832929154375406268175760, 0;
       0, -407460293881841073399635623339108663744, 51454789478640610762267870804852625535,
       118273435748579510595273410577743578240, 115614989553894515141978123591660158704, 0;
       59865318697030552737445550926749562803200, 0, -315664638333353268145432286013859407185664,
       62436515573682528941599814866107564671843, 31728986830119742183026610965092864580448, 0;
       0, 0, 0, -275557288728591534555740439296303990848, 205064210058032195711900475028196217, 0;
       0, 0, 9107283374595676374033831909868224, 25011532375524644496373699314422400,
       -162249753638533218614877611936645008, 39482068112712709557491028751844157;
       135187635329523483840792198248391574217177, 0, 0,
       69504881267977160560674550176129800416000, 0, -538013851590900453621704398189275331674976]
  | ⟨2, _⟩ =>
    !![-130880805015191040272475745339962152512, 1025692071797081299275977883326093, 0, 0,
       102202296910583495131294999488690097488, 0;
       0, -255656919749487313812985636993992112448, 18523049895614622346182443214606249957,
       23626459186082352882942870222121854080, 96057155301255559644690193758658212432, 0;
       0, 0, -92935767882872766095343955949031041069824,
       12408605393619707824690389208357138899071, 0, 0;
       0, 0, 0, -55063633056464244936365608530975364928, 439583366657656666625594118544101, 0;
       0, 0, 0, 0, -36341186221653792527, 21110497491484244922;
       272665476322442731994550, 0, 0, 0, 4141052218932943173149631, -11546751905532347737871066]
  | ⟨3, _⟩ =>
    !![-654370126230169371487183045098753380672, 5394869975101577806662497802727489, 0, 0,
       510984557528500903087385064444361537680, 0;
       0, -172697948530137902345463197012254350784, 4166848534683264885840909945153239295,
       59580200219791175577270582854146176640, 34121761618894370858662446707802019824, 0;
       63712374886716292100673826858540714944, 0, -112296976929318287870757137869745706537280,
       6688600251123589593234059422814466638327, 0, 0;
       0, 0, 0, -275041369219512307920279417153522107968, 70747108666217912890759492847190777, 0;
       0, 802429390251829402660474245187520, 0, 0, -1401905672053909062266278989995864,
       181976115490389664952065837857059;
       11003287174878499237548831002132099008595, 108896448342593928353727704275040825473728, 0,
       87976077871065068486203745239829931718720, 0, -432344477570430239971379954754175561977568]
/-- Section 5 integer-scaled certificate datum `posFullM12Z`. -/
def posFullM12Z : Fin 4 → Matrix (Fin 6) (Fin 6) ℤ
  | ⟨0, _⟩ =>
    !![0, 1079016668048666102883002472474893, 0, 28675997587227030156061195128494868224, 0, 0;
       0, 0, 13844861057804172580904081040909945651, 0, 0, 0;
       0, 0, 0, 17188799013697711159902271851453586214271, 0,
       5260705424278322744109998183414260416;
       54164332710652098933855973913242619264, 0, 0, 0, 948123955713194096274997557353317765, 0;
       0, 0, 0, 0, 0, 20585652894070642879660890512828103;
       3554756156795317897625550, 0, 0, 4994172952408184945507800, 0, 0]
  | ⟨1, _⟩ =>
    !![0, 5917504610867392136705847927945409, 0, 143372236185151961946547281163400495104, 0, 0;
       0, 0, 51454789478640610762267870804852625535, 0, 0, 0;
       0, 0, 0, 62436515573682528941599814866107564671843, 0, 0;
       269064952139359156852470822799047677824, 0, 0, 0, 6149698310713624650213492850835521817, 0;
       0, 0, 0, 0, 0, 39482068112712709557491028751844157;
       135187635329523483840792198248391574217177, 0, 65061041298722435235438143877424609319232,
       0, 0, 0]
  | ⟨2, _⟩ =>
    !![0, 1025692071797081299275977883326093, 0, 28676349658932074931222392943621050624, 0, 0;
       0, 0, 18523049895614622346182443214606249957, 0, 0, 0;
       0, 0, 0, 1640663282325385396180209946363686950271, 0,
       49110704203614219538232956321547750759616;
       53814268725694601706651697557016340864, 0, 0, 0, 1221409933710841401578440745561960965, 0;
       0, 0, 0, 390744012208607400, 0, 0;
       272665476322442731994550, 0, 0, 570799483975287696467800, 0, 0]
  | ⟨3, _⟩ =>
    !![0, 5394869975101577806662497802727489, 0, 143374243654058885007385650899364626944, 0, 0;
       0, 0, 4166848534683264885840909945153239295, 0, 0, 0;
       0, 0, 0, 37311042243414549257278081011852978925239, 0, 0;
       267382942591873528117364999830633792384, 0, 0, 0, 7450105450511841032679434658648529817, 0;
       0, 0, 0, 0, 0, 57886851504372712549745579570035;
       11003287174878499237548831002132099008595, 0, 0, 0, 0, 0]
private theorem posFull_check :
    CheckIntSymLinfty 12250 1 1 posFullDH posFullDEz posFullDEw
      posFullDP posFullDM posFullCertAZ posCertBZ posCertCZ posFullHhZ
      posFullPposZ posFullPnegZ posFullM11Z posFullM12Z
      posFullEzZ posFullEwZ :=
  checkIntSymLinfty_of_bool (by decide)
theorem posFull_gain_le :
    ((posFullEzZ : ℝ) / posFullDEz) / ((posFullEwZ : ℝ) / posFullDEw) ≤
      18 / 100 := by
  norm_num [posFullEzZ, posFullDEz, posFullEwZ, posFullDEw]
theorem posFull_isLinftyGainFeasible :
    let Hh := matOfInt posFullDH posFullHhZ
    let H : Matrix (Fin 6 ⊕ Fin 6) (Fin 3) ℝ := vStack Hh (-Hh)
    let P : Matrix (Fin 1 ⊕ Fin 1) (Fin 6 ⊕ Fin 6) ℝ :=
      vStack (hStack (matOfIntRows posFullDP posFullPposZ)
          (matOfIntRows posFullDP posFullPnegZ))
        (hStack (matOfIntRows posFullDP posFullPnegZ)
          (matOfIntRows posFullDP posFullPposZ))
    let M : Fin 4 → Matrix (Fin 6 ⊕ Fin 6) (Fin 6 ⊕ Fin 6) ℝ := fun i ↦
      vStack (hStack (matOfIntRows (posFullDM i) (posFullM11Z i))
          (matOfIntRows (posFullDM i) (posFullM12Z i)))
        (hStack (matOfIntRows (posFullDM i) (posFullM12Z i))
          (matOfIntRows (posFullDM i) (posFullM11Z i)))
    IsLinftyGainFeasible posFullCertA posCertB posCertC H
      ((posFullEzZ : ℝ) / posFullDEz) ((posFullEwZ : ℝ) / posFullDEw) P M :=
  isLinftyGainFeasible_of_intSym posFull_check


end Papers.arxiv_2207_04334
