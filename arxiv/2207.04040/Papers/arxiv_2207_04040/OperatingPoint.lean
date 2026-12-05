module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yunus Can Gültekin, Frans M. J. Willems,
   Alex Alvarado, "Log-CCDM: Distribution Matching via Multiplication-free Arithmetic Coding",
   arXiv:2207.04040 (v1), https://arxiv.org/abs/2207.04040, DOI:
   https://doi.org/10.1109/ISIT50566.2022.9834834. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2207_04040.RateLoss

import Mathlib.Tactic

/-!
# Section IV-C Operating Point (`N = 1024, S = 512, M = 1024, C = [768, 256]`)

This module verifies the concrete Log-CCDM operating-point claim in Section IV-C (line 838) of
Gültekin, Willems, and Alvarado, *Log-CCDM: Distribution Matching via Multiplication-free Arithmetic
Coding* (`arXiv:2207.04040v1`), under standard Lean axioms:

* At `S = 512`, `M = 1024`, and `C = [768, 256]` (`N = 1024`),
  `418816 ≤ logCCDMGamma 512 1024 768 256 < 419328`, so
  `logCCDMMaxK 512 1024 768 256 = 818` and
  `logCCDMRate 512 1024 768 256 = 818 / 1024` (`0.7988 < 818 / 1024 < 0.7989`), and
  `logCCDMMatch 512 1024 768 256` is injective and left-inverted by `logCCDMDematch` on `818`-bit
  inputs.

## Main declarations

* `Papers.«arxiv-2207.04040».section4c_operating_point_512_1024`.

## Source correspondence

* `Main_logCCDM_CamRead.tex` (`arXiv:2207.04040v1`):
  * Section IV-C (line 838) and Figure 4 (`\label{fig:ratelosses}`):
    `section4c_operating_point_512_1024`.
-/

public section

namespace Papers.arxiv_2207_04040

open InformationTheory

section OperatingPointData

private def pow512 (x : ℕ) : ℕ :=
  let x2 := x * x
  let x4 := x2 * x2
  let x8 := x4 * x4
  let x16 := x8 * x8
  let x32 := x16 * x16
  let x64 := x32 * x32
  let x128 := x64 * x64
  let x256 := x128 * x128
  x256 * x256

private lemma pow512_eq (x : ℕ) : pow512 x = x ^ (256 + 256) := by
  dsimp only [pow512]
  ring

private def listAt : List ℕ → ℕ → ℕ
  | [], _ => 0
  | a :: _, 0 => a
  | _ :: rest, i + 1 => listAt rest i

private def listAtList : List (List ℕ) → ℕ → List ℕ
  | [], _ => []
  | a :: _, 0 => a
  | _ :: rest, i + 1 => listAtList rest i

private def getChunk (tbl : List (List ℕ)) (idx : ℕ) : ℕ :=
  listAt (listAtList tbl (idx / 16)) (idx % 16)

private def fBlocks512 : List (List ℕ) := [
  [1023, 1022, 1020, 1019, 1018, 1016, 1015, 1013, 1012, 1011, 1009, 1008, 1007, 1005, 1004, 1003],
  [1001, 1000, 998, 997, 996, 994, 993, 992, 990, 989, 988, 986, 985, 984, 982, 981],
  [980, 978, 977, 976, 974, 973, 972, 971, 969, 968, 967, 965, 964, 963, 961, 960],
  [959, 957, 956, 955, 954, 952, 951, 950, 948, 947, 946, 945, 943, 942, 941, 940],
  [938, 937, 936, 934, 933, 932, 931, 929, 928, 927, 926, 924, 923, 922, 921, 919],
  [918, 917, 916, 914, 913, 912, 911, 909, 908, 907, 906, 905, 903, 902, 901, 900],
  [898, 897, 896, 895, 894, 892, 891, 890, 889, 888, 886, 885, 884, 883, 882, 880],
  [879, 878, 877, 876, 874, 873, 872, 871, 870, 869, 867, 866, 865, 864, 863, 862],
  [860, 859, 858, 857, 856, 855, 853, 852, 851, 850, 849, 848, 847, 845, 844, 843],
  [842, 841, 840, 839, 837, 836, 835, 834, 833, 832, 831, 830, 828, 827, 826, 825],
  [824, 823, 822, 821, 820, 818, 817, 816, 815, 814, 813, 812, 811, 810, 808, 807],
  [806, 805, 804, 803, 802, 801, 800, 799, 798, 797, 795, 794, 793, 792, 791, 790],
  [789, 788, 787, 786, 785, 784, 783, 782, 781, 779, 778, 777, 776, 775, 774, 773],
  [772, 771, 770, 769, 768, 767, 766, 765, 764, 763, 762, 761, 760, 759, 758, 757],
  [756, 755, 754, 753, 752, 751, 750, 748, 747, 746, 745, 744, 743, 742, 741, 740],
  [739, 738, 737, 736, 735, 734, 733, 732, 731, 730, 729, 729, 728, 727, 726, 725],
  [724, 723, 722, 721, 720, 719, 718, 717, 716, 715, 714, 713, 712, 711, 710, 709],
  [708, 707, 706, 705, 704, 703, 702, 701, 700, 700, 699, 698, 697, 696, 695, 694],
  [693, 692, 691, 690, 689, 688, 687, 686, 685, 685, 684, 683, 682, 681, 680, 679],
  [678, 677, 676, 675, 674, 674, 673, 672, 671, 670, 669, 668, 667, 666, 665, 664],
  [664, 663, 662, 661, 660, 659, 658, 657, 656, 656, 655, 654, 653, 652, 651, 650],
  [649, 648, 648, 647, 646, 645, 644, 643, 642, 642, 641, 640, 639, 638, 637, 636],
  [635, 635, 634, 633, 632, 631, 630, 629, 629, 628, 627, 626, 625, 624, 624, 623],
  [622, 621, 620, 619, 619, 618, 617, 616, 615, 614, 614, 613, 612, 611, 610, 609],
  [609, 608, 607, 606, 605, 604, 604, 603, 602, 601, 600, 600, 599, 598, 597, 596],
  [596, 595, 594, 593, 592, 592, 591, 590, 589, 588, 588, 587, 586, 585, 584, 584],
  [583, 582, 581, 580, 580, 579, 578, 577, 576, 576, 575, 574, 573, 573, 572, 571],
  [570, 570, 569, 568, 567, 566, 566, 565, 564, 563, 563, 562, 561, 560, 560, 559],
  [558, 557, 557, 556, 555, 554, 554, 553, 552, 551, 551, 550, 549, 548, 548, 547],
  [546, 545, 545, 544, 543, 542, 542, 541, 540, 540, 539, 538, 537, 537, 536, 535],
  [534, 534, 533, 532, 532, 531, 530, 529, 529, 528, 527, 527, 526, 525, 524, 524],
  [523, 522, 522, 521, 520, 519, 519, 518, 517, 517, 516, 515, 515, 514, 513, 512]
]

private def lbMOddChunks : List (List ℕ) := [
  [0, 810, 1187, 1436, 1621, 1769, 1893, 1998, 2091, 2173, 2247, 2314, 2376, 2433, 2485, 2535],
  [2581, 2624, 2665, 2704, 2741, 2776, 2810, 2842, 2873, 2902, 2931, 2958, 2985, 3010, 3035, 3059],
  [3082, 3104, 3126, 3147, 3167, 3187, 3207, 3226, 3244, 3262, 3280, 3297, 3314, 3330, 3346, 3362],
  [3377, 3392, 3407, 3422, 3436, 3450, 3463, 3477, 3490, 3503, 3516, 3528, 3541, 3553, 3565, 3576],
  [3588, 3599, 3610, 3621, 3632, 3643, 3654, 3664, 3674, 3684, 3694, 3704, 3714, 3724, 3733, 3742],
  [3752, 3761, 3770, 3779, 3787, 3796, 3805, 3813, 3822, 3830, 3838, 3846, 3854, 3862, 3870, 3878],
  [3886, 3893, 3901, 3908, 3916, 3923, 3930, 3937, 3944, 3951, 3958, 3965, 3972, 3979, 3986, 3992],
  [3999, 4005, 4012, 4018, 4025, 4031, 4037, 4043, 4050, 4056, 4062, 4068, 4074, 4080, 4085, 4091],
  [4097, 4103, 4108, 4114, 4120, 4125, 4131, 4136, 4142, 4147, 4152, 4158, 4163, 4168, 4173, 4179],
  [4184, 4189, 4194, 4199, 4204, 4209, 4214, 4219, 4224, 4228, 4233, 4238, 4243, 4247, 4252, 4257],
  [4261, 4266, 4270, 4275, 4279, 4284, 4288, 4293, 4297, 4302, 4306, 4310, 4315, 4319, 4323, 4327],
  [4331, 4336, 4340, 4344, 4348, 4352, 4356, 4360, 4364, 4368, 4372, 4376, 4380, 4384, 4388, 4392],
  [4396, 4399, 4403, 4407, 4411, 4415, 4418, 4422, 4426, 4429, 4433, 4437, 4440, 4444, 4447, 4451],
  [4455, 4458, 4462, 4465, 4469, 4472, 4476, 4479, 4482, 4486, 4489, 4493, 4496, 4499, 4503, 4506],
  [4509, 4512, 4516, 4519, 4522, 4525, 4529, 4532, 4535, 4538, 4541, 4545, 4548, 4551, 4554, 4557],
  [4560, 4563, 4566, 4569, 4572, 4575, 4578, 4581, 4584, 4587, 4590, 4593, 4596, 4599, 4602, 4605],
  [4608, 4610, 4613, 4616, 4619, 4622, 4625, 4627, 4630, 4633, 4636, 4639, 4641, 4644, 4647, 4650],
  [4652, 4655, 4658, 4660, 4663, 4666, 4668, 4671, 4674, 4676, 4679, 4682, 4684, 4687, 4689, 4692],
  [4694, 4697, 4700, 4702, 4705, 4707, 4710, 4712, 4715, 4717, 4720, 4722, 4725, 4727, 4729, 4732],
  [4734, 4737, 4739, 4742, 4744, 4746, 4749, 4751, 4753, 4756, 4758, 4761, 4763, 4765, 4768, 4770],
  [4772, 4774, 4777, 4779, 4781, 4784, 4786, 4788, 4790, 4793, 4795, 4797, 4799, 4802, 4804, 4806],
  [4808, 4810, 4813, 4815, 4817, 4819, 4821, 4823, 4825, 4828, 4830, 4832, 4834, 4836, 4838, 4840],
  [4842, 4845, 4847, 4849, 4851, 4853, 4855, 4857, 4859, 4861, 4863, 4865, 4867, 4869, 4871, 4873],
  [4875, 4877, 4879, 4881, 4883, 4885, 4887, 4889, 4891, 4893, 4895, 4897, 4899, 4901, 4903, 4905],
  [4907, 4909, 4910, 4912, 4914, 4916, 4918, 4920, 4922, 4924, 4926, 4927, 4929, 4931, 4933, 4935],
  [4937, 4939, 4940, 4942, 4944, 4946, 4948, 4950, 4951, 4953, 4955, 4957, 4959, 4960, 4962, 4964],
  [4966, 4967, 4969, 4971, 4973, 4974, 4976, 4978, 4980, 4981, 4983, 4985, 4987, 4988, 4990, 4992],
  [4994, 4995, 4997, 4999, 5000, 5002, 5004, 5005, 5007, 5009, 5010, 5012, 5014, 5015, 5017, 5019],
  [5020, 5022, 5024, 5025, 5027, 5029, 5030, 5032, 5033, 5035, 5037, 5038, 5040, 5041, 5043, 5045],
  [5046, 5048, 5049, 5051, 5053, 5054, 5056, 5057, 5059, 5060, 5062, 5064, 5065, 5067, 5068, 5070],
  [5071, 5073, 5074, 5076, 5077, 5079, 5080, 5082, 5083, 5085, 5086, 5088, 5089, 5091, 5092, 5094],
  [5095, 5097, 5098, 5100, 5101, 5103, 5104, 5106, 5107, 5109, 5110, 5112, 5113, 5115, 5116, 5117]
]

private def ubPOddChunks : List (List ℕ) := [
  [0, 813, 1191, 1439, 1625, 1773, 1896, 2002, 2095, 2177, 2251, 2318, 2379, 2436, 2489, 2538],
  [2585, 2628, 2669, 2708, 2745, 2780, 2814, 2846, 2877, 2906, 2935, 2962, 2988, 3014, 3038, 3062],
  [3085, 3108, 3129, 3151, 3171, 3191, 3210, 3229, 3248, 3266, 3283, 3301, 3317, 3334, 3350, 3366],
  [3381, 3396, 3411, 3425, 3440, 3453, 3467, 3481, 3494, 3507, 3519, 3532, 3544, 3556, 3568, 3580],
  [3592, 3603, 3614, 3625, 3636, 3647, 3657, 3668, 3678, 3688, 3698, 3708, 3718, 3727, 3737, 3746],
  [3755, 3764, 3773, 3782, 3791, 3800, 3808, 3817, 3825, 3834, 3842, 3850, 3858, 3866, 3874, 3881],
  [3889, 3897, 3904, 3912, 3919, 3926, 3934, 3941, 3948, 3955, 3962, 3969, 3976, 3983, 3989, 3996],
  [4002, 4009, 4016, 4022, 4028, 4035, 4041, 4047, 4053, 4059, 4065, 4071, 4077, 4083, 4089, 4095],
  [4101, 4106, 4112, 4118, 4123, 4129, 4134, 4140, 4145, 4151, 4156, 4161, 4167, 4172, 4177, 4182],
  [4187, 4192, 4198, 4203, 4208, 4213, 4217, 4222, 4227, 4232, 4237, 4242, 4246, 4251, 4256, 4260],
  [4265, 4270, 4274, 4279, 4283, 4288, 4292, 4296, 4301, 4305, 4310, 4314, 4318, 4322, 4327, 4331],
  [4335, 4339, 4343, 4348, 4352, 4356, 4360, 4364, 4368, 4372, 4376, 4380, 4384, 4388, 4392, 4395],
  [4399, 4403, 4407, 4411, 4414, 4418, 4422, 4426, 4429, 4433, 4437, 4440, 4444, 4448, 4451, 4455],
  [4458, 4462, 4465, 4469, 4472, 4476, 4479, 4483, 4486, 4489, 4493, 4496, 4500, 4503, 4506, 4510],
  [4513, 4516, 4519, 4523, 4526, 4529, 4532, 4536, 4539, 4542, 4545, 4548, 4551, 4554, 4558, 4561],
  [4564, 4567, 4570, 4573, 4576, 4579, 4582, 4585, 4588, 4591, 4594, 4597, 4600, 4603, 4605, 4608],
  [4611, 4614, 4617, 4620, 4623, 4626, 4628, 4631, 4634, 4637, 4640, 4642, 4645, 4648, 4651, 4653],
  [4656, 4659, 4661, 4664, 4667, 4669, 4672, 4675, 4677, 4680, 4683, 4685, 4688, 4690, 4693, 4696],
  [4698, 4701, 4703, 4706, 4708, 4711, 4713, 4716, 4718, 4721, 4723, 4726, 4728, 4731, 4733, 4736],
  [4738, 4740, 4743, 4745, 4748, 4750, 4752, 4755, 4757, 4759, 4762, 4764, 4767, 4769, 4771, 4774],
  [4776, 4778, 4780, 4783, 4785, 4787, 4790, 4792, 4794, 4796, 4799, 4801, 4803, 4805, 4807, 4810],
  [4812, 4814, 4816, 4818, 4821, 4823, 4825, 4827, 4829, 4831, 4833, 4836, 4838, 4840, 4842, 4844],
  [4846, 4848, 4850, 4852, 4854, 4857, 4859, 4861, 4863, 4865, 4867, 4869, 4871, 4873, 4875, 4877],
  [4879, 4881, 4883, 4885, 4887, 4889, 4891, 4893, 4895, 4897, 4899, 4901, 4903, 4905, 4906, 4908]
]

private def lgmOddValChunks : List (List ℕ) := [
  [0, 810, 1187, 1436, 1621, 1770, 1893, 1999, 2091, 2173, 2247, 2314, 2376, 2433, 2486, 2535],
  [2581, 2624, 2665, 2704, 2741, 2777, 2810, 2842, 2873, 2903, 2931, 2958, 2985, 3010, 3035, 3059],
  [3082, 3104, 3126, 3147, 3167, 3188, 3207, 3226, 3244, 3262, 3280, 3297, 3314, 3330, 3346, 3362],
  [3377, 3393, 3407, 3422, 3436, 3450, 3464, 3477, 3490, 3503, 3516, 3529, 3541, 3553, 3565, 3576],
  [3588, 3599, 3611, 3622, 3632, 3643, 3654, 3664, 3674, 3684, 3694, 3704, 3714, 3724, 3733, 3743],
  [3752, 3761, 3770, 3779, 3788, 3796, 3805, 3813, 3822, 3830, 3838, 3846, 3854, 3862, 3870, 3878],
  [3886, 3893, 3901, 3908, 3916, 3923, 3930, 3937, 3944, 3952, 3958, 3965, 3972, 3979, 3986, 3992],
  [3999, 4006, 4012, 4018, 4025, 4031, 4037, 4044, 4050, 4056, 4062, 4068, 4074, 4080, 4086, 4091],
  [4097, 4103, 4109, 4114, 4120, 4125, 4131, 4136, 4142, 4147, 4152, 4158, 4163, 4168, 4174, 4179],
  [4184, 4189, 4194, 4199, 4204, 4209, 4214, 4219, 4224, 4229, 4233, 4238, 4243, 4247, 4252, 4257],
  [4261, 4266, 4271, 4275, 4280, 4284, 4289, 4293, 4297, 4302, 4306, 4310, 4315, 4319, 4323, 4327],
  [4332, 4336, 4340, 4344, 4348, 4352, 4356, 4360, 4364, 4368, 4372, 4376, 4380, 4384, 4388, 4392],
  [4396, 4400, 4403, 4407, 4411, 4415, 4418, 4422, 4426, 4429, 4433, 4437, 4440, 4444, 4448, 4451],
  [4455, 4458, 4462, 4465, 4469, 4472, 4476, 4479, 4482, 4486, 4489, 4493, 4496, 4499, 4503, 4506],
  [4509, 4513, 4516, 4519, 4522, 4526, 4529, 4532, 4535, 4538, 4542, 4545, 4548, 4551, 4554, 4557],
  [4560, 4563, 4566, 4569, 4572, 4575, 4578, 4581, 4584, 4587, 4590, 4593, 4596, 4599, 4602, 4605],
  [4608, 4611, 4613, 4616, 4619, 4622, 4625, 4628, 4630, 4633, 4636, 4639, 4641, 4644, 4647, 4650],
  [4652, 4655, 4658, 4660, 4663, 4666, 4668, 4671, 4674, 4676, 4679, 4682, 4684, 4687, 4689, 4692],
  [4695, 4697, 4700, 4702, 4705, 4707, 4710, 4712, 4715, 4717, 4720, 4722, 4725, 4727, 4730, 4732],
  [4734, 4737, 4739, 4742, 4744, 4746, 4749, 4751, 4754, 4756, 4758, 4761, 4763, 4765, 4768, 4770],
  [4772, 4775, 4777, 4779, 4781, 4784, 4786, 4788, 4791, 4793, 4795, 4797, 4799, 4802, 4804, 4806],
  [4808, 4810, 4813, 4815, 4817, 4819, 4821, 4823, 4826, 4828, 4830, 4832, 4834, 4836, 4838, 4841],
  [4842, 4845, 4847, 4849, 4851, 4853, 4855, 4857, 4859, 4861, 4863, 4865, 4867, 4869, 4871, 4873],
  [4875, 4877, 4879, 4881, 4883, 4885, 4887, 4889, 4891, 4893, 4895, 4897, 4899, 4901, 4903, 4905],
  [4907, 4909, 4911, 4913, 4914, 4916, 4918, 4920, 4922, 4924, 4926, 4928, 4929, 4931, 4933, 4935],
  [4937, 4939, 4940, 4942, 4944, 4946, 4948, 4950, 4951, 4953, 4955, 4957, 4959, 4960, 4962, 4964],
  [4966, 4968, 4969, 4971, 4973, 4975, 4976, 4978, 4980, 4982, 4983, 4985, 4987, 4989, 4990, 4992],
  [4994, 4995, 4997, 4999, 5000, 5002, 5004, 5005, 5007, 5009, 5011, 5012, 5014, 5016, 5017, 5019],
  [5020, 5022, 5024, 5025, 5027, 5029, 5030, 5032, 5034, 5035, 5037, 5038, 5040, 5042, 5043, 5045],
  [5046, 5048, 5050, 5051, 5053, 5054, 5056, 5058, 5059, 5061, 5062, 5064, 5065, 5067, 5068, 5070],
  [5071, 5073, 5074, 5076, 5078, 5079, 5081, 5082, 5084, 5085, 5087, 5088, 5090, 5091, 5093, 5094],
  [5096, 5097, 5099, 5100, 5102, 5103, 5104, 5106, 5107, 5109, 5110, 5112, 5113, 5115, 5116, 5118]
]

private def lgmOddWitChunks : List (List ℕ) := [
  [1, 221, 367, 16, 416, 2, 165, 2, 201, 379, 331, 411, 141, 43, 27, 43],
  [165, 455, 474, 401, 367, 15, 230, 346, 156, 16, 148, 346, 16, 298, 5, 2],
  [39, 201, 13, 111, 406, 2, 40, 79, 367, 346, 40, 255, 5, 310, 379, 229],
  [451, 5, 379, 2, 155, 141, 2, 128, 330, 229, 75, 4, 53, 64, 40, 509],
  [227, 499, 13, 2, 474, 330, 5, 228, 379, 499, 485, 416, 165, 16, 331, 7],
  [18, 56, 16, 36, 2, 310, 10, 379, 2, 223, 282, 346, 416, 321, 253, 43],
  [5, 252, 2, 310, 5, 141, 253, 396, 401, 15, 434, 373, 252, 106, 43, 346],
  [164, 2, 185, 406, 16, 230, 367, 5, 53, 53, 16, 46, 40, 5, 2, 474],
  [230, 60, 5, 230, 40, 451, 40, 379, 10, 229, 474, 5, 165, 447, 2, 5],
  [13, 140, 134, 128, 128, 122, 16, 5, 13, 1, 385, 186, 27, 509, 374, 13],
  [396, 64, 2, 258, 2, 201, 10, 40, 367, 27, 227, 385, 13, 201, 253, 455],
  [2, 5, 64, 253, 339, 367, 401, 396, 385, 396, 401, 373, 252, 231, 227, 40],
  [52, 2, 379, 228, 122, 16, 421, 253, 53, 411, 231, 53, 401, 174, 5, 228],
  [30, 298, 5, 230, 16, 252, 39, 165, 406, 79, 367, 27, 148, 474, 16, 148],
  [330, 2, 60, 230, 451, 2, 92, 224, 229, 406, 7, 16, 13, 46, 141, 225],
  [282, 231, 361, 367, 373, 385, 367, 346, 485, 373, 252, 252, 186, 165, 122, 252],
  [2, 2, 509, 406, 229, 134, 13, 5, 447, 255, 106, 2, 509, 401, 148, 7],
  [492, 186, 46, 509, 253, 43, 485, 256, 5, 401, 165, 5, 411, 43, 455, 64],
  [5, 230, 5, 330, 60, 434, 40, 426, 27, 385, 5, 310, 5, 330, 12, 156],
  [492, 5, 373, 7, 201, 485, 60, 379, 2, 53, 411, 5, 92, 373, 5, 40],
  [401, 7, 5, 253, 406, 10, 53, 321, 4, 2, 141, 330, 455, 7, 5, 226],
  [330, 406, 27, 24, 40, 311, 416, 499, 13, 13, 16, 128, 254, 330, 416, 1],
  [509, 2, 2, 5, 5, 92, 254, 231, 229, 283, 373, 396, 401, 367, 406, 421],
  [346, 474, 406, 373, 385, 346, 282, 252, 253, 254, 252, 230, 228, 201, 64, 40],
  [53, 5, 5, 2, 447, 379, 298, 227, 155, 43, 10, 16, 434, 421, 254, 174],
  [60, 5, 499, 379, 282, 201, 79, 2, 401, 401, 186, 40, 43, 406, 254, 174],
  [79, 5, 385, 156, 122, 10, 379, 229, 122, 15, 373, 156, 10, 2, 252, 40],
  [13, 373, 141, 33, 416, 229, 105, 434, 229, 40, 16, 282, 116, 16, 231, 13],
  [459, 165, 53, 447, 227, 16, 321, 106, 2, 201, 16, 401, 186, 7, 252, 43],
  [411, 79, 27, 156, 16, 298, 53, 7, 128, 16, 174, 5, 229, 10, 396, 60],
  [401, 83, 474, 185, 2, 128, 7, 186, 4, 282, 15, 282, 5, 230, 2, 200],
  [13, 224, 10, 221, 7, 128, 485, 101, 474, 60, 434, 64, 252, 92, 252, 252]
]

private def lgpOddValChunks : List (List ℕ) := [
  [0, 813, 1190, 1439, 1625, 1773, 1896, 2002, 2094, 2177, 2251, 2318, 2379, 2436, 2489, 2538],
  [2584, 2628, 2669, 2708, 2745, 2780, 2814, 2846, 2876, 2906, 2934, 2962, 2988, 3014, 3038, 3062],
  [3085, 3108, 3129, 3150, 3171, 3191, 3210, 3229, 3248, 3266, 3283, 3301, 3317, 3334, 3350, 3365],
  [3381, 3396, 3411, 3425, 3439, 3453, 3467, 3481, 3494, 3507, 3519, 3532, 3544, 3556, 3568, 3580],
  [3592, 3603, 3614, 3625, 3636, 3646, 3657, 3667, 3678, 3688, 3698, 3708, 3717, 3727, 3737, 3746],
  [3755, 3764, 3773, 3782, 3791, 3800, 3808, 3817, 3825, 3833, 3842, 3850, 3858, 3866, 3874, 3881],
  [3889, 3897, 3904, 3912, 3919, 3926, 3934, 3941, 3948, 3955, 3962, 3969, 3976, 3982, 3989, 3996],
  [4002, 4009, 4015, 4022, 4028, 4034, 4041, 4047, 4053, 4059, 4065, 4071, 4077, 4083, 4089, 4095],
  [4101, 4106, 4112, 4118, 4123, 4129, 4134, 4140, 4145, 4151, 4156, 4161, 4166, 4172, 4177, 4182],
  [4187, 4192, 4197, 4202, 4207, 4212, 4217, 4222, 4227, 4232, 4237, 4242, 4246, 4251, 4256, 4260],
  [4265, 4269, 4274, 4278, 4283, 4287, 4292, 4296, 4301, 4305, 4309, 4314, 4318, 4322, 4327, 4331],
  [4335, 4339, 4343, 4348, 4352, 4356, 4360, 4364, 4368, 4372, 4376, 4380, 4384, 4388, 4391, 4395],
  [4399, 4403, 4407, 4411, 4414, 4418, 4422, 4425, 4429, 4433, 4436, 4440, 4444, 4447, 4451, 4455],
  [4458, 4462, 4465, 4469, 4472, 4476, 4479, 4483, 4486, 4489, 4493, 4496, 4499, 4503, 4506, 4509],
  [4513, 4516, 4519, 4523, 4526, 4529, 4532, 4535, 4539, 4542, 4545, 4548, 4551, 4554, 4557, 4561],
  [4564, 4567, 4570, 4573, 4576, 4579, 4582, 4585, 4588, 4591, 4594, 4596, 4600, 4602, 4605, 4608],
  [4611, 4614, 4617, 4620, 4623, 4625, 4628, 4631, 4634, 4637, 4639, 4642, 4645, 4648, 4650, 4653],
  [4656, 4659, 4661, 4664, 4667, 4669, 4672, 4674, 4677, 4680, 4683, 4685, 4688, 4690, 4693, 4695],
  [4698, 4701, 4703, 4706, 4708, 4711, 4713, 4716, 4718, 4721, 4723, 4726, 4728, 4731, 4733, 4735],
  [4738, 4740, 4743, 4745, 4748, 4750, 4752, 4755, 4757, 4759, 4762, 4764, 4766, 4769, 4771, 4773],
  [4776, 4778, 4780, 4783, 4785, 4787, 4789, 4792, 4794, 4796, 4798, 4801, 4803, 4805, 4807, 4810],
  [4812, 4814, 4816, 4818, 4820, 4823, 4825, 4827, 4829, 4831, 4833, 4836, 4838, 4840, 4842, 4844],
  [4846, 4848, 4850, 4852, 4854, 4856, 4859, 4861, 4863, 4865, 4867, 4869, 4871, 4873, 4875, 4877],
  [4879, 4881, 4883, 4885, 4887, 4889, 4891, 4893, 4895, 4897, 4899, 4900, 4902, 4904, 4906, 4908]
]

private def lgpOddWitChunks : List (List ℕ) := [
  [1, 11, 6, 3, 297, 19, 2, 6, 1, 245, 232, 142, 1, 4, 3, 3],
  [17, 187, 57, 84, 68, 8, 202, 88, 6, 1, 1, 50, 3, 25, 1, 8],
  [28, 338, 8, 6, 88, 112, 3, 8, 135, 117, 6, 246, 8, 112, 84, 6],
  [3, 8, 8, 3, 1, 1, 3, 84, 22, 25, 1, 8, 3, 2, 1, 232],
  [502, 234, 112, 88, 135, 3, 3, 1, 135, 97, 88, 175, 1, 14, 249, 25],
  [3, 3, 8, 3, 19, 232, 1, 50, 12, 4, 149, 102, 25, 98, 112, 2],
  [6, 34, 3, 19, 12, 5, 57, 11, 11, 3, 3, 17, 25, 1, 2, 19],
  [1, 6, 1, 6, 1, 2, 3, 1, 3, 1, 2, 3, 1, 1, 149, 232],
  [470, 31, 149, 390, 14, 250, 3, 187, 8, 420, 97, 3, 1, 235, 68, 31],
  [6, 1, 1, 1, 1, 1, 8, 3, 11, 88, 233, 329, 6, 72, 242, 1],
  [84, 1, 8, 1, 34, 3, 31, 1, 50, 8, 3, 37, 3, 1, 149, 19],
  [14, 11, 6, 234, 175, 142, 19, 31, 50, 8, 19, 84, 129, 88, 4, 1],
  [8, 25, 37, 97, 4, 9, 22, 2, 7, 3, 1, 3, 54, 4, 8, 76],
  [6, 8, 6, 19, 4, 22, 3, 88, 8, 4, 25, 2, 1, 28, 2, 1],
  [31, 3, 4, 8, 14, 3, 4, 1, 50, 6, 3, 4, 1, 2, 3, 28],
  [25, 8, 1, 9, 3, 3, 11, 4, 1, 429, 466, 1, 425, 1, 1, 3],
  [250, 117, 157, 390, 420, 8, 8, 84, 202, 446, 3, 31, 129, 372, 8, 31],
  [235, 442, 8, 175, 338, 3, 102, 1, 3, 157, 360, 25, 251, 11, 117, 1],
  [76, 281, 22, 249, 22, 244, 37, 175, 19, 234, 8, 250, 3, 251, 50, 1],
  [97, 3, 233, 19, 353, 88, 3, 233, 8, 3, 157, 8, 6, 236, 3, 1],
  [234, 31, 3, 232, 50, 8, 3, 202, 68, 11, 6, 175, 34, 3, 1, 233],
  [176, 22, 19, 8, 3, 187, 157, 8, 3, 1, 1, 247, 187, 142, 19, 19],
  [17, 14, 11, 9, 7, 5, 235, 233, 157, 117, 88, 50, 68, 57, 80, 117],
  [28, 107, 8, 22, 68, 50, 97, 112, 93, 97, 202, 7, 5, 3, 1, 1]
]

end OperatingPointData

section OperatingPointProofs

private def f512 (r : ℕ) : ℕ :=
  getChunk fBlocks512 (r - 1)

private def lbMOdd (k : ℕ) : ℕ :=
  getChunk lbMOddChunks k

private def ubPOdd (k : ℕ) : ℕ :=
  getChunk ubPOddChunks k

private def lgmValOdd (k : ℕ) : ℕ :=
  getChunk lgmOddValChunks k

private def lgmWitOdd (k : ℕ) : ℕ :=
  getChunk lgmOddWitChunks k

private def lgpValOdd (k : ℕ) : ℕ :=
  getChunk lgpOddValChunks k

private def lgpWitOdd (k : ℕ) : ℕ :=
  getChunk lgpOddWitChunks k

private def checkFRow (p1024 p555 p556M : ℕ) : ℕ → List ℕ → Bool
  | _, [] => true
  | r, c :: rest =>
    let c512 := pow512 c
    Nat.ble 1 c &&
    Nat.ble ((pow512 (c - 1)) <<< r + 1) p1024 &&
    Nat.ble p1024 (c512 <<< r) &&
    Nat.ble ((c512 * p555) <<< r) p556M &&
    checkFRow p1024 p555 p556M (r + 1) rest

private def checkFBlocks (p1024 p555 p556M : ℕ) : ℕ → List (List ℕ) → Bool
  | _, [] => true
  | r, row :: rest =>
    (row.length == 16) &&
    checkFRow p1024 p555 p556M r row &&
    checkFBlocks p1024 p555 p556M (r + 16) rest

private def checkLbMRow (p555 p556 : ℕ) : ℕ → List ℕ → Bool
  | _, [] => true
  | k, lb :: rest =>
    ((k == 0) || Nat.ble (p556 <<< lb) (p555 * pow512 (2 * k + 1))) &&
    checkLbMRow p555 p556 (k + 1) rest

private def checkLbMBlocks (p555 p556 : ℕ) : ℕ → List (List ℕ) → Bool
  | _, [] => true
  | k0, row :: rest =>
    (row.length == 16) &&
    checkLbMRow p555 p556 k0 row &&
    checkLbMBlocks p555 p556 (k0 + 16) rest

private def checkUbPRow (p555 p556 : ℕ) : ℕ → List ℕ → Bool
  | _, [] => true
  | k, ub :: rest =>
    ((k == 0) || Nat.ble (p556 * pow512 (2 * k + 1)) (p555 <<< ub)) &&
    checkUbPRow p555 p556 (k + 1) rest

private def checkUbPBlocks (p555 p556 : ℕ) : ℕ → List (List ℕ) → Bool
  | _, [] => true
  | k0, row :: rest =>
    (row.length == 16) &&
    checkUbPRow p555 p556 k0 row &&
    checkUbPBlocks p555 p556 (k0 + 16) rest

private def checkLgmRow : ℕ → List ℕ → List ℕ → Bool
  | _, [], _ => true
  | _, _, [] => true
  | k, val :: vals, s0 :: wits =>
    let n := 2 * k + 1
    ((k == 0) || (Nat.ble 1 s0 && Nat.ble s0 512 &&
      Nat.ble (n * f512 ((s0 + val) % 512 + 1) + 1) (f512 s0 <<< ((s0 + val) / 512)))) &&
    checkLgmRow (k + 1) vals wits

private def checkLgmBlocks : ℕ → List (List ℕ) → List (List ℕ) → Bool
  | _, [], _ => true
  | _, _, [] => true
  | k0, vals :: vrest, wits :: wrest =>
    (vals.length == 16) && (wits.length == 16) &&
    checkLgmRow k0 vals wits &&
    checkLgmBlocks (k0 + 16) vrest wrest

private def checkLgpRow : ℕ → List ℕ → List ℕ → Bool
  | _, [], _ => true
  | _, _, [] => true
  | k, val :: vals, s0 :: wits =>
    let n := 2 * k + 1
    ((k == 0) || (Nat.ble 1 val && Nat.ble 1 s0 && Nat.ble s0 512 &&
      Nat.ble ((f512 s0 <<< ((s0 + val - 2) / 512)) + 1)
        (n * f512 ((s0 + val - 2) % 512 + 1)))) &&
    checkLgpRow (k + 1) vals wits

private def checkLgpBlocks : ℕ → List (List ℕ) → List (List ℕ) → Bool
  | _, [], _ => true
  | _, _, [] => true
  | k0, vals :: vrest, wits :: wrest =>
    (vals.length == 16) && (wits.length == 16) &&
    checkLgpRow k0 vals wits &&
    checkLgpBlocks (k0 + 16) vrest wrest

private lemma checkFRow_spec (p1024 p555 p556M : ℕ) :
    ∀ (l : List ℕ) (r0 : ℕ),
      checkFRow p1024 p555 p556M r0 l = true →
      ∀ i < l.length,
        let c := listAt l i
        1 ≤ c ∧ (pow512 (c - 1)) <<< (r0 + i) < p1024 ∧
        p1024 ≤ (pow512 c) <<< (r0 + i) ∧
        (pow512 c * p555) <<< (r0 + i) ≤ p556M := by
  intro l
  induction l with
  | nil => intro _ _ i hi; simp at hi
  | cons c rest ih =>
    intro r0 h i hi
    simp only [checkFRow, Bool.and_eq_true, Nat.ble_eq] at h
    rcases h with ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, hrest⟩
    cases i with
    | zero => simpa only [listAt, add_zero] using ⟨h1, h2, h3, h4⟩
    | succ j =>
      have hlt : j < rest.length := by
        simpa only [List.length_cons, Nat.add_lt_add_iff_right] using hi
      have hsub := ih (r0 + 1) hrest j hlt
      simpa only [listAt, show r0 + (j + 1) = r0 + 1 + j by omega] using hsub

private lemma checkFBlocks_spec (p1024 p555 p556M : ℕ) :
    ∀ (blocks : List (List ℕ)) (r0 : ℕ),
      checkFBlocks p1024 p555 p556M r0 blocks = true →
      ∀ q < blocks.length, ∀ j < 16,
        let c := listAt (listAtList blocks q) j
        1 ≤ c ∧ (pow512 (c - 1)) <<< (r0 + 16 * q + j) < p1024 ∧
        p1024 ≤ (pow512 c) <<< (r0 + 16 * q + j) ∧
        (pow512 c * p555) <<< (r0 + 16 * q + j) ≤ p556M := by
  intro blocks
  induction blocks with
  | nil => intro _ _ q hq; simp at hq
  | cons row rest ih =>
    intro r0 h q hq j hj
    simp only [checkFBlocks, Bool.and_eq_true, beq_iff_eq] at h
    rcases h with ⟨⟨hlen, hrow⟩, hrest⟩
    cases q with
    | zero =>
      have hspec := checkFRow_spec p1024 p555 p556M row r0 hrow j (by omega)
      simpa only [listAtList, mul_zero, add_zero] using hspec
    | succ q' =>
      have hqt : q' < rest.length := by
        simpa only [List.length_cons, Nat.add_lt_add_iff_right] using hq
      have hsub := ih (r0 + 16) hrest q' hqt j hj
      simpa only [listAtList,
        show r0 + 16 * (q' + 1) + j = r0 + 16 + 16 * q' + j by omega] using hsub

private lemma checkLbMRow_spec (p555 p556 : ℕ) :
    ∀ (l : List ℕ) (k0 : ℕ),
      checkLbMRow p555 p556 k0 l = true →
      ∀ i < l.length, 1 ≤ k0 + i →
        p556 <<< (listAt l i) ≤ p555 * pow512 (2 * (k0 + i) + 1) := by
  intro l
  induction l with
  | nil => intro _ _ i hi; simp at hi
  | cons lb rest ih =>
    intro k0 h i hi hpos
    simp only [checkLbMRow, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, Nat.ble_eq] at h
    cases i with
    | zero =>
      rcases h.1 with hk0 | hble
      · omega
      · simpa only [listAt, add_zero] using hble
    | succ j =>
      have hlt : j < rest.length := by
        simpa only [List.length_cons, Nat.add_lt_add_iff_right] using hi
      have hsub := ih (k0 + 1) h.2 j hlt (by omega)
      simpa only [listAt, show k0 + (j + 1) = k0 + 1 + j by omega] using hsub

private lemma checkLbMBlocks_spec (p555 p556 : ℕ) :
    ∀ (blocks : List (List ℕ)) (k0 : ℕ),
      checkLbMBlocks p555 p556 k0 blocks = true →
      ∀ q < blocks.length, ∀ j < 16, 1 ≤ k0 + 16 * q + j →
        p556 <<< (listAt (listAtList blocks q) j) ≤
          p555 * pow512 (2 * (k0 + 16 * q + j) + 1) := by
  intro blocks
  induction blocks with
  | nil => intro _ _ q hq; simp at hq
  | cons row rest ih =>
    intro k0 h q hq j hj hpos
    simp only [checkLbMBlocks, Bool.and_eq_true, beq_iff_eq] at h
    rcases h with ⟨⟨hlen, hrow⟩, hrest⟩
    cases q with
    | zero =>
      have hspec := checkLbMRow_spec p555 p556 row k0 hrow j (by omega) (by omega)
      simpa only [listAtList, mul_zero, add_zero] using hspec
    | succ q' =>
      have hqt : q' < rest.length := by
        simpa only [List.length_cons, Nat.add_lt_add_iff_right] using hq
      have hsub := ih (k0 + 16) hrest q' hqt j hj (by omega)
      simpa only [listAtList,
        show k0 + 16 * (q' + 1) + j = k0 + 16 + 16 * q' + j by omega] using hsub

private lemma checkUbPRow_spec (p555 p556 : ℕ) :
    ∀ (l : List ℕ) (k0 : ℕ),
      checkUbPRow p555 p556 k0 l = true →
      ∀ i < l.length, 1 ≤ k0 + i →
        p556 * pow512 (2 * (k0 + i) + 1) ≤ p555 <<< (listAt l i) := by
  intro l
  induction l with
  | nil => intro _ _ i hi; simp at hi
  | cons ub rest ih =>
    intro k0 h i hi hpos
    simp only [checkUbPRow, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, Nat.ble_eq] at h
    cases i with
    | zero =>
      rcases h.1 with hk0 | hble
      · omega
      · simpa only [listAt, add_zero] using hble
    | succ j =>
      have hlt : j < rest.length := by
        simpa only [List.length_cons, Nat.add_lt_add_iff_right] using hi
      have hsub := ih (k0 + 1) h.2 j hlt (by omega)
      simpa only [listAt, show k0 + (j + 1) = k0 + 1 + j by omega] using hsub

private lemma checkUbPBlocks_spec (p555 p556 : ℕ) :
    ∀ (blocks : List (List ℕ)) (k0 : ℕ),
      checkUbPBlocks p555 p556 k0 blocks = true →
      ∀ q < blocks.length, ∀ j < 16, 1 ≤ k0 + 16 * q + j →
        p556 * pow512 (2 * (k0 + 16 * q + j) + 1) ≤
          p555 <<< (listAt (listAtList blocks q) j) := by
  intro blocks
  induction blocks with
  | nil => intro _ _ q hq; simp at hq
  | cons row rest ih =>
    intro k0 h q hq j hj hpos
    simp only [checkUbPBlocks, Bool.and_eq_true, beq_iff_eq] at h
    rcases h with ⟨⟨hlen, hrow⟩, hrest⟩
    cases q with
    | zero =>
      have hspec := checkUbPRow_spec p555 p556 row k0 hrow j (by omega) (by omega)
      simpa only [listAtList, mul_zero, add_zero] using hspec
    | succ q' =>
      have hqt : q' < rest.length := by
        simpa only [List.length_cons, Nat.add_lt_add_iff_right] using hq
      have hsub := ih (k0 + 16) hrest q' hqt j hj (by omega)
      simpa only [listAtList,
        show k0 + 16 * (q' + 1) + j = k0 + 16 + 16 * q' + j by omega] using hsub

private lemma checkLgmRow_spec :
    ∀ (vals wits : List ℕ) (k0 : ℕ),
      checkLgmRow k0 vals wits = true →
      ∀ i < min vals.length wits.length, 1 ≤ k0 + i →
        let n := 2 * (k0 + i) + 1
        let val := listAt vals i
        let s0 := listAt wits i
        1 ≤ s0 ∧ s0 ≤ 512 ∧
        n * f512 ((s0 + val) % 512 + 1) < f512 s0 <<< ((s0 + val) / 512) := by
  intro vals
  induction vals with
  | nil => intro wits k0 _ i hi; simp at hi
  | cons val rest ih =>
    intro wits k0 h i hi hpos
    cases wits with
    | nil => simp at hi
    | cons s0 wrest =>
      simp only [checkLgmRow, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, Nat.ble_eq] at h
      cases i with
      | zero =>
        rcases h.1 with hk0 | ⟨⟨h1, h2⟩, h3⟩
        · omega
        · simpa only [listAt, add_zero] using ⟨h1, h2, h3⟩
      | succ j =>
        have hlt : j < min rest.length wrest.length := by
          simp only [List.length_cons, lt_min_iff] at hi ⊢; omega
        have hsub := ih wrest (k0 + 1) h.2 j hlt (by omega)
        simpa only [listAt, show k0 + (j + 1) = k0 + 1 + j by omega] using hsub

private lemma checkLgmBlocks_spec :
    ∀ (vblocks wblocks : List (List ℕ)) (k0 : ℕ),
      checkLgmBlocks k0 vblocks wblocks = true →
      ∀ q < min vblocks.length wblocks.length, ∀ j < 16, 1 ≤ k0 + 16 * q + j →
        let n := 2 * (k0 + 16 * q + j) + 1
        let val := listAt (listAtList vblocks q) j
        let s0 := listAt (listAtList wblocks q) j
        1 ≤ s0 ∧ s0 ≤ 512 ∧
        n * f512 ((s0 + val) % 512 + 1) < f512 s0 <<< ((s0 + val) / 512) := by
  intro vblocks
  induction vblocks with
  | nil => intro wblocks k0 _ q hq; simp at hq
  | cons vals vrest ih =>
    intro wblocks k0 h q hq j hj hpos
    cases wblocks with
    | nil => simp at hq
    | cons wits wrest =>
      simp only [checkLgmBlocks, Bool.and_eq_true, beq_iff_eq] at h
      rcases h with ⟨⟨⟨hvlen, hwlen⟩, hrow⟩, hrest⟩
      cases q with
      | zero =>
        have hspec := checkLgmRow_spec vals wits k0 hrow j (by omega) (by omega)
        simpa only [listAtList, mul_zero, add_zero] using hspec
      | succ q' =>
        have hqt : q' < min vrest.length wrest.length := by
          simp only [List.length_cons, lt_min_iff] at hq ⊢; omega
        have hsub := ih wrest (k0 + 16) hrest q' hqt j hj (by omega)
        simpa only [listAtList,
          show k0 + 16 * (q' + 1) + j = k0 + 16 + 16 * q' + j by omega] using hsub

private lemma checkLgpRow_spec :
    ∀ (vals wits : List ℕ) (k0 : ℕ),
      checkLgpRow k0 vals wits = true →
      ∀ i < min vals.length wits.length, 1 ≤ k0 + i →
        let n := 2 * (k0 + i) + 1
        let val := listAt vals i
        let s0 := listAt wits i
        1 ≤ val ∧ 1 ≤ s0 ∧ s0 ≤ 512 ∧
        f512 s0 <<< ((s0 + val - 2) / 512) < n * f512 ((s0 + val - 2) % 512 + 1) := by
  intro vals
  induction vals with
  | nil => intro wits k0 _ i hi; simp at hi
  | cons val rest ih =>
    intro wits k0 h i hi hpos
    cases wits with
    | nil => simp at hi
    | cons s0 wrest =>
      simp only [checkLgpRow, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, Nat.ble_eq] at h
      cases i with
      | zero =>
        rcases h.1 with hk0 | ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
        · omega
        · simpa only [listAt, add_zero] using ⟨h1, h2, h3, h4⟩
      | succ j =>
        have hlt : j < min rest.length wrest.length := by
          simp only [List.length_cons, lt_min_iff] at hi ⊢; omega
        have hsub := ih wrest (k0 + 1) h.2 j hlt (by omega)
        simpa only [listAt, show k0 + (j + 1) = k0 + 1 + j by omega] using hsub

private lemma checkLgpBlocks_spec :
    ∀ (vblocks wblocks : List (List ℕ)) (k0 : ℕ),
      checkLgpBlocks k0 vblocks wblocks = true →
      ∀ q < min vblocks.length wblocks.length, ∀ j < 16, 1 ≤ k0 + 16 * q + j →
        let n := 2 * (k0 + 16 * q + j) + 1
        let val := listAt (listAtList vblocks q) j
        let s0 := listAt (listAtList wblocks q) j
        1 ≤ val ∧ 1 ≤ s0 ∧ s0 ≤ 512 ∧
        f512 s0 <<< ((s0 + val - 2) / 512) < n * f512 ((s0 + val - 2) % 512 + 1) := by
  intro vblocks
  induction vblocks with
  | nil => intro wblocks k0 _ q hq; simp at hq
  | cons vals vrest ih =>
    intro wblocks k0 h q hq j hj hpos
    cases wblocks with
    | nil => simp at hq
    | cons wits wrest =>
      simp only [checkLgpBlocks, Bool.and_eq_true, beq_iff_eq] at h
      rcases h with ⟨⟨⟨hvlen, hwlen⟩, hrow⟩, hrest⟩
      cases q with
      | zero =>
        have hspec := checkLgpRow_spec vals wits k0 hrow j (by omega) (by omega)
        simpa only [listAtList, mul_zero, add_zero] using hspec
      | succ q' =>
        have hqt : q' < min vrest.length wrest.length := by
          simp only [List.length_cons, lt_min_iff] at hq ⊢; omega
        have hsub := ih wrest (k0 + 16) hrest q' hqt j hj (by omega)
        simpa only [listAtList,
          show k0 + 16 * (q' + 1) + j = k0 + 16 + 16 * q' + j by omega] using hsub

private lemma check_fBlocks_len : fBlocks512.length = 32 := by decide

private lemma check_lbMBlocks_len : lbMOddChunks.length = 32 := by decide

private lemma check_ubPBlocks_len : ubPOddChunks.length = 24 := by decide

private lemma check_lgmValBlocks_len : lgmOddValChunks.length = 32 := by decide

private lemma check_lgmWitBlocks_len : lgmOddWitChunks.length = 32 := by decide

private lemma check_lgpValBlocks_len : lgpOddValChunks.length = 24 := by decide

private lemma check_lgpWitBlocks_len : lgpOddWitChunks.length = 24 := by decide

private lemma check_fBlocks_ok :
    checkFBlocks (pow512 1024) (pow512 555) (pow512 556 * pow512 1024) 1 fBlocks512 = true := by
  decide

private lemma check_lbMBlocks_ok :
    checkLbMBlocks (pow512 555) (pow512 556) 0 lbMOddChunks = true := by
  decide

private lemma check_ubPBlocks_ok :
    checkUbPBlocks (pow512 555) (pow512 556) 0 ubPOddChunks = true := by
  decide

private lemma check_lgmBlocks_ok :
    checkLgmBlocks 0 lgmOddValChunks lgmOddWitChunks = true := by
  decide

private lemma check_lgpBlocks_ok :
    checkLgpBlocks 0 lgpOddValChunks lgpOddWitChunks = true := by
  decide

private lemma f512_spec {r : ℕ} (hr1 : 1 ≤ r) (hr512 : r ≤ 512) :
    1 ≤ f512 r ∧ (pow512 (f512 r - 1)) <<< r < pow512 1024 ∧
    pow512 1024 ≤ (pow512 (f512 r)) <<< r ∧
    (pow512 (f512 r) * pow512 555) <<< r ≤ pow512 556 * pow512 1024 := by
  have hq : (r - 1) / 16 < fBlocks512.length := by rw [check_fBlocks_len]; omega
  have hj : (r - 1) % 16 < 16 := Nat.mod_lt _ (by decide)
  have hspec := checkFBlocks_spec (pow512 1024) (pow512 555) (pow512 556 * pow512 1024)
    fBlocks512 1 check_fBlocks_ok ((r - 1) / 16) hq ((r - 1) % 16) hj
  have hidx : 1 + 16 * ((r - 1) / 16) + (r - 1) % 16 = r := by omega
  simpa only [f512, getChunk, hidx] using hspec

private lemma logExpLUT_512_1024_eq_f512 {r : ℕ} (hr1 : 1 ≤ r) (hr512 : r ≤ 512) :
    logExpLUT 512 1024 (r : ℤ) = (f512 r : ℝ) := by
  obtain ⟨hc, hlt, hle, _⟩ := f512_spec hr1 hr512
  have hS_eq : (512 : ℕ) = 256 + 256 := by decide
  have hlt' : (f512 r - 1) ^ 512 * 2 ^ r < 1024 ^ 512 := by
    rw [hS_eq, ← pow512_eq, ← pow512_eq, ← Nat.shiftLeft_eq]
    exact hlt
  have hle' : 1024 ^ 512 ≤ (f512 r) ^ 512 * 2 ^ r := by
    rw [hS_eq, ← pow512_eq, ← pow512_eq, ← Nat.shiftLeft_eq]
    exact hle
  exact logExpLUT_eq_nat_of_pow_le (by decide) hr1 hr512 hc hlt' hle'

private lemma logExpLUT_512_1024_sandwich (s : ℤ) :
    (1024 : ℝ) * (2 : ℝ) ^ (-(s : ℝ) / (512 : ℝ)) ≤ logExpLUT 512 1024 s ∧
    logExpLUT 512 1024 s ≤
      ((556 : ℝ) / (555 : ℝ)) * ((1024 : ℝ) * (2 : ℝ) ^ (-(s : ℝ) / (512 : ℝ))) := by
  obtain ⟨hr1, hrS, hrs⟩ := int_decomp_Icc (by decide : 0 < 512) s
  set d : ℤ := (s - 1) / (512 : ℤ)
  set rZ : ℤ := (s - 1) % (512 : ℤ) + 1
  obtain ⟨r, hr_nat⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ rZ)
  have hr1N : 1 ≤ r := by omega
  have hr512 : r ≤ 512 := by omega
  have hrs_nat : (r : ℤ) + d * 512 = s := by
    dsimp only [d, rZ] at hr_nat ⊢
    omega
  have hrpow_eq : (2 : ℝ) ^ (-(s : ℝ) / (512 : ℝ)) =
      (2 : ℝ) ^ (-d) * (2 : ℝ) ^ (-(r : ℝ) / (512 : ℝ)) := by
    have hsR : (s : ℝ) = (r : ℝ) + (d : ℝ) * 512 := by
      exact_mod_cast hrs_nat.symm
    have hpow : -(s : ℝ) / 512 = (-d : ℤ) + (-(r : ℝ) / 512) := by
      rw [hsR]; push_cast; ring
    rw [hpow, Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_intCast]
  have hlog_eq : logExpLUT 512 1024 s =
      (2 : ℝ) ^ (-d) * logExpLUT 512 1024 (r : ℤ) := by
    have hrs' : (r : ℤ) + d * (512 : ℕ) = s := hrs_nat
    conv_lhs => rw [← hrs']
    exact logExpLUT_add_mul 512 1024 r d
  have hr_lo : (1024 : ℝ) * (2 : ℝ) ^ (-(r : ℝ) / (512 : ℝ)) ≤ logExpLUT 512 1024 (r : ℤ) := by
    rw [logExpLUT_eq_of_mem_Icc (by decide) (by decide) (by exact_mod_cast hr1N)
      (by exact_mod_cast hr512)]
    exact Nat.le_ceil _
  have hr_hi : logExpLUT 512 1024 (r : ℤ) ≤
      ((556 : ℝ) / (555 : ℝ)) * ((1024 : ℝ) * (2 : ℝ) ^ (-(r : ℝ) / (512 : ℝ))) := by
    rw [logExpLUT_512_1024_eq_f512 hr1N hr512]
    obtain ⟨_, _, _, h556⟩ := f512_spec hr1N hr512
    have hS_eq : (512 : ℕ) = 256 + 256 := by decide
    have hnat : ((f512 r * 555) ^ 512 * 2 ^ r : ℕ) ≤ (1024 * 556) ^ 512 := by
      rw [mul_pow, mul_pow, hS_eq, ← pow512_eq, ← pow512_eq, ← pow512_eq, ← pow512_eq,
        ← Nat.shiftLeft_eq]
      exact h556
    have hreal : ((f512 r : ℝ) * 555 * (2 : ℝ) ^ ((r : ℝ) / 512)) ^ (512 : ℕ) ≤
        ((1024 : ℝ) * 556) ^ (512 : ℕ) := by
      simp only [mul_pow]
      have hpow2 : ((2 : ℝ) ^ ((r : ℝ) / 512)) ^ (512 : ℕ) = (2 : ℝ) ^ r := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
          Nat.cast_ofNat, div_mul_cancel₀ _ (by norm_num), Real.rpow_natCast]
      rw [hpow2]
      have hcast : (((f512 r * 555) ^ 512 * 2 ^ r : ℕ) : ℝ) ≤ (((1024 * 556) ^ 512 : ℕ) : ℝ) :=
        Nat.cast_le.mpr hnat
      simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, mul_pow] using hcast
    have hroot : (f512 r : ℝ) * 555 * (2 : ℝ) ^ ((r : ℝ) / 512) ≤ (1024 : ℝ) * 556 :=
      le_of_pow_le_pow_left₀ (by decide) (by positivity) hreal
    have hrpow_pos : (0 : ℝ) < (2 : ℝ) ^ ((r : ℝ) / 512) := by positivity
    rw [show -(r : ℝ) / 512 = -((r : ℝ) / 512) by ring,
      Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
    rw [← div_eq_mul_inv, show ((556 : ℝ) / 555) * (1024 / (2 : ℝ) ^ ((r : ℝ) / 512)) =
      (1024 * 556) / (555 * (2 : ℝ) ^ ((r : ℝ) / 512)) by ring]
    rw [le_div_iff₀ (by positivity)]
    linarith
  have h2d_nonneg : (0 : ℝ) ≤ (2 : ℝ) ^ (-d) := by positivity
  refine ⟨?_, ?_⟩
  · rw [hlog_eq, hrpow_eq]
    calc (1024 : ℝ) * ((2 : ℝ) ^ (-d) * (2 : ℝ) ^ (-(r : ℝ) / 512))
        = (2 : ℝ) ^ (-d) * (1024 * (2 : ℝ) ^ (-(r : ℝ) / 512)) := by ring
      _ ≤ (2 : ℝ) ^ (-d) * logExpLUT 512 1024 (r : ℤ) := mul_le_mul_of_nonneg_left hr_lo h2d_nonneg
  · rw [hlog_eq, hrpow_eq]
    calc (2 : ℝ) ^ (-d) * logExpLUT 512 1024 (r : ℤ)
        ≤ (2 : ℝ) ^ (-d) * (((556 : ℝ) / 555) * (1024 * (2 : ℝ) ^ (-(r : ℝ) / 512))) :=
          mul_le_mul_of_nonneg_left hr_hi h2d_nonneg
      _ = ((556 : ℝ) / 555) * (1024 * ((2 : ℝ) ^ (-d) * (2 : ℝ) ^ (-(r : ℝ) / 512))) := by ring

private lemma le_lgMinus_of_pow512 {n Δ : ℕ} (hn : 0 < n)
    (h : pow512 556 <<< Δ ≤ pow512 555 * pow512 n) :
    Δ ≤ lgMinus 512 1024 n := by
  refine le_lgMinus_of_forall (by decide) (by decide) hn fun s _ ↦ ?_
  have hS_eq : (512 : ℕ) = 256 + 256 := by decide
  have hnat : 556 ^ 512 * 2 ^ Δ ≤ (555 * n) ^ 512 := by
    rw [mul_pow, hS_eq, ← pow512_eq, ← pow512_eq, ← pow512_eq, ← Nat.shiftLeft_eq]
    exact h
  have hreal : ((556 : ℝ) * (2 : ℝ) ^ ((Δ : ℝ) / 512)) ^ (512 : ℕ) ≤
      ((555 : ℝ) * n) ^ (512 : ℕ) := by
    simp only [mul_pow]
    have hpow2 : ((2 : ℝ) ^ ((Δ : ℝ) / 512)) ^ (512 : ℕ) = (2 : ℝ) ^ Δ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
        Nat.cast_ofNat, div_mul_cancel₀ _ (by norm_num), Real.rpow_natCast]
    rw [hpow2]
    have hcast : ((556 ^ 512 * 2 ^ Δ : ℕ) : ℝ) ≤ (((555 * n) ^ 512 : ℕ) : ℝ) :=
      Nat.cast_le.mpr hnat
    simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, mul_pow] using hcast
  have hroot : (556 : ℝ) * (2 : ℝ) ^ ((Δ : ℝ) / 512) ≤ (555 : ℝ) * n :=
    le_of_pow_le_pow_left₀ (by decide) (by positivity) hreal
  have hsplit : (2 : ℝ) ^ (-(s : ℝ) / 512) =
      (2 : ℝ) ^ ((Δ : ℝ) / 512) * (2 : ℝ) ^ (-(((s : ℤ) + (Δ : ℤ) : ℤ) : ℝ) / 512) := by
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    congr 1; push_cast; ring
  have hs1 := (logExpLUT_512_1024_sandwich (s : ℤ)).2
  simp only [Int.cast_natCast] at hs1
  have hs2 := (logExpLUT_512_1024_sandwich ((s : ℤ) + (Δ : ℤ))).1
  have hpos_r : (0 : ℝ) < (2 : ℝ) ^ (-(((s : ℤ) + (Δ : ℤ) : ℤ) : ℝ) / 512) := by positivity
  have hmid : ((556 : ℝ) / 555) * ((1024 : ℝ) * (2 : ℝ) ^ (-(s : ℝ) / 512)) ≤
      (n : ℝ) * ((1024 : ℝ) * (2 : ℝ) ^ (-(((s : ℤ) + (Δ : ℤ) : ℤ) : ℝ) / 512)) := by
    rw [hsplit]
    have hmul := mul_le_mul_of_nonneg_right hroot hpos_r.le
    have hmul2 := mul_le_mul_of_nonneg_left hmul (by norm_num : (0 : ℝ) ≤ 1024 / 555)
    calc ((556 : ℝ) / 555) *
          ((1024 : ℝ) * ((2 : ℝ) ^ ((Δ : ℝ) / 512) *
            (2 : ℝ) ^ (-(((s : ℤ) + (Δ : ℤ) : ℤ) : ℝ) / 512)))
        = (1024 / 555) * ((556 * (2 : ℝ) ^ ((Δ : ℝ) / 512)) *
            (2 : ℝ) ^ (-(((s : ℤ) + (Δ : ℤ) : ℤ) : ℝ) / 512)) := by ring
      _ ≤ (1024 / 555) * ((555 * (n : ℝ)) *
            (2 : ℝ) ^ (-(((s : ℤ) + (Δ : ℤ) : ℤ) : ℝ) / 512)) := hmul2
      _ = (n : ℝ) * ((1024 : ℝ) *
            (2 : ℝ) ^ (-(((s : ℤ) + (Δ : ℤ) : ℤ) : ℝ) / 512)) := by ring
  calc logExpLUT 512 1024 (s : ℤ)
      ≤ ((556 : ℝ) / 555) * ((1024 : ℝ) * (2 : ℝ) ^ (-(s : ℝ) / 512)) := hs1
    _ ≤ (n : ℝ) * ((1024 : ℝ) * (2 : ℝ) ^ (-(((s : ℤ) + (Δ : ℤ) : ℤ) : ℝ) / 512)) := hmid
    _ ≤ (n : ℝ) * logExpLUT 512 1024 ((s : ℤ) + (Δ : ℤ)) :=
        mul_le_mul_of_nonneg_left hs2 (Nat.cast_nonneg n)

private lemma lgPlus_le_of_pow512 {n Δ : ℕ} (hn : 0 < n)
    (h : pow512 556 * pow512 n ≤ pow512 555 <<< Δ) :
    lgPlus 512 1024 n ≤ Δ := by
  refine lgPlus_le_of_forall (by decide) (by decide) hn fun s _ ↦ ?_
  have hS_eq : (512 : ℕ) = 256 + 256 := by decide
  have hnat : (556 * n) ^ 512 ≤ 555 ^ 512 * 2 ^ Δ := by
    rw [mul_pow, hS_eq, ← pow512_eq, ← pow512_eq, ← pow512_eq, ← Nat.shiftLeft_eq]
    exact h
  have hreal : ((556 : ℝ) * n) ^ (512 : ℕ) ≤
      ((555 : ℝ) * (2 : ℝ) ^ ((Δ : ℝ) / 512)) ^ (512 : ℕ) := by
    simp only [mul_pow]
    have hpow2 : ((2 : ℝ) ^ ((Δ : ℝ) / 512)) ^ (512 : ℕ) = (2 : ℝ) ^ Δ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
        Nat.cast_ofNat, div_mul_cancel₀ _ (by norm_num), Real.rpow_natCast]
    rw [hpow2]
    have hcast : (((556 * n) ^ 512 : ℕ) : ℝ) ≤ ((555 ^ 512 * 2 ^ Δ : ℕ) : ℝ) :=
      Nat.cast_le.mpr hnat
    simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, mul_pow] using hcast
  have hroot : (556 : ℝ) * n ≤ (555 : ℝ) * (2 : ℝ) ^ ((Δ : ℝ) / 512) :=
    le_of_pow_le_pow_left₀ (by decide) (by positivity) hreal
  have hsplit : (2 : ℝ) ^ (-(s : ℝ) / 512) =
      (2 : ℝ) ^ ((Δ : ℝ) / 512) * (2 : ℝ) ^ (-(((s : ℤ) + (Δ : ℤ) : ℤ) : ℝ) / 512) := by
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    congr 1; push_cast; ring
  have hs1 := (logExpLUT_512_1024_sandwich (s : ℤ)).1
  simp only [Int.cast_natCast] at hs1
  have hs2 := (logExpLUT_512_1024_sandwich ((s : ℤ) + (Δ : ℤ))).2
  have hpos_r : (0 : ℝ) < (2 : ℝ) ^ (-(((s : ℤ) + (Δ : ℤ) : ℤ) : ℝ) / 512) := by positivity
  have hmid : (n : ℝ) * (((556 : ℝ) / 555) *
        ((1024 : ℝ) * (2 : ℝ) ^ (-(((s : ℤ) + (Δ : ℤ) : ℤ) : ℝ) / 512))) ≤
      (1024 : ℝ) * (2 : ℝ) ^ (-(s : ℝ) / 512) := by
    rw [hsplit]
    have hmul := mul_le_mul_of_nonneg_right hroot hpos_r.le
    have hmul2 := mul_le_mul_of_nonneg_left hmul (by norm_num : (0 : ℝ) ≤ 1024 / 555)
    calc (n : ℝ) * (((556 : ℝ) / 555) *
          ((1024 : ℝ) * (2 : ℝ) ^ (-(((s : ℤ) + (Δ : ℤ) : ℤ) : ℝ) / 512)))
        = (1024 / 555) * (((556 : ℝ) * n) *
            (2 : ℝ) ^ (-(((s : ℤ) + (Δ : ℤ) : ℤ) : ℝ) / 512)) := by ring
      _ ≤ (1024 / 555) * (((555 : ℝ) * (2 : ℝ) ^ ((Δ : ℝ) / 512)) *
            (2 : ℝ) ^ (-(((s : ℤ) + (Δ : ℤ) : ℤ) : ℝ) / 512)) := hmul2
      _ = (1024 : ℝ) * ((2 : ℝ) ^ ((Δ : ℝ) / 512) *
            (2 : ℝ) ^ (-(((s : ℤ) + (Δ : ℤ) : ℤ) : ℝ) / 512)) := by ring
  calc (n : ℝ) * logExpLUT 512 1024 ((s : ℤ) + (Δ : ℤ))
      ≤ (n : ℝ) * (((556 : ℝ) / 555) *
          ((1024 : ℝ) * (2 : ℝ) ^ (-(((s : ℤ) + (Δ : ℤ) : ℤ) : ℝ) / 512))) :=
        mul_le_mul_of_nonneg_left hs2 (Nat.cast_nonneg n)
    _ ≤ (1024 : ℝ) * (2 : ℝ) ^ (-(s : ℝ) / 512) := hmid
    _ ≤ logExpLUT 512 1024 (s : ℤ) := hs1

private lemma logExpLUT_512_1024_shift (s Δ : ℕ) (hs1 : 1 ≤ s) :
    logExpLUT 512 1024 ((s : ℤ) + (Δ : ℤ)) =
      (f512 ((s + Δ - 1) % 512 + 1) : ℝ) *
        (2 : ℝ) ^ (-(((s + Δ - 1) / 512 : ℕ) : ℤ)) := by
  have hrs : ((((s + Δ - 1) % 512 + 1 : ℕ) : ℤ) +
        (((s + Δ - 1) / 512 : ℕ) : ℤ) * (512 : ℕ)) =
      (s : ℤ) + (Δ : ℤ) := by exact_mod_cast (by omega : (s + Δ - 1) % 512 + 1 + _ * 512 = s + Δ)
  rw [← hrs, logExpLUT_add_mul, logExpLUT_512_1024_eq_f512 (by omega) (by omega)]
  ring

private lemma lgMinus_512_1024_le_of_wit {n K s0 : ℕ} (hn : 0 < n)
    (hs1 : 1 ≤ s0) (hs512 : s0 ≤ 512)
    (hwit : n * f512 ((s0 + K) % 512 + 1) < f512 s0 <<< ((s0 + K) / 512)) :
    lgMinus 512 1024 n ≤ K := by
  refine lgMinus_le_of_exists (by decide) (by decide) hn (Finset.mem_Icc.mpr ⟨hs1, hs512⟩) ?_
  rw [logExpLUT_512_1024_shift s0 (K + 1) hs1, logExpLUT_512_1024_eq_f512 hs1 hs512,
    zpow_neg, zpow_natCast, ← mul_assoc, mul_inv_lt_iff₀ (by positivity),
    show s0 + (K + 1) - 1 = s0 + K by omega]
  have hwit' : n * f512 ((s0 + K) % 512 + 1) < f512 s0 * 2 ^ ((s0 + K) / 512) := by
    rwa [← Nat.shiftLeft_eq]
  exact_mod_cast hwit'

private lemma le_lgPlus_512_1024_of_wit {n K s0 : ℕ} (hn : 0 < n) (hK : 1 ≤ K)
    (hs1 : 1 ≤ s0) (hs512 : s0 ≤ 512)
    (hwit : f512 s0 <<< ((s0 + K - 2) / 512) < n * f512 ((s0 + K - 2) % 512 + 1)) :
    K ≤ lgPlus 512 1024 n := by
  refine le_lgPlus_of_exists (by decide) (by decide) hn hK (Finset.mem_Icc.mpr ⟨hs1, hs512⟩) ?_
  rw [logExpLUT_512_1024_shift s0 (K - 1) hs1, logExpLUT_512_1024_eq_f512 hs1 hs512,
    zpow_neg, zpow_natCast, ← mul_assoc, lt_mul_inv_iff₀ (by positivity),
    show s0 + (K - 1) - 1 = s0 + K - 2 by omega]
  have hwit' : f512 s0 * 2 ^ ((s0 + K - 2) / 512) < n * f512 ((s0 + K - 2) % 512 + 1) := by
    rwa [← Nat.shiftLeft_eq]
  exact_mod_cast hwit'

private def extendDoubling (oddFn : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | fuel + 1, n =>
    if n ≤ 1 then 0
    else if n % 2 = 0 then extendDoubling oddFn fuel (n / 2) + 512
    else oddFn ((n - 1) / 2)

private lemma extendDoubling_le {f oddFn : ℕ → ℕ} {N : ℕ}
    (hf1 : f 1 = 0)
    (hdouble : ∀ k, 0 < k → f (2 * k) = f k + 512)
    (hodd : ∀ k, 1 ≤ k → 2 * k + 1 ≤ N → oddFn k ≤ f (2 * k + 1)) :
    ∀ fuel n, 1 ≤ n → n ≤ N → n < 2 ^ fuel → extendDoubling oddFn fuel n ≤ f n := by
  intro fuel n hn1 hnN hfuel
  induction n using Nat.strong_induction_on generalizing fuel with
  | ind n ih =>
    cases fuel with
    | zero => exfalso; omega
    | succ fuel' =>
      dsimp only [extendDoubling]
      rcases Nat.eq_or_lt_of_le hn1 with rfl | hn_gt
      · simp [hf1]
      · split_ifs with h1 h2
        · omega
        · have hk1 : 1 ≤ n / 2 := by omega
          have hk_lt : n / 2 < n := by omega
          have hkN : n / 2 ≤ N := by omega
          have hpow : 2 ^ (fuel' + 1) = 2 * 2 ^ fuel' := by rw [pow_succ']
          have hk_fuel : n / 2 < 2 ^ fuel' := by omega
          have hsub := ih (n / 2) hk_lt fuel' hk1 hkN hk_fuel
          have heq : 2 * (n / 2) = n := by omega
          calc extendDoubling oddFn fuel' (n / 2) + 512
              ≤ f (n / 2) + 512 := Nat.add_le_add_right hsub 512
            _ = f (2 * (n / 2)) := (hdouble (n / 2) hk1).symm
            _ = f n := by rw [heq]
        · have hk1 : 1 ≤ (n - 1) / 2 := by omega
          have heq : 2 * ((n - 1) / 2) + 1 = n := by omega
          have hod := hodd ((n - 1) / 2) hk1 (by omega)
          rwa [heq] at hod

private lemma le_extendDoubling {f oddFn : ℕ → ℕ} {N : ℕ}
    (hf1 : f 1 = 0)
    (hdouble : ∀ k, 0 < k → f (2 * k) = f k + 512)
    (hodd : ∀ k, 1 ≤ k → 2 * k + 1 ≤ N → f (2 * k + 1) ≤ oddFn k) :
    ∀ fuel n, 1 ≤ n → n ≤ N → n < 2 ^ fuel → f n ≤ extendDoubling oddFn fuel n := by
  intro fuel n hn1 hnN hfuel
  induction n using Nat.strong_induction_on generalizing fuel with
  | ind n ih =>
    cases fuel with
    | zero => exfalso; omega
    | succ fuel' =>
      dsimp only [extendDoubling]
      rcases Nat.eq_or_lt_of_le hn1 with rfl | hn_gt
      · simp [hf1]
      · split_ifs with h1 h2
        · omega
        · have hk1 : 1 ≤ n / 2 := by omega
          have hk_lt : n / 2 < n := by omega
          have hkN : n / 2 ≤ N := by omega
          have hpow : 2 ^ (fuel' + 1) = 2 * 2 ^ fuel' := by rw [pow_succ']
          have hk_fuel : n / 2 < 2 ^ fuel' := by omega
          have hsub := ih (n / 2) hk_lt fuel' hk1 hkN hk_fuel
          have heq : 2 * (n / 2) = n := by omega
          calc f n = f (2 * (n / 2)) := by rw [heq]
            _ = f (n / 2) + 512 := hdouble (n / 2) hk1
            _ ≤ extendDoubling oddFn fuel' (n / 2) + 512 := Nat.add_le_add_right hsub 512
        · have hk1 : 1 ≤ (n - 1) / 2 := by omega
          have heq : 2 * ((n - 1) / 2) + 1 = n := by omega
          have hod := hodd ((n - 1) / 2) hk1 (by omega)
          rwa [heq] at hod

private def sumPow2 (f : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, a => f a
  | d + 1, a => sumPow2 f d a + sumPow2 f d (a + 2 ^ d)

private lemma sumPow2_eq (f : ℕ → ℕ) :
    ∀ d a, sumPow2 f d a = ∑ i ∈ Finset.Ico a (a + 2 ^ d), f i := by
  intro d
  induction d with
  | zero =>
    intro a
    simp only [sumPow2, pow_zero, Nat.Ico_succ_singleton, Finset.sum_singleton]
  | succ d ih =>
    intro a
    rw [sumPow2, ih a, ih (a + 2 ^ d)]
    have hpow : a + 2 ^ d + 2 ^ d = a + 2 ^ (d + 1) := by rw [pow_succ']; omega
    have hsplit : Finset.Ico a (a + 2 ^ (d + 1)) =
        Finset.Ico a (a + 2 ^ d) ∪ Finset.Ico (a + 2 ^ d) (a + 2 ^ d + 2 ^ d) := by
      rw [← hpow]
      exact (Finset.Ico_union_Ico_eq_Ico (Nat.le_add_right a _) (Nat.le_add_right _ _)).symm
    have hdisj : Disjoint (Finset.Ico a (a + 2 ^ d))
        (Finset.Ico (a + 2 ^ d) (a + 2 ^ d + 2 ^ d)) :=
      Finset.Ico_disjoint_Ico_consecutive a (a + 2 ^ d) (a + 2 ^ d + 2 ^ d)
    rw [hsplit, Finset.sum_union hdisj]

private lemma lbM_sum_eval :
    sumPow2 (extendDoubling lbMOdd 12) 10 1 = 4487864 := by
  decide

private lemma ubP_sum_768_eval :
    sumPow2 (extendDoubling ubPOdd 12) 9 1 +
      sumPow2 (extendDoubling ubPOdd 12) 8 513 = 3206198 := by
  decide

private lemma ubP_sum_256_eval :
    sumPow2 (extendDoubling ubPOdd 12) 8 1 = 862654 := by
  decide

private lemma lgm_sum_eval :
    sumPow2 (extendDoubling lgmValOdd 12) 10 1 = 4487991 := by
  decide

private lemma lgp_sum_768_eval :
    sumPow2 (extendDoubling lgpValOdd 12) 9 1 +
      sumPow2 (extendDoubling lgpValOdd 12) 8 513 = 3206098 := by
  decide

private lemma lgp_sum_256_eval :
    sumPow2 (extendDoubling lgpValOdd 12) 8 1 = 862622 := by
  decide

/-- Exact operating-point verification for Section IV-C (line 838): at `S = 512, M = 1024` and
composition `C = [768, 256]` (`N = 1024`), `logCCDMGamma 512 1024 768 256 ∈ [418816, 419328)`,
hence `logCCDMMaxK 512 1024 768 256 = 818` and `logCCDMRate 512 1024 768 256 = 818 / 1024`
(`0.7988 < 818 / 1024 < 0.7989`), and `logCCDMMatch` is injective and left-inverted by
`logCCDMDematch` at `k = 818`. -/
theorem section4c_operating_point_512_1024 :
    (418816 : ℤ) ≤ logCCDMGamma 512 1024 768 256 ∧
    logCCDMGamma 512 1024 768 256 < 419328 ∧
    logCCDMMaxK 512 1024 768 256 = 818 ∧
    logCCDMRate 512 1024 768 256 = 818 / 1024 ∧
    (0.7988 : ℝ) < logCCDMRate 512 1024 768 256 ∧
    logCCDMRate 512 1024 768 256 < (0.7989 : ℝ) ∧
    Function.Injective (logCCDMMatch 512 1024 768 256 (k := 818)) ∧
    (∀ v : Fin 818 → Fin 2,
      logCCDMMatch 512 1024 768 256 v ∈ constCompWords 1024 ![768, 256] ∧
      logCCDMDematch 512 1024 768 256 818 (logCCDMMatch 512 1024 768 256 v) = v) := by
  have hlow_lbM := checkLbMBlocks_spec (pow512 555) (pow512 556)
    lbMOddChunks 0 check_lbMBlocks_ok
  have hlow_ubP := checkUbPBlocks_spec (pow512 555) (pow512 556)
    ubPOddChunks 0 check_ubPBlocks_ok
  have hlgm_w := checkLgmBlocks_spec lgmOddValChunks lgmOddWitChunks
    0 check_lgmBlocks_ok
  have hlgp_w := checkLgpBlocks_spec lgpOddValChunks lgpOddWitChunks
    0 check_lgpBlocks_ok
  have hlbM_odd : ∀ k, 1 ≤ k → 2 * k + 1 ≤ 1024 →
      lbMOdd k ≤ lgMinus 512 1024 (2 * k + 1) := by
    intro k hk1 hkN
    have hq : k / 16 < lbMOddChunks.length := by rw [check_lbMBlocks_len]; omega
    have hj : k % 16 < 16 := Nat.mod_lt _ (by decide)
    have hpow := hlow_lbM (k / 16) hq (k % 16) hj (by omega)
    have hidx : 0 + 16 * (k / 16) + k % 16 = k := by omega
    rw [hidx] at hpow
    exact le_lgMinus_of_pow512 (by omega) hpow
  have hubP_odd : ∀ k, 1 ≤ k → 2 * k + 1 ≤ 768 →
      lgPlus 512 1024 (2 * k + 1) ≤ ubPOdd k := by
    intro k hk1 hkN
    have hq : k / 16 < ubPOddChunks.length := by rw [check_ubPBlocks_len]; omega
    have hj : k % 16 < 16 := Nat.mod_lt _ (by decide)
    have hpow := hlow_ubP (k / 16) hq (k % 16) hj (by omega)
    have hidx : 0 + 16 * (k / 16) + k % 16 = k := by omega
    rw [hidx] at hpow
    exact lgPlus_le_of_pow512 (by omega) hpow
  have hlgm_odd : ∀ k, 1 ≤ k → 2 * k + 1 ≤ 1024 →
      lgMinus 512 1024 (2 * k + 1) ≤ lgmValOdd k := by
    intro k hk1 hkN
    have hq : k / 16 < min lgmOddValChunks.length lgmOddWitChunks.length := by
      rw [check_lgmValBlocks_len, check_lgmWitBlocks_len]; omega
    have hj : k % 16 < 16 := Nat.mod_lt _ (by decide)
    have hw := hlgm_w (k / 16) hq (k % 16) hj (by omega)
    have hidx : 0 + 16 * (k / 16) + k % 16 = k := by omega
    simp only [hidx] at hw
    exact lgMinus_512_1024_le_of_wit (by omega) hw.1 hw.2.1 hw.2.2
  have hlgp_odd : ∀ k, 1 ≤ k → 2 * k + 1 ≤ 768 →
      lgpValOdd k ≤ lgPlus 512 1024 (2 * k + 1) := by
    intro k hk1 hkN
    have hq : k / 16 < min lgpOddValChunks.length lgpOddWitChunks.length := by
      rw [check_lgpValBlocks_len, check_lgpWitBlocks_len]; omega
    have hj : k % 16 < 16 := Nat.mod_lt _ (by decide)
    have hw := hlgp_w (k / 16) hq (k % 16) hj (by omega)
    have hidx : 0 + 16 * (k / 16) + k % 16 = k := by omega
    simp only [hidx] at hw
    exact le_lgPlus_512_1024_of_wit (by omega) hw.1 hw.2.1 hw.2.2.1 hw.2.2.2
  have hdm : ∀ k, 0 < k → lgMinus 512 1024 (2 * k) = lgMinus 512 1024 k + 512 :=
    fun _ hk ↦ lgMinus_two_mul (by decide) (by decide) hk
  have hdp : ∀ k, 0 < k → lgPlus 512 1024 (2 * k) = lgPlus 512 1024 k + 512 :=
    fun _ hk ↦ lgPlus_two_mul (by decide) (by decide) hk
  have hIcc1024 : Finset.Icc 1 1024 = Finset.Ico 1 (1 + 2 ^ 10) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
  have hIcc256 : Finset.Icc 1 256 = Finset.Ico 1 (1 + 2 ^ 8) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
  have hsum768_eq (g : ℕ → ℕ) :
      sumPow2 g 9 1 + sumPow2 g 8 513 = ∑ j ∈ Finset.Icc 1 768, g j := by
    rw [sumPow2_eq, sumPow2_eq]
    have hsplit : Finset.Icc 1 768 = Finset.Ico 1 (1 + 2 ^ 9) ∪ Finset.Ico 513 (513 + 2 ^ 8) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ico]; omega
    have hdisj : Disjoint (Finset.Ico 1 (1 + 2 ^ 9)) (Finset.Ico 513 (513 + 2 ^ 8)) := by
      rw [show (1 + 2 ^ 9 : ℕ) = 513 by decide]
      exact Finset.Ico_disjoint_Ico_consecutive 1 513 (513 + 2 ^ 8)
    rw [hsplit, Finset.sum_union hdisj]
  have hsum_lbM : 4487864 ≤ ∑ i ∈ Finset.Icc 1 1024, lgMinus 512 1024 i := by
    rw [← lbM_sum_eval, sumPow2_eq, ← hIcc1024]
    refine Finset.sum_le_sum fun i hi ↦ ?_
    obtain ⟨hi1, hiN⟩ := Finset.mem_Icc.mp hi
    exact extendDoubling_le (lgMinus_one 512 1024) hdm hlbM_odd 12 i hi1 hiN (by omega)
  have hsum_ubP_768 : ∑ j ∈ Finset.Icc 1 768, lgPlus 512 1024 j ≤ 3206198 := by
    rw [← ubP_sum_768_eval, hsum768_eq]
    refine Finset.sum_le_sum fun j hj ↦ ?_
    obtain ⟨hj1, hjN⟩ := Finset.mem_Icc.mp hj
    exact le_extendDoubling (lgPlus_one 512 1024) hdp hubP_odd 12 j hj1 hjN (by omega)
  have hsum_ubP_256 : ∑ t ∈ Finset.Icc 1 256, lgPlus 512 1024 t ≤ 862654 := by
    rw [← ubP_sum_256_eval, sumPow2_eq, ← hIcc256]
    refine Finset.sum_le_sum fun t ht ↦ ?_
    obtain ⟨ht1, htN⟩ := Finset.mem_Icc.mp ht
    exact le_extendDoubling (lgPlus_one 512 1024) hdp
      (fun k hk1 hk256 ↦ hubP_odd k hk1 (by omega)) 12 t ht1 htN (by omega)
  have hsum_ubM : ∑ i ∈ Finset.Icc 1 1024, lgMinus 512 1024 i ≤ 4487991 := by
    rw [← lgm_sum_eval, sumPow2_eq, ← hIcc1024]
    refine Finset.sum_le_sum fun i hi ↦ ?_
    obtain ⟨hi1, hiN⟩ := Finset.mem_Icc.mp hi
    exact le_extendDoubling (lgMinus_one 512 1024) hdm hlgm_odd 12 i hi1 hiN (by omega)
  have hsum_lbP_768 : 3206098 ≤ ∑ j ∈ Finset.Icc 1 768, lgPlus 512 1024 j := by
    rw [← lgp_sum_768_eval, hsum768_eq]
    refine Finset.sum_le_sum fun j hj ↦ ?_
    obtain ⟨hj1, hjN⟩ := Finset.mem_Icc.mp hj
    exact extendDoubling_le (lgPlus_one 512 1024) hdp hlgp_odd 12 j hj1 hjN (by omega)
  have hsum_lbP_256 : 862622 ≤ ∑ t ∈ Finset.Icc 1 256, lgPlus 512 1024 t := by
    rw [← lgp_sum_256_eval, sumPow2_eq, ← hIcc256]
    refine Finset.sum_le_sum fun t ht ↦ ?_
    obtain ⟨ht1, htN⟩ := Finset.mem_Icc.mp ht
    exact extendDoubling_le (lgPlus_one 512 1024) hdp
      (fun k hk1 hk256 ↦ hlgp_odd k hk1 (by omega)) 12 t ht1 htN (by omega)
  have hgam_lo : (418816 : ℤ) ≤ logCCDMGamma 512 1024 768 256 := by
    rw [logCCDMGamma_def, show (768 : ℕ) + 256 = 1024 by rfl]
    have h1 : (4487864 : ℤ) ≤ ∑ i ∈ Finset.Icc 1 1024, (lgMinus 512 1024 i : ℤ) := by
      exact_mod_cast hsum_lbM
    have h2 : ∑ j ∈ Finset.Icc 1 768, (lgPlus 512 1024 j : ℤ) ≤ (3206198 : ℤ) := by
      exact_mod_cast hsum_ubP_768
    have h3 : ∑ t ∈ Finset.Icc 1 256, (lgPlus 512 1024 t : ℤ) ≤ (862654 : ℤ) := by
      exact_mod_cast hsum_ubP_256
    omega
  have hgam_hi : logCCDMGamma 512 1024 768 256 < 419328 := by
    rw [logCCDMGamma_def, show (768 : ℕ) + 256 = 1024 by rfl]
    have h1 : ∑ i ∈ Finset.Icc 1 1024, (lgMinus 512 1024 i : ℤ) ≤ (4487991 : ℤ) := by
      exact_mod_cast hsum_ubM
    have h2 : (3206098 : ℤ) ≤ ∑ j ∈ Finset.Icc 1 768, (lgPlus 512 1024 j : ℤ) := by
      exact_mod_cast hsum_lbP_768
    have h3 : (862622 : ℤ) ≤ ∑ t ∈ Finset.Icc 1 256, (lgPlus 512 1024 t : ℤ) := by
      exact_mod_cast hsum_lbP_256
    omega
  have hk_eq : logCCDMMaxK 512 1024 768 256 = 818 := by
    rw [logCCDMMaxK_def]
    set γ := logCCDMGamma 512 1024 768 256
    have hdiv : γ / ((512 : ℕ) : ℤ) = 818 := by omega
    rw [hdiv]; decide
  have hrate_eq : logCCDMRate 512 1024 768 256 = 818 / 1024 := by
    rw [logCCDMRate_def, hk_eq]; norm_num
  refine ⟨hgam_lo, hgam_hi, hk_eq, hrate_eq, by rw [hrate_eq]; norm_num,
    by rw [hrate_eq]; norm_num,
    logCCDMMatch_injective (S := 512) (M := 1024) (by decide) (by decide)
      768 256 818 (by omega) (by omega),
    fun v ↦ ⟨logCCDMMatch_mem_constCompWords (S := 512) (M := 1024)
        (by decide) (by decide) 768 256 v,
      logCCDMDematch_logCCDMMatch (S := 512) (M := 1024) (by decide) (by decide)
        768 256 818 (by omega) (by omega) v⟩⟩

end OperatingPointProofs

end Papers.arxiv_2207_04040
