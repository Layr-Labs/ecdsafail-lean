import ECDSAAdd.Submission.Entrant.MainT4

/-!
# `OptSquareKnownL3`: known-control pass over the first nineteen operations of the interpolation

`OptSquareKnownL2` (in `MainT4`) runs the `KnownTabL` pass over the first 2,537 instructions of
`W4_Toom4_Square.toom4MidOptimized`. Each of its slice lemmas re-evaluates the leaf schedule
`toom4LeavesMake` in the kernel, so a longer prefix was too expensive. Here the leaf registers, the free
pool and `y3_0` are checked once against literals (`leafLits_eq`). Each operation of the 21-operation
interpolation is then scanned by one `decide +kernel` lemma over `W4_Toom4_L2.toom4InterpFwdL2Ops` at the
literal registers. The tracked set adds `5031` (bit 2 of the odd square `r3`) and six more wires of the
clean free pool to the fourteen wires of `OptSquareKnownL2.midWiresT`. Over operations 01-19 (23,900
instructions) the pass removes fifteen Toffolis: the seven of `OptSquareKnownL2` and eight more.
-/

section
set_option autoImplicit false
set_option linter.unusedVariables false

namespace ECDSAAdd.Entrant.OptSquareKnownL3

open ECDSAAdd Challenge ECDSAAdd.Arithmetic ECDSAAdd.Secp256k1

/-- Literal values of `r0Hi, r1, r2, r3, r4, r5, r6Hi`, `toom4P37` and `[y3_0]` after the leaf schedule. -/
def leafLits : List (List Wire) :=
  [[4180, 4115, 4263, 4264, 4265, 4183, 4266, 4182, 4267, 4181, 4268, 4247, 4269, 4248, 4270, 4249, 4271,
    4250, 4272, 4472, 4273, 4477, 4274, 4473, 4275, 4476, 4276, 4474, 4277, 4475, 4278, 4246, 4279, 4311, 4280,
    4310, 4281, 4309, 4282, 4308, 4283, 4307, 4284, 4306, 4285, 4305, 4286, 4304, 4287, 4303, 4288, 4302, 4289,
    4301, 4290, 4300, 4291, 4299, 4292, 4298, 4293, 4297, 4294, 4296, 4295, 5636, 5635, 5634, 5633, 5632, 5631,
    5630, 5629, 5628, 5627, 5626, 5625, 5624, 5623, 5622, 5621, 5620, 5619, 5618, 5617, 5616, 5615, 5614, 5613,
    5612, 5611, 5610, 5609, 5608, 5607, 5606, 5605, 5604, 5603, 5602, 5601, 5600, 5599, 5598, 5597, 5596, 5595,
    5594, 5593, 5592, 5591, 5590, 5555, 5556, 5554, 5557, 5553, 5558, 5552, 5559, 5551, 5560, 5550, 5561,
    5549],
   [4312, 4313, 4314, 4315, 4316, 4317, 4318, 4319, 4320, 4321, 4322, 4323, 4324, 4325, 4326, 4327, 4328,
    4329, 4330, 4331, 4332, 4333, 4334, 4335, 4336, 4337, 4338, 4339, 4340, 4341, 4342, 4343, 4344, 4345, 4346,
    4347, 4348, 4349, 4350, 4351, 4352, 4353, 4354, 4355, 4356, 4357, 4358, 4359, 4360, 4361, 4362, 4363, 4364,
    4365, 4366, 4367, 4368, 4369, 4370, 4371, 4372, 4373, 4374, 4375, 4376, 4377, 4378, 4379, 4380, 4381, 4382,
    4383, 4384, 4385, 4386, 4387, 4388, 4389, 4390, 4391, 4392, 4393, 4394, 4395, 4396, 4397, 4398, 4399, 4400,
    4401, 4402, 4403, 4404, 4405, 4406, 4407, 4408, 4409, 4410, 4411, 4412, 4413, 4414, 4415, 4416, 4417, 4418,
    4419, 4420, 4421, 4422, 4423, 4424, 4425, 4426, 4427, 4428, 4429, 4430, 4431, 4432, 4433, 4434, 4435, 4436,
    4437, 4438, 4439, 4440, 4441, 4442, 4443],
   [4893, 4892, 4891, 4890, 4889, 4888, 4887, 4886, 4832, 4629, 4628, 4627, 4626, 4625, 4624, 4623, 4622,
    4621, 4620, 4619, 4618, 4617, 4616, 4615, 4614, 4613, 4612, 4611, 4610, 4609, 4608, 4607, 4606, 4605, 4604,
    4603, 4602, 4601, 4600, 4599, 4598, 4597, 4596, 4595, 4594, 4593, 4592, 4591, 4590, 4589, 4588, 4587, 4586,
    4585, 4584, 4583, 4582, 4581, 4580, 4579, 4578, 4577, 4576, 4575, 4574, 4573, 4572, 4571, 4570, 4569, 4568,
    4567, 4566, 4565, 4564, 4563, 4562, 4561, 4560, 4559, 4558, 4557, 4556, 4555, 4554, 4553, 4552, 4551, 4550,
    4549, 4548, 4547, 4546, 4545, 4544, 4543, 4542, 4541, 4540, 4539, 4538, 4537, 4536, 4535, 4534, 4533, 4532,
    4531, 4530, 4529, 4528, 4527, 4526, 4525, 4524, 4523, 4522, 4521, 4520, 4519, 4518, 4517, 4516, 4515, 4514,
    4513, 4512, 4511, 4510, 4509],
   [4251, 5030, 5031, 5032, 5096, 5033, 5095, 5034, 5094, 5035, 5093, 5036, 5092, 5037, 5091, 5038, 5090,
    5039, 5089, 5040, 5088, 5041, 5087, 5042, 5086, 5043, 5085, 5044, 5084, 5045, 5083, 5046, 5082, 5047, 5081,
    5048, 5080, 5049, 5079, 5050, 5078, 5051, 5077, 5052, 5076, 5053, 5075, 5054, 5074, 5055, 5073, 5056, 5072,
    5057, 5071, 5058, 5070, 5059, 5069, 5060, 5068, 5061, 5067, 5062, 5066, 5063, 5065, 5064, 5452, 5451, 5450,
    5449, 5448, 5447, 5446, 5445, 5444, 5443, 5442, 5441, 5440, 5439, 5438, 5437, 5436, 5435, 5434, 5433, 5432,
    5431, 5430, 5429, 5428, 5427, 5426, 5425, 5424, 5423, 5422, 5421, 5420, 5419, 5418, 5417, 5416, 5415, 5414,
    5413, 5412, 5411, 5410, 5409, 5408, 5407, 5406, 5405, 5404, 5403, 5402, 5399, 5143, 5142, 5141, 5140, 5139,
    5138, 5137, 5136, 5135, 5134, 5133, 5132, 5131, 5130, 5129, 5128],
   [5028, 5027, 5127, 5026, 5126, 5025, 5125, 5024, 5124, 5023, 5123, 5022, 5122, 5020, 5121, 5018, 5120,
    5017, 5119, 5015, 5118, 5013, 5117, 5012, 5116, 5010, 5115, 5008, 5114, 5007, 5113, 5005, 5112, 5003, 5111,
    5002, 5110, 5000, 4958, 4998, 4959, 4997, 4960, 4995, 4961, 4993, 4962, 4992, 4963, 4990, 4965, 4988, 4967,
    4987, 4968, 4985, 4970, 4983, 4972, 4982, 4973, 4980, 4975, 4978, 4977, 5453, 5454, 5455, 5456, 5457, 5458,
    5459, 5460, 5461, 5462, 5463, 5464, 5465, 5466, 5467, 5468, 5469, 5470, 5471, 5472, 5473, 5474, 5475, 5476,
    5477, 5478, 5479, 5480, 5481, 5482, 5483, 5484, 5485, 5486, 5487, 5488, 5489, 5490, 5491, 5492, 5493, 5494,
    5495, 5496, 5497, 5498, 5499, 5500, 5501, 5502, 5503, 5504, 5505, 5506, 5507, 5508, 5509, 5510, 5511, 5512,
    5513, 5514, 5515, 5516, 5517, 5518, 5519, 5520, 5521, 5522],
   [4478, 4471, 4479, 4470, 4480, 4469, 4481, 4468, 4482, 4467, 4483, 4466, 4484, 4465, 4485, 4464, 4486,
    4463, 4487, 4462, 4488, 4461, 4489, 4460, 4490, 4459, 4491, 4458, 4492, 4457, 4493, 4456, 4494, 4455, 4495,
    4454, 4496, 4453, 4497, 4452, 4498, 4451, 4499, 4450, 4500, 4449, 4501, 4448, 4502, 4447, 4503, 4446, 4504,
    4445, 4505, 4444, 4506, 4507, 4508, 4957, 4956, 4955, 4894, 4954, 4895, 4953, 4896, 4952, 4897, 4951, 4898,
    4950, 4899, 4949, 4900, 4948, 4901, 4947, 4902, 4946, 4903, 4945, 4904, 4944, 4905, 4943, 4906, 4942, 4907,
    4941, 4908, 4940, 4909, 4939, 4910, 4938, 4911, 4937, 4912, 4936, 4913, 4935, 4914, 4934, 4915, 4933, 4916,
    4932, 4917, 4931, 4918, 4930, 4919, 4929, 4920, 4928, 4921, 4927, 4922, 4926, 4923, 4925, 4924, 5109, 5108,
    5107, 5106, 5105, 5104, 5103, 5102, 5101, 5100, 5099, 5098, 5097],
   [4179, 4178, 4177, 4176, 4175, 4174, 4173, 4172, 4171, 4170, 4169, 4168, 4167, 4166, 4165, 4164, 4163,
    4162, 4161, 4160, 4159, 4158, 4157, 4156, 4155, 4154, 4153, 4152, 4151, 4150, 4149, 4148, 4147, 4146, 4145,
    4144, 4143, 4142, 4141, 4140, 4139, 4138, 4137, 4136, 4135, 4134, 4133, 4132, 4131, 4130, 4129, 4128, 4127,
    4126, 4125, 4124, 4123, 4122, 4121, 4120, 4119, 4118, 4117, 4116, 4245, 4244, 4243, 4242, 4241, 4240, 4239,
    4238, 4237, 4236, 4235, 4234, 4233, 4232, 4231, 4230, 4229, 4228, 4227, 4226, 4225, 4224, 4223, 4222, 4221,
    4220, 4219, 4218, 4217, 4216, 4215, 4214, 4213, 4212, 4211, 4210, 4209, 4208, 4207, 4206, 4205, 4204, 4203,
    4202, 4201, 4200, 4199, 4198, 4197, 4196, 4195, 4194, 4193, 4192, 4191, 4190, 4189, 4188, 4187, 4186, 4185,
    4184],
   [4258, 4257, 4256, 5562, 4255, 5548, 4254, 5563, 4253, 5547, 4252, 5564, 5029, 5546, 5523, 5565, 5589,
    5545, 5588, 5566, 5587, 5544, 5524, 5567, 5586, 5543, 5525, 5568, 5585, 5542, 5526, 5569, 5584, 5541, 5527,
    5570, 5583, 5540, 5528, 5571, 5582, 5539, 5529, 5572, 5581, 5538, 5530, 5573, 5580, 5537, 5531, 5574, 5579,
    5536, 5532, 5575, 5578, 5535, 5533, 5576, 5577, 5534, 4259, 4260, 4261, 4262, 5637, 5638, 5639, 5640, 5641,
    5642, 5643, 5644, 5645, 5646, 5647, 5648, 5649, 5650, 5651, 5652, 5653, 5654, 5655],
   [450]]

set_option maxRecDepth 1000000 in
/-- The leaf registers, the free pool and `y3_0` after the leaf schedule are the literals `leafLits`. -/
theorem leafLits_eq :
    [OptSquare.toom4LeafRegs.r0Hi, OptSquare.toom4LeafRegs.r1, OptSquare.toom4LeafRegs.r2,
      OptSquare.toom4LeafRegs.r3, OptSquare.toom4LeafRegs.r4, OptSquare.toom4LeafRegs.r5,
      OptSquare.toom4LeafRegs.r6Hi, OptSquare.toom4P37, [(W4_Toom4_Square.toom4M.drop 191).headD 0]] =
      leafLits := by
  decide +kernel

def litRegs : W4_Toom4_Square.LeafRegs :=
  ⟨leafLits.getD 0 [], leafLits.getD 1 [], leafLits.getD 2 [], leafLits.getD 3 [], leafLits.getD 4 [],
    leafLits.getD 5 [], leafLits.getD 6 []⟩

def litPool : List Wire := leafLits.getD 7 []

def litY3 : Wire := (leafLits.getD 8 []).headD 0

theorem regs_of_lits (L : W4_Toom4_Square.LeafRegs) (P : List Wire) (y : Wire) (l : List (List Wire))
    (h : [L.r0Hi, L.r1, L.r2, L.r3, L.r4, L.r5, L.r6Hi, P, [y]] = l) :
    L = ⟨l.getD 0 [], l.getD 1 [], l.getD 2 [], l.getD 3 [], l.getD 4 [], l.getD 5 [], l.getD 6 []⟩ ∧
      P = l.getD 7 [] ∧ y = (l.getD 8 []).headD 0 := by
  subst h
  exact ⟨rfl, rfl, rfl⟩

attribute [local irreducible] OptSquare.toom4LeafRegs OptSquare.toom4P37 W4_Toom4_Square.toom4M in
theorem lits_facts :
    OptSquare.toom4LeafRegs = litRegs ∧ OptSquare.toom4P37 = litPool ∧
      (W4_Toom4_Square.toom4M.drop 191).headD 0 = litY3 :=
  regs_of_lits _ _ _ _ leafLits_eq

/-- The 21 operation programs of the interpolation at the literal registers. -/
def opsL : List Program := W4_Toom4_L2.toom4InterpFwdL2Ops litY3 litRegs litPool

theorem joinOps_take_succ : ∀ (l : List Program) (n : Nat),
    W4_Toom4_L2.joinOps (l.take (n + 1)) = W4_Toom4_L2.joinOps (l.take n) ++ l.getD n []
  | [], n => by simp [W4_Toom4_L2.joinOps]
  | p :: ps, 0 => by simp [W4_Toom4_L2.joinOps]
  | p :: ps, n + 1 => by
    simp only [List.take_succ_cons, W4_Toom4_L2.joinOps, List.getD_cons_succ, List.append_assoc]
    rw [joinOps_take_succ ps n]

theorem joinOps_take_prefix : ∀ (l : List Program) (n : Nat),
    W4_Toom4_L2.joinOps (l.take n) <+: W4_Toom4_L2.joinOps l
  | [], n => by simp [W4_Toom4_L2.joinOps]
  | p :: ps, 0 => by simp [W4_Toom4_L2.joinOps]
  | p :: ps, n + 1 => by
    simp only [List.take_succ_cons, W4_Toom4_L2.joinOps]
    exact (List.prefix_append_right_inj p).mpr (joinOps_take_prefix ps n)

/-- The interpolation at the literal registers is a prefix of the middle stages. -/
theorem interp_prefix : W4_Toom4_L2.joinOps opsL <+: W4_Toom4_Square.toom4MidOptimized := by
  have h := OptSquareKnownL2.midInterp_prefix
  rw [W4_Toom4_L2.toom4InterpFwdL2_ops] at h
  obtain ⟨hL, hP, hy⟩ := lits_facts
  rw [hL, hP, hy] at h
  exact h

/-- One-pass results compose over one more operation. -/
theorem runS_step (full : Nat) (T : List Wire) (l : List Program) (n : Nat)
    (e e' e'' : List (Option Nat)) (a b : Nat)
    (h1 : OptSquareKnownL2.runS full T e 0 (W4_Toom4_L2.joinOps (l.take n)) = (a, e'))
    (h2 : OptSquareKnownL2.runS full T e' 0 (l.getD n []) = (b, e'')) :
    OptSquareKnownL2.runS full T e 0 (W4_Toom4_L2.joinOps (l.take (n + 1))) = (a + b, e'') := by
  rw [joinOps_take_succ]
  rw [OptSquareKnownL2.runS_eq] at h1 h2 ⊢
  rw [Prod.mk.injEq] at h1 h2
  rw [OptSquareKnownL2.scanT_append, OptSquareKnownL2.stT_append, h1.2, h1.1, KnownTabL.scanT_shift,
    h2.1, h2.2]

theorem runS_take_zero (full : Nat) (T : List Wire) (l : List Program) (e : List (Option Nat)) :
    OptSquareKnownL2.runS full T e 0 (W4_Toom4_L2.joinOps (l.take 0)) = (0, e) := by
  simp only [List.take_zero, W4_Toom4_L2.joinOps]
  rfl

/-- Tracked wires: the fourteen of `OptSquareKnownL2.midWiresT`, bit 2 of `r3` (`5031`, clear because `r3`
    holds an odd square) and six more wires of the clean free pool. -/
def midW : List Wire :=
  [5540, 5528, 4261, 4255, 4256, 4251, 5030, 5028, 5027, 5127, 4312, 4313, 4893, 4892, 5031,
    5524, 5534, 5548, 5577, 5640, 5647]

/-- Tables at the start of the middle stages (`OptSquareKnownL2.midTabs` and seven clear wires). -/
def tab00 : List (Option Nat) :=
  [some 0, some 0, some 0, some 0, some 0, some 3, some 0, some 3, some 0, some 0, some 2, some 0, some 2,
    some 0, some 0, some 0, some 0, some 0, some 0, some 0, some 0]

theorem litWires_ok :
    (litRegs.r1 = 4312 :: 4313 :: litRegs.r1.drop 2 ∧ litRegs.r2 = 4893 :: 4892 :: litRegs.r2.drop 2 ∧
      litRegs.r3 = 4251 :: 5030 :: 5031 :: litRegs.r3.drop 3 ∧
      litRegs.r4 = 5028 :: 5027 :: 5127 :: litRegs.r4.drop 3) ∧
    (∀ w ∈ [5540, 5528, 4261, 4255, 4256, 5524, 5534, 5548, 5577, 5640, 5647], w ∈ litPool) := by
  decide +kernel

attribute [local irreducible] W4_Toom4_Square.cleanPool1005 OptSquare.toom4LeavesMakeOpt
  W4_Toom4_Square.toom4LeavesMake OptSquare.toom4LeafRegs OptSquare.toom4P37 in
/-- The tables `tab00` are sound after the optimized leaf schedule, for the one symbol `bit 0 of r1`. -/
theorem midW_sound (s : State) (m : List Bool)
    (hPool : ∀ q ∈ W4_Toom4_Square.cleanPool1005, s.basis q = false) :
    ∃ j, (3 : Nat).testBit j = true ∧
      KnownTabL.SoundT j midW tab00 (run OptSquare.leavesMakeOpt m s) := by
  obtain ⟨hLv, hZero⟩ := OptSquareKnownL2.leafOpt s m hPool
  obtain ⟨hL, hP, -⟩ := lits_facts
  rw [hL] at hLv
  rw [hP] at hZero
  generalize run OptSquare.leavesMakeOpt m s = st at hLv hZero ⊢
  obtain ⟨⟨hr1, hr2, hr3, hr4⟩, hmem⟩ := litWires_ok
  have hz : ∀ w ∈ [5540, 5528, 4261, 4255, 4256, 5524, 5534, 5548, 5577, 5640, 5647],
      st.basis w = false := fun w hw => hZero w (hmem w hw)
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hz
  obtain ⟨z5540, z5528, z4261, z4255, z4256, z5524, z5534, z5548, z5577, z5640, z5647⟩ := hz
  have hR1 := hLv.2.1
  have hR2 := hLv.2.2.1
  have hR3 := hLv.2.2.2.1
  have hR4 := hLv.2.2.2.2.1
  rw [hr1] at hR1
  rw [hr2] at hR2
  rw [hr3] at hR3
  rw [hr4] at hR4
  have hB1 := OptSquareKnownL2.low_bits_of_square 4312 4313 _ _ _ hR1
  have hB2 := OptSquareKnownL2.low_bits_of_square 4893 4892 _ _ _ hR2
  have hB3 := OptSquareKnownL2.low_bits_of_odd_square 4251 5030 5031 _ _
    (W4_Toom4_Sem7a.y0rOf (regValue W4_Toom4_Square.toom4M s.basis) +
      W4_Toom4_Sem7a.y1Of (regValue W4_Toom4_Square.toom4M s.basis) +
      2 * W4_Toom4_Sem7a.y2Of (regValue W4_Toom4_Square.toom4M s.basis) +
      4 * W4_Toom4_Sem7a.y3Of (regValue W4_Toom4_Square.toom4M s.basis))
    (hR3.trans (by ring))
  obtain ⟨k4, hk4⟩ : ∃ k, Int.natAbs
      (((2 * W4_Toom4_Sem7a.y0rOf (regValue W4_Toom4_Square.toom4M s.basis) + 1 +
          4 * W4_Toom4_Sem7a.y2Of (regValue W4_Toom4_Square.toom4M s.basis) : Nat) : Int) -
        2 * ((W4_Toom4_Sem7a.y1Of (regValue W4_Toom4_Square.toom4M s.basis) +
          4 * W4_Toom4_Sem7a.y3Of (regValue W4_Toom4_Square.toom4M s.basis) : Nat) : Int)) = 2 * k + 1 := by
    have hodd : Odd (Int.natAbs
        (((2 * W4_Toom4_Sem7a.y0rOf (regValue W4_Toom4_Square.toom4M s.basis) + 1 +
            4 * W4_Toom4_Sem7a.y2Of (regValue W4_Toom4_Square.toom4M s.basis) : Nat) : Int) -
          2 * ((W4_Toom4_Sem7a.y1Of (regValue W4_Toom4_Square.toom4M s.basis) +
            4 * W4_Toom4_Sem7a.y3Of (regValue W4_Toom4_Square.toom4M s.basis) : Nat) : Int))) := by
      rw [Int.natAbs_odd]
      refine ⟨(W4_Toom4_Sem7a.y0rOf (regValue W4_Toom4_Square.toom4M s.basis) : Int) +
        2 * (W4_Toom4_Sem7a.y2Of (regValue W4_Toom4_Square.toom4M s.basis) : Int) -
        ((W4_Toom4_Sem7a.y1Of (regValue W4_Toom4_Square.toom4M s.basis) : Int) +
          4 * (W4_Toom4_Sem7a.y3Of (regValue W4_Toom4_Square.toom4M s.basis) : Int)), ?_⟩
      push_cast
      ring
    exact hodd
  have hB4 := OptSquareKnownL2.low_bits_of_odd_square 5028 5027 5127 _ _ k4 (hR4.trans (by rw [hk4]))
  have hpar : (st.basis 4893).toNat = (st.basis 4312).toNat := by
    rw [hB1.2, hB2.2]
    omega
  have h4893 : st.basis 4893 = st.basis 4312 := by
    cases h1 : st.basis 4893 <;> cases h2 : st.basis 4312 <;> simp only [h1, h2] at hpar ⊢ <;>
      exact absurd hpar (by decide)
  have h0 : ∀ w, st.basis w = false → (0 : Nat).testBit (st.basis 4312).toNat = st.basis w := by
    intro w hw; rw [hw]; simp
  have h3 : ∀ w, st.basis w = true → (3 : Nat).testBit (st.basis 4312).toNat = st.basis w := by
    intro w hw; rw [hw]; cases st.basis 4312 <;> rfl
  have h2 : (2 : Nat).testBit (st.basis 4312).toNat = st.basis 4312 := by
    cases st.basis 4312 <;> rfl
  refine ⟨(st.basis 4312).toNat, by cases st.basis 4312 <;> rfl, ?_⟩
  apply KnownTabL.sound_of_okT
  exact ⟨h0 _ z5540, h0 _ z5528, h0 _ z4261, h0 _ z4255, h0 _ z4256,
    h3 _ hB3.1, h0 _ hB3.2.1, h3 _ hB4.1, h0 _ hB4.2.1, h0 _ hB4.2.2,
    h2, h0 _ hB1.1, by rw [h4893]; exact h2, h0 _ hB2.1, h0 _ hB3.2.2,
    h0 _ z5524, h0 _ z5534, h0 _ z5548, h0 _ z5577, h0 _ z5640, h0 _ z5647, trivial⟩

/-! Tables at the operation boundaries. -/

def tab01 : List (Option Nat) :=
  [some 0, some 0, some 0, some 0, some 0, some 3, some 0, some 3, some 0, some 0, some 2, some 0, some 0,
    some 0, some 0, some 0, some 0, some 0, some 0, some 0, some 0]
def tab02 : List (Option Nat) :=
  [some 0, some 0, some 0, some 0, some 0, some 3, some 0, some 0, some 0, some 0, some 2, some 0, none,
    some 0, some 0, some 0, some 0, some 0, some 0, some 0, some 0]
def tab03 : List (Option Nat) :=
  [some 0, some 0, some 0, some 0, none, some 3, some 0, some 0, some 0, some 0, some 1, some 1, none,
    some 0, some 0, some 0, some 0, some 0, some 0, some 0, some 0]
def tab04 : List (Option Nat) :=
  [some 0, some 0, some 0, some 0, none, some 3, some 0, none, some 0, some 0, none, none, none, some 0,
    some 0, some 0, some 0, some 0, some 0, some 0, some 0]
def tab05 : List (Option Nat) :=
  [some 0, some 0, some 0, some 0, none, some 3, some 0, none, some 0, some 0, none, none, none, some 0,
    some 0, some 0, some 0, some 0, some 0, some 0, some 0]
def tab06 : List (Option Nat) :=
  [some 0, some 0, some 0, some 0, none, some 3, some 0, none, some 0, some 0, none, none, none, some 0,
    some 0, some 0, some 0, some 0, some 0, some 0, some 0]
def tab07 : List (Option Nat) :=
  [some 0, some 0, some 0, some 0, none, some 3, some 0, none, some 0, some 0, none, none, none, some 0,
    none, some 0, some 0, some 0, some 0, some 0, some 0]
def tab08 : List (Option Nat) :=
  [some 0, some 0, some 0, some 0, none, some 3, some 0, none, some 0, some 0, none, none, none, some 0,
    none, some 0, some 0, some 0, some 0, some 0, some 0]
def tab09 : List (Option Nat) :=
  [some 0, some 0, some 0, some 0, none, none, some 0, none, some 0, some 0, none, none, none, some 0, none,
    some 0, some 0, some 0, some 0, some 0, some 0]
def tab10 : List (Option Nat) :=
  [some 0, some 0, some 0, some 0, none, some 0, none, none, some 0, some 0, none, none, none, some 0, none,
    some 0, some 0, some 0, some 0, some 0, some 0]
def tab11 : List (Option Nat) :=
  [some 0, some 0, some 0, some 0, none, some 0, none, none, some 0, some 0, none, none, none, some 0, none,
    some 0, some 0, some 0, some 0, some 0, some 0]
def tab12 : List (Option Nat) :=
  [some 0, some 0, some 0, some 0, none, some 0, none, none, some 0, some 0, none, none, none, some 0, none,
    some 0, some 0, some 0, some 0, some 0, some 0]
def tab13 : List (Option Nat) :=
  [some 0, some 0, some 0, some 0, none, some 0, none, none, some 0, some 0, none, none, none, some 0, none,
    some 0, some 0, some 0, some 0, some 0, some 0]
def tab14 : List (Option Nat) :=
  [some 0, some 0, some 0, some 0, none, some 0, none, none, some 0, some 0, none, none, none, some 0, none,
    some 0, some 0, some 0, some 0, some 0, some 0]
def tab15 : List (Option Nat) :=
  [some 0, some 0, some 0, some 0, none, some 0, none, none, some 0, some 0, none, none, none, some 0, none,
    some 0, some 0, some 0, some 0, none, some 0]
def tab16 : List (Option Nat) :=
  [some 0, some 0, some 0, some 0, none, some 0, none, none, some 0, some 0, none, none, none, some 0, none,
    some 0, some 0, some 0, some 0, some 0, some 0]
def tab17 : List (Option Nat) :=
  [some 0, some 0, some 0, some 0, none, some 0, none, none, some 0, some 0, none, none, none, some 0, none,
    some 0, some 0, some 0, some 0, some 0, some 0]
def tab18 : List (Option Nat) :=
  [some 0, some 0, some 0, some 0, none, some 0, none, none, some 0, some 0, none, none, none, some 0, none,
    some 0, some 0, some 0, some 0, some 0, some 0]
def tab19 : List (Option Nat) :=
  [some 0, some 0, some 0, some 0, none, some 0, none, none, some 0, some 0, none, none, none, some 0, none,
    none, some 0, some 0, some 0, some 0, some 0]

set_option maxRecDepth 1000000 in
theorem op00 : OptSquareKnownL2.runS 3 midW tab00 0 (opsL.getD 0 []) = (2, tab01) := by
  decide +kernel
set_option maxRecDepth 1000000 in
theorem op01 : OptSquareKnownL2.runS 3 midW tab01 0 (opsL.getD 1 []) = (3, tab02) := by
  decide +kernel
set_option maxRecDepth 1000000 in
theorem op02 : OptSquareKnownL2.runS 3 midW tab02 0 (opsL.getD 2 []) = (2, tab03) := by
  decide +kernel
set_option maxRecDepth 1000000 in
theorem op03 : OptSquareKnownL2.runS 3 midW tab03 0 (opsL.getD 3 []) = (0, tab04) := by
  decide +kernel
set_option maxRecDepth 1000000 in
theorem op04 : OptSquareKnownL2.runS 3 midW tab04 0 (opsL.getD 4 []) = (0, tab05) := by
  decide +kernel
set_option maxRecDepth 1000000 in
theorem op05 : OptSquareKnownL2.runS 3 midW tab05 0 (opsL.getD 5 []) = (1, tab06) := by
  decide +kernel
set_option maxRecDepth 1000000 in
theorem op06 : OptSquareKnownL2.runS 3 midW tab06 0 (opsL.getD 6 []) = (1, tab07) := by
  decide +kernel
set_option maxRecDepth 1000000 in
theorem op07 : OptSquareKnownL2.runS 3 midW tab07 0 (opsL.getD 7 []) = (0, tab08) := by
  decide +kernel
set_option maxRecDepth 1000000 in
theorem op08 : OptSquareKnownL2.runS 3 midW tab08 0 (opsL.getD 8 []) = (3, tab09) := by
  decide +kernel
set_option maxRecDepth 1000000 in
theorem op09 : OptSquareKnownL2.runS 3 midW tab09 0 (opsL.getD 9 []) = (0, tab10) := by
  decide +kernel
set_option maxRecDepth 1000000 in
theorem op10 : OptSquareKnownL2.runS 3 midW tab10 0 (opsL.getD 10 []) = (1, tab11) := by
  decide +kernel
set_option maxRecDepth 1000000 in
theorem op11 : OptSquareKnownL2.runS 3 midW tab11 0 (opsL.getD 11 []) = (0, tab12) := by
  decide +kernel
set_option maxRecDepth 1000000 in
theorem op12 : OptSquareKnownL2.runS 3 midW tab12 0 (opsL.getD 12 []) = (0, tab13) := by
  decide +kernel
set_option maxRecDepth 1000000 in
theorem op13 : OptSquareKnownL2.runS 3 midW tab13 0 (opsL.getD 13 []) = (0, tab14) := by
  decide +kernel
set_option maxRecDepth 1000000 in
theorem op14 : OptSquareKnownL2.runS 3 midW tab14 0 (opsL.getD 14 []) = (0, tab15) := by
  decide +kernel
set_option maxRecDepth 1000000 in
theorem op15 : OptSquareKnownL2.runS 3 midW tab15 0 (opsL.getD 15 []) = (0, tab16) := by
  decide +kernel
set_option maxRecDepth 1000000 in
theorem op16 : OptSquareKnownL2.runS 3 midW tab16 0 (opsL.getD 16 []) = (0, tab17) := by
  decide +kernel
set_option maxRecDepth 1000000 in
theorem op17 : OptSquareKnownL2.runS 3 midW tab17 0 (opsL.getD 17 []) = (1, tab18) := by
  decide +kernel
set_option maxRecDepth 1000000 in
theorem op18 : OptSquareKnownL2.runS 3 midW tab18 0 (opsL.getD 18 []) = (1, tab19) := by
  decide +kernel

theorem midScan : KnownTabL.scanT 3 midW tab00 0 (W4_Toom4_L2.joinOps (opsL.take 19)) = 15 := by
  have q0 := runS_take_zero 3 midW opsL tab00
  have q1 := runS_step _ _ _ _ _ _ _ _ _ q0 op00
  have q2 := runS_step _ _ _ _ _ _ _ _ _ q1 op01
  have q3 := runS_step _ _ _ _ _ _ _ _ _ q2 op02
  have q4 := runS_step _ _ _ _ _ _ _ _ _ q3 op03
  have q5 := runS_step _ _ _ _ _ _ _ _ _ q4 op04
  have q6 := runS_step _ _ _ _ _ _ _ _ _ q5 op05
  have q7 := runS_step _ _ _ _ _ _ _ _ _ q6 op06
  have q8 := runS_step _ _ _ _ _ _ _ _ _ q7 op07
  have q9 := runS_step _ _ _ _ _ _ _ _ _ q8 op08
  have q10 := runS_step _ _ _ _ _ _ _ _ _ q9 op09
  have q11 := runS_step _ _ _ _ _ _ _ _ _ q10 op10
  have q12 := runS_step _ _ _ _ _ _ _ _ _ q11 op11
  have q13 := runS_step _ _ _ _ _ _ _ _ _ q12 op12
  have q14 := runS_step _ _ _ _ _ _ _ _ _ q13 op13
  have q15 := runS_step _ _ _ _ _ _ _ _ _ q14 op14
  have q16 := runS_step _ _ _ _ _ _ _ _ _ q15 op15
  have q17 := runS_step _ _ _ _ _ _ _ _ _ q16 op16
  have q18 := runS_step _ _ _ _ _ _ _ _ _ q17 op17
  have q19 := runS_step _ _ _ _ _ _ _ _ _ q18 op18
  rw [OptSquareKnownL2.runS_eq, Prod.mk.injEq] at q19
  rw [q19.1]

/-- The scanned prefix is the head of the middle stages. -/
theorem midHead_take :
    W4_Toom4_Square.toom4MidOptimized.take (W4_Toom4_L2.joinOps (opsL.take 19)).length =
      W4_Toom4_L2.joinOps (opsL.take 19) :=
  (List.prefix_iff_eq_take.mp ((joinOps_take_prefix opsL 19).trans interp_prefix)).symm

/-- The core with the `KnownTabL` pass over interpolation operations 01-19. -/
def coreO24_Known3 : Program :=
  OptSquareKnownL2.cutK 3 midW tab00 (W4_Toom4_L2.joinOps (opsL.take 19)).length
    OptSquare.leavesMakeOpt W4_Toom4_Square.toom4MidOptimized OptSquare.leavesClearOpt

attribute [local irreducible] OptSquare.leavesMakeOpt W4_Toom4_Square.toom4MidOptimized
  OptSquare.leavesClearOpt W4_Toom4_Square.cleanPool1005 in
theorem coreO24_Known3_spec : W4_Toom4_Outer.CoreToom4Spec coreO24_Known3 := by
  intro X M Bc hX hM s m hG hOut hMv hPool
  have hrun : run coreO24_Known3 m s = run OptSquare.coreO24_Opt m s :=
    OptSquareKnownL2.cutK_run _ _ _ 3 midW tab00 _ m s (fun m' => midW_sound s m' hPool)
  rw [hrun]
  exact OptSquare.coreO24_Opt_spec X M Bc hX hM s m hG hOut hMv hPool

attribute [local irreducible] OptSquare.leavesMakeOpt W4_Toom4_Square.toom4MidOptimized
  OptSquare.leavesClearOpt W4_Toom4_Square.cleanPool1005 in
theorem coreO24_Known3_static :
    (∀ w ∈ wires coreO24_Known3, w ∈ W4_Toom4_Square.toom4U) ∧
    GatePhysical coreO24_Known3 ∧
    toffoliCount coreO24_Known3 = 42690 ∧
    measurementCount coreO24_Known3 ≤ 44300 ∧
    Challenge.gateSlots coreO24_Known3 ≤ 712000 :=
  OptSquareKnownL2.cutK_static _ _ _ 3 midW tab00 _ 15 (by rw [midHead_take]; exact midScan)
    _ 42690 44300 712000 OptSquare.coreO24_Opt_static

/-- `OptSquare.squareOpt` over the cut core `coreO24_Known3`. -/
def squareKnown (k : Fp) : Program :=
  SquareOdd.fanY ++
    renameProgram SquareOdd.rotY coreO24_Known3 ++
    SquareOdd.fanY ++
    W4_Q1518_SquareB.routed24 (k + ((ControlLoan1589BFFold.K : Fp) + (W4_Toom4_Square.foldDelta : Fp)))

theorem squareKnown_oddNC (k : Fp) : SqOddContract.SquareOddNC (squareKnown k) k :=
  W4_Toom4_Outer.squareToom4_oddNC_gen coreO24_Known3 coreO24_Known3_spec k

end ECDSAAdd.Entrant.OptSquareKnownL3
end
