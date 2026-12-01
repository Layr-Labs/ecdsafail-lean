import ECDSAAdd.Submission.Entrant.E03
import ECDSAAdd.Submission.Entrant.E04
import ECDSAAdd.Submission.Entrant.E05
import ECDSAAdd.Framework.Syntax
import Mathlib.Tactic.Sat.FromLRAT
import ECDSAAdd.Framework.MeasuredLocality
import ECDSAAdd.Framework.WireRename
import ECDSAAdd.Arithmetic.MeasuredArithmeticPhysical
import ECDSAAdd.Baselines.SlotMapped
import ECDSAAdd.Arithmetic.PairFrameUnique
import ECDSAAdd.Arithmetic.KnownOutputAdderPhysical
import ECDSAAdd.Arithmetic.NarrowSignedRecord
import ECDSAAdd.Arithmetic.Compare
import ECDSAAdd.Arithmetic.ExactBorrowErase
import ECDSAAdd.Arithmetic.MeasuredCanonicalMod
import ECDSAAdd.Arithmetic.DisjointPrograms
import ECDSAAdd.Challenge.Contract
import Mathlib.Tactic.FinCases
import ECDSAAdd.Arithmetic.CuccaroStreamedSquareProof
import ECDSAAdd.Submission.Entrant.E06

-- ==== assemble.py: piece Fold98 [66532..] ====
section
section
open ECDSAAdd

section
namespace ECDSAAdd.Entrant.C163CoverFast
open C163Middle Arithmetic OwnDiagAll12Square
set_option autoImplicit false

set_option maxRecDepth 100000
set_option maxHeartbeats 100000000
attribute [local irreducible] ECDSAAdd.wires ECDSAAdd.run List.toFinset

theorem shared58_support:wires ParkAData.shared58⊆wires ParkAData.p0:=by
 change wires ParkAData.shared58⊆wires ((((((ParkAData.shared0++(ParkAData.shared1++ParkAData.shared2))++((ParkAData.shared3++ParkAData.shared4)++(ParkAData.shared5++ParkAData.shared6)))++(((ParkAData.shared7++ParkAData.shared8)++(ParkAData.shared9++ParkAData.shared10))++((ParkAData.shared11++ParkAData.shared12)++(ParkAData.shared13++ParkAData.shared14))))++(((ParkAData.shared15++(ParkAData.shared16++ParkAData.shared17))++((ParkAData.shared18++ParkAData.shared19)++(ParkAData.shared20++ParkAData.shared21)))++(((ParkAData.shared22++ParkAData.shared23)++(ParkAData.shared24++ParkAData.shared25))++((ParkAData.shared26++ParkAData.shared27)++(ParkAData.shared28++ParkAData.shared29)))))++((((ParkAData.shared30++(ParkAData.shared31++ParkAData.shared32))++((ParkAData.shared33++ParkAData.shared34)++(ParkAData.shared35++ParkAData.shared36)))++(((ParkAData.shared37++ParkAData.shared38)++(ParkAData.shared39++ParkAData.shared40))++((ParkAData.shared41++ParkAData.shared42)++(ParkAData.shared43++ParkAData.shared44))))++((((ParkAData.shared45++ParkAData.shared46)++(ParkAData.shared47++ParkAData.shared48))++((ParkAData.shared49++ParkAData.shared50)++(ParkAData.shared51++ParkAData.shared52)))++(((ParkAData.shared53++ParkAData.shared54)++(ParkAData.shared55++ParkAData.shared56))++((ParkAData.shared57++ParkAData.shared58)++(ParkAData.shared59++ParkAData.shared60))))))++(((((ParkAData.shared61++(ParkAData.shared62++ParkAData.shared63))++((ParkAData.shared64++ParkAData.shared65)++(ParkAData.shared66++ParkAData.shared67)))++(((ParkAData.shared68++ParkAData.shared69)++(ParkAData.shared70++ParkAData.shared71))++((ParkAData.shared72++ParkAData.shared73)++(ParkAData.shared74++ParkAData.shared75))))++(((ParkAData.shared76++(ParkAData.shared77++ParkAData.shared78))++((ParkAData.shared79++ParkAData.shared80)++(ParkAData.shared81++ParkAData.shared82)))++(((ParkAData.shared83++ParkAData.shared84)++(ParkAData.shared85++ParkAData.shared86))++((ParkAData.shared87++ParkAData.shared88)++(ParkAData.shared89++ParkAData.shared90)))))++((((ParkAData.shared91++(ParkAData.shared92++ParkAData.shared93))++((ParkAData.shared94++ParkAData.shared95)++(ParkAData.shared96++ParkAData.shared97)))++(((ParkAData.shared98++ParkAData.shared99)++(ParkAData.shared100++ParkAData.shared101))++((ParkAData.shared102++ParkAData.shared103)++(ParkAData.shared104++ParkAData.shared105))))++((((ParkAData.shared106++ParkAData.shared107)++(ParkAData.shared108++ParkAData.shared109))++((ParkAData.shared110++ParkAData.shared111)++(ParkAData.shared112++ParkAData.shared113)))++(((ParkAData.shared114++ParkAData.shared115)++(ParkAData.shared116++ParkAData.shared117))++((ParkAData.shared118++ParkAData.shared1)++(ParkAData.shared2++ParkAData.shared119)))))))
 exact ((((((((show wires ParkAData.shared58⊆wires ParkAData.shared58 from fun _ h=>h)).trans (C163Touch.append_right ParkAData.shared57 ParkAData.shared58)).trans (C163Touch.append_left (ParkAData.shared57++ParkAData.shared58) (ParkAData.shared59++ParkAData.shared60))).trans (C163Touch.append_right ((ParkAData.shared53++ParkAData.shared54)++(ParkAData.shared55++ParkAData.shared56)) ((ParkAData.shared57++ParkAData.shared58)++(ParkAData.shared59++ParkAData.shared60)))).trans (C163Touch.append_right (((ParkAData.shared45++ParkAData.shared46)++(ParkAData.shared47++ParkAData.shared48))++((ParkAData.shared49++ParkAData.shared50)++(ParkAData.shared51++ParkAData.shared52))) (((ParkAData.shared53++ParkAData.shared54)++(ParkAData.shared55++ParkAData.shared56))++((ParkAData.shared57++ParkAData.shared58)++(ParkAData.shared59++ParkAData.shared60))))).trans (C163Touch.append_right (((ParkAData.shared30++(ParkAData.shared31++ParkAData.shared32))++((ParkAData.shared33++ParkAData.shared34)++(ParkAData.shared35++ParkAData.shared36)))++(((ParkAData.shared37++ParkAData.shared38)++(ParkAData.shared39++ParkAData.shared40))++((ParkAData.shared41++ParkAData.shared42)++(ParkAData.shared43++ParkAData.shared44)))) ((((ParkAData.shared45++ParkAData.shared46)++(ParkAData.shared47++ParkAData.shared48))++((ParkAData.shared49++ParkAData.shared50)++(ParkAData.shared51++ParkAData.shared52)))++(((ParkAData.shared53++ParkAData.shared54)++(ParkAData.shared55++ParkAData.shared56))++((ParkAData.shared57++ParkAData.shared58)++(ParkAData.shared59++ParkAData.shared60)))))).trans (C163Touch.append_right ((((ParkAData.shared0++(ParkAData.shared1++ParkAData.shared2))++((ParkAData.shared3++ParkAData.shared4)++(ParkAData.shared5++ParkAData.shared6)))++(((ParkAData.shared7++ParkAData.shared8)++(ParkAData.shared9++ParkAData.shared10))++((ParkAData.shared11++ParkAData.shared12)++(ParkAData.shared13++ParkAData.shared14))))++(((ParkAData.shared15++(ParkAData.shared16++ParkAData.shared17))++((ParkAData.shared18++ParkAData.shared19)++(ParkAData.shared20++ParkAData.shared21)))++(((ParkAData.shared22++ParkAData.shared23)++(ParkAData.shared24++ParkAData.shared25))++((ParkAData.shared26++ParkAData.shared27)++(ParkAData.shared28++ParkAData.shared29))))) ((((ParkAData.shared30++(ParkAData.shared31++ParkAData.shared32))++((ParkAData.shared33++ParkAData.shared34)++(ParkAData.shared35++ParkAData.shared36)))++(((ParkAData.shared37++ParkAData.shared38)++(ParkAData.shared39++ParkAData.shared40))++((ParkAData.shared41++ParkAData.shared42)++(ParkAData.shared43++ParkAData.shared44))))++((((ParkAData.shared45++ParkAData.shared46)++(ParkAData.shared47++ParkAData.shared48))++((ParkAData.shared49++ParkAData.shared50)++(ParkAData.shared51++ParkAData.shared52)))++(((ParkAData.shared53++ParkAData.shared54)++(ParkAData.shared55++ParkAData.shared56))++((ParkAData.shared57++ParkAData.shared58)++(ParkAData.shared59++ParkAData.shared60))))))).trans (C163Touch.append_left (((((ParkAData.shared0++(ParkAData.shared1++ParkAData.shared2))++((ParkAData.shared3++ParkAData.shared4)++(ParkAData.shared5++ParkAData.shared6)))++(((ParkAData.shared7++ParkAData.shared8)++(ParkAData.shared9++ParkAData.shared10))++((ParkAData.shared11++ParkAData.shared12)++(ParkAData.shared13++ParkAData.shared14))))++(((ParkAData.shared15++(ParkAData.shared16++ParkAData.shared17))++((ParkAData.shared18++ParkAData.shared19)++(ParkAData.shared20++ParkAData.shared21)))++(((ParkAData.shared22++ParkAData.shared23)++(ParkAData.shared24++ParkAData.shared25))++((ParkAData.shared26++ParkAData.shared27)++(ParkAData.shared28++ParkAData.shared29)))))++((((ParkAData.shared30++(ParkAData.shared31++ParkAData.shared32))++((ParkAData.shared33++ParkAData.shared34)++(ParkAData.shared35++ParkAData.shared36)))++(((ParkAData.shared37++ParkAData.shared38)++(ParkAData.shared39++ParkAData.shared40))++((ParkAData.shared41++ParkAData.shared42)++(ParkAData.shared43++ParkAData.shared44))))++((((ParkAData.shared45++ParkAData.shared46)++(ParkAData.shared47++ParkAData.shared48))++((ParkAData.shared49++ParkAData.shared50)++(ParkAData.shared51++ParkAData.shared52)))++(((ParkAData.shared53++ParkAData.shared54)++(ParkAData.shared55++ParkAData.shared56))++((ParkAData.shared57++ParkAData.shared58)++(ParkAData.shared59++ParkAData.shared60)))))) (((((ParkAData.shared61++(ParkAData.shared62++ParkAData.shared63))++((ParkAData.shared64++ParkAData.shared65)++(ParkAData.shared66++ParkAData.shared67)))++(((ParkAData.shared68++ParkAData.shared69)++(ParkAData.shared70++ParkAData.shared71))++((ParkAData.shared72++ParkAData.shared73)++(ParkAData.shared74++ParkAData.shared75))))++(((ParkAData.shared76++(ParkAData.shared77++ParkAData.shared78))++((ParkAData.shared79++ParkAData.shared80)++(ParkAData.shared81++ParkAData.shared82)))++(((ParkAData.shared83++ParkAData.shared84)++(ParkAData.shared85++ParkAData.shared86))++((ParkAData.shared87++ParkAData.shared88)++(ParkAData.shared89++ParkAData.shared90)))))++((((ParkAData.shared91++(ParkAData.shared92++ParkAData.shared93))++((ParkAData.shared94++ParkAData.shared95)++(ParkAData.shared96++ParkAData.shared97)))++(((ParkAData.shared98++ParkAData.shared99)++(ParkAData.shared100++ParkAData.shared101))++((ParkAData.shared102++ParkAData.shared103)++(ParkAData.shared104++ParkAData.shared105))))++((((ParkAData.shared106++ParkAData.shared107)++(ParkAData.shared108++ParkAData.shared109))++((ParkAData.shared110++ParkAData.shared111)++(ParkAData.shared112++ParkAData.shared113)))++(((ParkAData.shared114++ParkAData.shared115)++(ParkAData.shared116++ParkAData.shared117))++((ParkAData.shared118++ParkAData.shared1)++(ParkAData.shared2++ParkAData.shared119)))))))
def known58:List Wire:=[4787]
theorem known58_checked:(known58.all (C163Touch.touched ParkAData.shared58))=true:=by decide +kernel
theorem known58_support:∀u∈known58,u∈wires ParkAData.p0:=by
 intro u hu
 exact shared58_support ((C163Touch.touched_spec _ _).mp (List.all_eq_true.mp known58_checked u hu))

theorem shared104_support:wires ParkAData.shared104⊆wires ParkAData.p0:=by
 change wires ParkAData.shared104⊆wires ((((((ParkAData.shared0++(ParkAData.shared1++ParkAData.shared2))++((ParkAData.shared3++ParkAData.shared4)++(ParkAData.shared5++ParkAData.shared6)))++(((ParkAData.shared7++ParkAData.shared8)++(ParkAData.shared9++ParkAData.shared10))++((ParkAData.shared11++ParkAData.shared12)++(ParkAData.shared13++ParkAData.shared14))))++(((ParkAData.shared15++(ParkAData.shared16++ParkAData.shared17))++((ParkAData.shared18++ParkAData.shared19)++(ParkAData.shared20++ParkAData.shared21)))++(((ParkAData.shared22++ParkAData.shared23)++(ParkAData.shared24++ParkAData.shared25))++((ParkAData.shared26++ParkAData.shared27)++(ParkAData.shared28++ParkAData.shared29)))))++((((ParkAData.shared30++(ParkAData.shared31++ParkAData.shared32))++((ParkAData.shared33++ParkAData.shared34)++(ParkAData.shared35++ParkAData.shared36)))++(((ParkAData.shared37++ParkAData.shared38)++(ParkAData.shared39++ParkAData.shared40))++((ParkAData.shared41++ParkAData.shared42)++(ParkAData.shared43++ParkAData.shared44))))++((((ParkAData.shared45++ParkAData.shared46)++(ParkAData.shared47++ParkAData.shared48))++((ParkAData.shared49++ParkAData.shared50)++(ParkAData.shared51++ParkAData.shared52)))++(((ParkAData.shared53++ParkAData.shared54)++(ParkAData.shared55++ParkAData.shared56))++((ParkAData.shared57++ParkAData.shared58)++(ParkAData.shared59++ParkAData.shared60))))))++(((((ParkAData.shared61++(ParkAData.shared62++ParkAData.shared63))++((ParkAData.shared64++ParkAData.shared65)++(ParkAData.shared66++ParkAData.shared67)))++(((ParkAData.shared68++ParkAData.shared69)++(ParkAData.shared70++ParkAData.shared71))++((ParkAData.shared72++ParkAData.shared73)++(ParkAData.shared74++ParkAData.shared75))))++(((ParkAData.shared76++(ParkAData.shared77++ParkAData.shared78))++((ParkAData.shared79++ParkAData.shared80)++(ParkAData.shared81++ParkAData.shared82)))++(((ParkAData.shared83++ParkAData.shared84)++(ParkAData.shared85++ParkAData.shared86))++((ParkAData.shared87++ParkAData.shared88)++(ParkAData.shared89++ParkAData.shared90)))))++((((ParkAData.shared91++(ParkAData.shared92++ParkAData.shared93))++((ParkAData.shared94++ParkAData.shared95)++(ParkAData.shared96++ParkAData.shared97)))++(((ParkAData.shared98++ParkAData.shared99)++(ParkAData.shared100++ParkAData.shared101))++((ParkAData.shared102++ParkAData.shared103)++(ParkAData.shared104++ParkAData.shared105))))++((((ParkAData.shared106++ParkAData.shared107)++(ParkAData.shared108++ParkAData.shared109))++((ParkAData.shared110++ParkAData.shared111)++(ParkAData.shared112++ParkAData.shared113)))++(((ParkAData.shared114++ParkAData.shared115)++(ParkAData.shared116++ParkAData.shared117))++((ParkAData.shared118++ParkAData.shared1)++(ParkAData.shared2++ParkAData.shared119)))))))
 exact ((((((((show wires ParkAData.shared104⊆wires ParkAData.shared104 from fun _ h=>h)).trans (C163Touch.append_left ParkAData.shared104 ParkAData.shared105)).trans (C163Touch.append_right (ParkAData.shared102++ParkAData.shared103) (ParkAData.shared104++ParkAData.shared105))).trans (C163Touch.append_right ((ParkAData.shared98++ParkAData.shared99)++(ParkAData.shared100++ParkAData.shared101)) ((ParkAData.shared102++ParkAData.shared103)++(ParkAData.shared104++ParkAData.shared105)))).trans (C163Touch.append_right ((ParkAData.shared91++(ParkAData.shared92++ParkAData.shared93))++((ParkAData.shared94++ParkAData.shared95)++(ParkAData.shared96++ParkAData.shared97))) (((ParkAData.shared98++ParkAData.shared99)++(ParkAData.shared100++ParkAData.shared101))++((ParkAData.shared102++ParkAData.shared103)++(ParkAData.shared104++ParkAData.shared105))))).trans (C163Touch.append_left (((ParkAData.shared91++(ParkAData.shared92++ParkAData.shared93))++((ParkAData.shared94++ParkAData.shared95)++(ParkAData.shared96++ParkAData.shared97)))++(((ParkAData.shared98++ParkAData.shared99)++(ParkAData.shared100++ParkAData.shared101))++((ParkAData.shared102++ParkAData.shared103)++(ParkAData.shared104++ParkAData.shared105)))) ((((ParkAData.shared106++ParkAData.shared107)++(ParkAData.shared108++ParkAData.shared109))++((ParkAData.shared110++ParkAData.shared111)++(ParkAData.shared112++ParkAData.shared113)))++(((ParkAData.shared114++ParkAData.shared115)++(ParkAData.shared116++ParkAData.shared117))++((ParkAData.shared118++ParkAData.shared1)++(ParkAData.shared2++ParkAData.shared119)))))).trans (C163Touch.append_right ((((ParkAData.shared61++(ParkAData.shared62++ParkAData.shared63))++((ParkAData.shared64++ParkAData.shared65)++(ParkAData.shared66++ParkAData.shared67)))++(((ParkAData.shared68++ParkAData.shared69)++(ParkAData.shared70++ParkAData.shared71))++((ParkAData.shared72++ParkAData.shared73)++(ParkAData.shared74++ParkAData.shared75))))++(((ParkAData.shared76++(ParkAData.shared77++ParkAData.shared78))++((ParkAData.shared79++ParkAData.shared80)++(ParkAData.shared81++ParkAData.shared82)))++(((ParkAData.shared83++ParkAData.shared84)++(ParkAData.shared85++ParkAData.shared86))++((ParkAData.shared87++ParkAData.shared88)++(ParkAData.shared89++ParkAData.shared90))))) ((((ParkAData.shared91++(ParkAData.shared92++ParkAData.shared93))++((ParkAData.shared94++ParkAData.shared95)++(ParkAData.shared96++ParkAData.shared97)))++(((ParkAData.shared98++ParkAData.shared99)++(ParkAData.shared100++ParkAData.shared101))++((ParkAData.shared102++ParkAData.shared103)++(ParkAData.shared104++ParkAData.shared105))))++((((ParkAData.shared106++ParkAData.shared107)++(ParkAData.shared108++ParkAData.shared109))++((ParkAData.shared110++ParkAData.shared111)++(ParkAData.shared112++ParkAData.shared113)))++(((ParkAData.shared114++ParkAData.shared115)++(ParkAData.shared116++ParkAData.shared117))++((ParkAData.shared118++ParkAData.shared1)++(ParkAData.shared2++ParkAData.shared119))))))).trans (C163Touch.append_right (((((ParkAData.shared0++(ParkAData.shared1++ParkAData.shared2))++((ParkAData.shared3++ParkAData.shared4)++(ParkAData.shared5++ParkAData.shared6)))++(((ParkAData.shared7++ParkAData.shared8)++(ParkAData.shared9++ParkAData.shared10))++((ParkAData.shared11++ParkAData.shared12)++(ParkAData.shared13++ParkAData.shared14))))++(((ParkAData.shared15++(ParkAData.shared16++ParkAData.shared17))++((ParkAData.shared18++ParkAData.shared19)++(ParkAData.shared20++ParkAData.shared21)))++(((ParkAData.shared22++ParkAData.shared23)++(ParkAData.shared24++ParkAData.shared25))++((ParkAData.shared26++ParkAData.shared27)++(ParkAData.shared28++ParkAData.shared29)))))++((((ParkAData.shared30++(ParkAData.shared31++ParkAData.shared32))++((ParkAData.shared33++ParkAData.shared34)++(ParkAData.shared35++ParkAData.shared36)))++(((ParkAData.shared37++ParkAData.shared38)++(ParkAData.shared39++ParkAData.shared40))++((ParkAData.shared41++ParkAData.shared42)++(ParkAData.shared43++ParkAData.shared44))))++((((ParkAData.shared45++ParkAData.shared46)++(ParkAData.shared47++ParkAData.shared48))++((ParkAData.shared49++ParkAData.shared50)++(ParkAData.shared51++ParkAData.shared52)))++(((ParkAData.shared53++ParkAData.shared54)++(ParkAData.shared55++ParkAData.shared56))++((ParkAData.shared57++ParkAData.shared58)++(ParkAData.shared59++ParkAData.shared60)))))) (((((ParkAData.shared61++(ParkAData.shared62++ParkAData.shared63))++((ParkAData.shared64++ParkAData.shared65)++(ParkAData.shared66++ParkAData.shared67)))++(((ParkAData.shared68++ParkAData.shared69)++(ParkAData.shared70++ParkAData.shared71))++((ParkAData.shared72++ParkAData.shared73)++(ParkAData.shared74++ParkAData.shared75))))++(((ParkAData.shared76++(ParkAData.shared77++ParkAData.shared78))++((ParkAData.shared79++ParkAData.shared80)++(ParkAData.shared81++ParkAData.shared82)))++(((ParkAData.shared83++ParkAData.shared84)++(ParkAData.shared85++ParkAData.shared86))++((ParkAData.shared87++ParkAData.shared88)++(ParkAData.shared89++ParkAData.shared90)))))++((((ParkAData.shared91++(ParkAData.shared92++ParkAData.shared93))++((ParkAData.shared94++ParkAData.shared95)++(ParkAData.shared96++ParkAData.shared97)))++(((ParkAData.shared98++ParkAData.shared99)++(ParkAData.shared100++ParkAData.shared101))++((ParkAData.shared102++ParkAData.shared103)++(ParkAData.shared104++ParkAData.shared105))))++((((ParkAData.shared106++ParkAData.shared107)++(ParkAData.shared108++ParkAData.shared109))++((ParkAData.shared110++ParkAData.shared111)++(ParkAData.shared112++ParkAData.shared113)))++(((ParkAData.shared114++ParkAData.shared115)++(ParkAData.shared116++ParkAData.shared117))++((ParkAData.shared118++ParkAData.shared1)++(ParkAData.shared2++ParkAData.shared119)))))))
def known104:List Wire:=[257]
theorem known104_checked:(known104.all (C163Touch.touched ParkAData.shared104))=true:=by decide +kernel
theorem known104_support:∀u∈known104,u∈wires ParkAData.p0:=by
 intro u hu
 exact shared104_support ((C163Touch.touched_spec _ _).mp (List.all_eq_true.mp known104_checked u hu))

theorem shared81_support:wires ParkAData.shared81⊆wires ParkAData.p0:=by
 change wires ParkAData.shared81⊆wires ((((((ParkAData.shared0++(ParkAData.shared1++ParkAData.shared2))++((ParkAData.shared3++ParkAData.shared4)++(ParkAData.shared5++ParkAData.shared6)))++(((ParkAData.shared7++ParkAData.shared8)++(ParkAData.shared9++ParkAData.shared10))++((ParkAData.shared11++ParkAData.shared12)++(ParkAData.shared13++ParkAData.shared14))))++(((ParkAData.shared15++(ParkAData.shared16++ParkAData.shared17))++((ParkAData.shared18++ParkAData.shared19)++(ParkAData.shared20++ParkAData.shared21)))++(((ParkAData.shared22++ParkAData.shared23)++(ParkAData.shared24++ParkAData.shared25))++((ParkAData.shared26++ParkAData.shared27)++(ParkAData.shared28++ParkAData.shared29)))))++((((ParkAData.shared30++(ParkAData.shared31++ParkAData.shared32))++((ParkAData.shared33++ParkAData.shared34)++(ParkAData.shared35++ParkAData.shared36)))++(((ParkAData.shared37++ParkAData.shared38)++(ParkAData.shared39++ParkAData.shared40))++((ParkAData.shared41++ParkAData.shared42)++(ParkAData.shared43++ParkAData.shared44))))++((((ParkAData.shared45++ParkAData.shared46)++(ParkAData.shared47++ParkAData.shared48))++((ParkAData.shared49++ParkAData.shared50)++(ParkAData.shared51++ParkAData.shared52)))++(((ParkAData.shared53++ParkAData.shared54)++(ParkAData.shared55++ParkAData.shared56))++((ParkAData.shared57++ParkAData.shared58)++(ParkAData.shared59++ParkAData.shared60))))))++(((((ParkAData.shared61++(ParkAData.shared62++ParkAData.shared63))++((ParkAData.shared64++ParkAData.shared65)++(ParkAData.shared66++ParkAData.shared67)))++(((ParkAData.shared68++ParkAData.shared69)++(ParkAData.shared70++ParkAData.shared71))++((ParkAData.shared72++ParkAData.shared73)++(ParkAData.shared74++ParkAData.shared75))))++(((ParkAData.shared76++(ParkAData.shared77++ParkAData.shared78))++((ParkAData.shared79++ParkAData.shared80)++(ParkAData.shared81++ParkAData.shared82)))++(((ParkAData.shared83++ParkAData.shared84)++(ParkAData.shared85++ParkAData.shared86))++((ParkAData.shared87++ParkAData.shared88)++(ParkAData.shared89++ParkAData.shared90)))))++((((ParkAData.shared91++(ParkAData.shared92++ParkAData.shared93))++((ParkAData.shared94++ParkAData.shared95)++(ParkAData.shared96++ParkAData.shared97)))++(((ParkAData.shared98++ParkAData.shared99)++(ParkAData.shared100++ParkAData.shared101))++((ParkAData.shared102++ParkAData.shared103)++(ParkAData.shared104++ParkAData.shared105))))++((((ParkAData.shared106++ParkAData.shared107)++(ParkAData.shared108++ParkAData.shared109))++((ParkAData.shared110++ParkAData.shared111)++(ParkAData.shared112++ParkAData.shared113)))++(((ParkAData.shared114++ParkAData.shared115)++(ParkAData.shared116++ParkAData.shared117))++((ParkAData.shared118++ParkAData.shared1)++(ParkAData.shared2++ParkAData.shared119)))))))
 exact ((((((((show wires ParkAData.shared81⊆wires ParkAData.shared81 from fun _ h=>h)).trans (C163Touch.append_left ParkAData.shared81 ParkAData.shared82)).trans (C163Touch.append_right (ParkAData.shared79++ParkAData.shared80) (ParkAData.shared81++ParkAData.shared82))).trans (C163Touch.append_right (ParkAData.shared76++(ParkAData.shared77++ParkAData.shared78)) ((ParkAData.shared79++ParkAData.shared80)++(ParkAData.shared81++ParkAData.shared82)))).trans (C163Touch.append_left ((ParkAData.shared76++(ParkAData.shared77++ParkAData.shared78))++((ParkAData.shared79++ParkAData.shared80)++(ParkAData.shared81++ParkAData.shared82))) (((ParkAData.shared83++ParkAData.shared84)++(ParkAData.shared85++ParkAData.shared86))++((ParkAData.shared87++ParkAData.shared88)++(ParkAData.shared89++ParkAData.shared90))))).trans (C163Touch.append_right (((ParkAData.shared61++(ParkAData.shared62++ParkAData.shared63))++((ParkAData.shared64++ParkAData.shared65)++(ParkAData.shared66++ParkAData.shared67)))++(((ParkAData.shared68++ParkAData.shared69)++(ParkAData.shared70++ParkAData.shared71))++((ParkAData.shared72++ParkAData.shared73)++(ParkAData.shared74++ParkAData.shared75)))) (((ParkAData.shared76++(ParkAData.shared77++ParkAData.shared78))++((ParkAData.shared79++ParkAData.shared80)++(ParkAData.shared81++ParkAData.shared82)))++(((ParkAData.shared83++ParkAData.shared84)++(ParkAData.shared85++ParkAData.shared86))++((ParkAData.shared87++ParkAData.shared88)++(ParkAData.shared89++ParkAData.shared90)))))).trans (C163Touch.append_left ((((ParkAData.shared61++(ParkAData.shared62++ParkAData.shared63))++((ParkAData.shared64++ParkAData.shared65)++(ParkAData.shared66++ParkAData.shared67)))++(((ParkAData.shared68++ParkAData.shared69)++(ParkAData.shared70++ParkAData.shared71))++((ParkAData.shared72++ParkAData.shared73)++(ParkAData.shared74++ParkAData.shared75))))++(((ParkAData.shared76++(ParkAData.shared77++ParkAData.shared78))++((ParkAData.shared79++ParkAData.shared80)++(ParkAData.shared81++ParkAData.shared82)))++(((ParkAData.shared83++ParkAData.shared84)++(ParkAData.shared85++ParkAData.shared86))++((ParkAData.shared87++ParkAData.shared88)++(ParkAData.shared89++ParkAData.shared90))))) ((((ParkAData.shared91++(ParkAData.shared92++ParkAData.shared93))++((ParkAData.shared94++ParkAData.shared95)++(ParkAData.shared96++ParkAData.shared97)))++(((ParkAData.shared98++ParkAData.shared99)++(ParkAData.shared100++ParkAData.shared101))++((ParkAData.shared102++ParkAData.shared103)++(ParkAData.shared104++ParkAData.shared105))))++((((ParkAData.shared106++ParkAData.shared107)++(ParkAData.shared108++ParkAData.shared109))++((ParkAData.shared110++ParkAData.shared111)++(ParkAData.shared112++ParkAData.shared113)))++(((ParkAData.shared114++ParkAData.shared115)++(ParkAData.shared116++ParkAData.shared117))++((ParkAData.shared118++ParkAData.shared1)++(ParkAData.shared2++ParkAData.shared119))))))).trans (C163Touch.append_right (((((ParkAData.shared0++(ParkAData.shared1++ParkAData.shared2))++((ParkAData.shared3++ParkAData.shared4)++(ParkAData.shared5++ParkAData.shared6)))++(((ParkAData.shared7++ParkAData.shared8)++(ParkAData.shared9++ParkAData.shared10))++((ParkAData.shared11++ParkAData.shared12)++(ParkAData.shared13++ParkAData.shared14))))++(((ParkAData.shared15++(ParkAData.shared16++ParkAData.shared17))++((ParkAData.shared18++ParkAData.shared19)++(ParkAData.shared20++ParkAData.shared21)))++(((ParkAData.shared22++ParkAData.shared23)++(ParkAData.shared24++ParkAData.shared25))++((ParkAData.shared26++ParkAData.shared27)++(ParkAData.shared28++ParkAData.shared29)))))++((((ParkAData.shared30++(ParkAData.shared31++ParkAData.shared32))++((ParkAData.shared33++ParkAData.shared34)++(ParkAData.shared35++ParkAData.shared36)))++(((ParkAData.shared37++ParkAData.shared38)++(ParkAData.shared39++ParkAData.shared40))++((ParkAData.shared41++ParkAData.shared42)++(ParkAData.shared43++ParkAData.shared44))))++((((ParkAData.shared45++ParkAData.shared46)++(ParkAData.shared47++ParkAData.shared48))++((ParkAData.shared49++ParkAData.shared50)++(ParkAData.shared51++ParkAData.shared52)))++(((ParkAData.shared53++ParkAData.shared54)++(ParkAData.shared55++ParkAData.shared56))++((ParkAData.shared57++ParkAData.shared58)++(ParkAData.shared59++ParkAData.shared60)))))) (((((ParkAData.shared61++(ParkAData.shared62++ParkAData.shared63))++((ParkAData.shared64++ParkAData.shared65)++(ParkAData.shared66++ParkAData.shared67)))++(((ParkAData.shared68++ParkAData.shared69)++(ParkAData.shared70++ParkAData.shared71))++((ParkAData.shared72++ParkAData.shared73)++(ParkAData.shared74++ParkAData.shared75))))++(((ParkAData.shared76++(ParkAData.shared77++ParkAData.shared78))++((ParkAData.shared79++ParkAData.shared80)++(ParkAData.shared81++ParkAData.shared82)))++(((ParkAData.shared83++ParkAData.shared84)++(ParkAData.shared85++ParkAData.shared86))++((ParkAData.shared87++ParkAData.shared88)++(ParkAData.shared89++ParkAData.shared90)))))++((((ParkAData.shared91++(ParkAData.shared92++ParkAData.shared93))++((ParkAData.shared94++ParkAData.shared95)++(ParkAData.shared96++ParkAData.shared97)))++(((ParkAData.shared98++ParkAData.shared99)++(ParkAData.shared100++ParkAData.shared101))++((ParkAData.shared102++ParkAData.shared103)++(ParkAData.shared104++ParkAData.shared105))))++((((ParkAData.shared106++ParkAData.shared107)++(ParkAData.shared108++ParkAData.shared109))++((ParkAData.shared110++ParkAData.shared111)++(ParkAData.shared112++ParkAData.shared113)))++(((ParkAData.shared114++ParkAData.shared115)++(ParkAData.shared116++ParkAData.shared117))++((ParkAData.shared118++ParkAData.shared1)++(ParkAData.shared2++ParkAData.shared119)))))))
def known81:List Wire:=[4486, 4487]
theorem known81_checked:(known81.all (C163Touch.touched ParkAData.shared81))=true:=by decide +kernel
theorem known81_support:∀u∈known81,u∈wires ParkAData.p0:=by
 intro u hu
 exact shared81_support ((C163Touch.touched_spec _ _).mp (List.all_eq_true.mp known81_checked u hu))

theorem shared79_support:wires ParkAData.shared79⊆wires ParkAData.p0:=by
 change wires ParkAData.shared79⊆wires ((((((ParkAData.shared0++(ParkAData.shared1++ParkAData.shared2))++((ParkAData.shared3++ParkAData.shared4)++(ParkAData.shared5++ParkAData.shared6)))++(((ParkAData.shared7++ParkAData.shared8)++(ParkAData.shared9++ParkAData.shared10))++((ParkAData.shared11++ParkAData.shared12)++(ParkAData.shared13++ParkAData.shared14))))++(((ParkAData.shared15++(ParkAData.shared16++ParkAData.shared17))++((ParkAData.shared18++ParkAData.shared19)++(ParkAData.shared20++ParkAData.shared21)))++(((ParkAData.shared22++ParkAData.shared23)++(ParkAData.shared24++ParkAData.shared25))++((ParkAData.shared26++ParkAData.shared27)++(ParkAData.shared28++ParkAData.shared29)))))++((((ParkAData.shared30++(ParkAData.shared31++ParkAData.shared32))++((ParkAData.shared33++ParkAData.shared34)++(ParkAData.shared35++ParkAData.shared36)))++(((ParkAData.shared37++ParkAData.shared38)++(ParkAData.shared39++ParkAData.shared40))++((ParkAData.shared41++ParkAData.shared42)++(ParkAData.shared43++ParkAData.shared44))))++((((ParkAData.shared45++ParkAData.shared46)++(ParkAData.shared47++ParkAData.shared48))++((ParkAData.shared49++ParkAData.shared50)++(ParkAData.shared51++ParkAData.shared52)))++(((ParkAData.shared53++ParkAData.shared54)++(ParkAData.shared55++ParkAData.shared56))++((ParkAData.shared57++ParkAData.shared58)++(ParkAData.shared59++ParkAData.shared60))))))++(((((ParkAData.shared61++(ParkAData.shared62++ParkAData.shared63))++((ParkAData.shared64++ParkAData.shared65)++(ParkAData.shared66++ParkAData.shared67)))++(((ParkAData.shared68++ParkAData.shared69)++(ParkAData.shared70++ParkAData.shared71))++((ParkAData.shared72++ParkAData.shared73)++(ParkAData.shared74++ParkAData.shared75))))++(((ParkAData.shared76++(ParkAData.shared77++ParkAData.shared78))++((ParkAData.shared79++ParkAData.shared80)++(ParkAData.shared81++ParkAData.shared82)))++(((ParkAData.shared83++ParkAData.shared84)++(ParkAData.shared85++ParkAData.shared86))++((ParkAData.shared87++ParkAData.shared88)++(ParkAData.shared89++ParkAData.shared90)))))++((((ParkAData.shared91++(ParkAData.shared92++ParkAData.shared93))++((ParkAData.shared94++ParkAData.shared95)++(ParkAData.shared96++ParkAData.shared97)))++(((ParkAData.shared98++ParkAData.shared99)++(ParkAData.shared100++ParkAData.shared101))++((ParkAData.shared102++ParkAData.shared103)++(ParkAData.shared104++ParkAData.shared105))))++((((ParkAData.shared106++ParkAData.shared107)++(ParkAData.shared108++ParkAData.shared109))++((ParkAData.shared110++ParkAData.shared111)++(ParkAData.shared112++ParkAData.shared113)))++(((ParkAData.shared114++ParkAData.shared115)++(ParkAData.shared116++ParkAData.shared117))++((ParkAData.shared118++ParkAData.shared1)++(ParkAData.shared2++ParkAData.shared119)))))))
 exact ((((((((show wires ParkAData.shared79⊆wires ParkAData.shared79 from fun _ h=>h)).trans (C163Touch.append_left ParkAData.shared79 ParkAData.shared80)).trans (C163Touch.append_left (ParkAData.shared79++ParkAData.shared80) (ParkAData.shared81++ParkAData.shared82))).trans (C163Touch.append_right (ParkAData.shared76++(ParkAData.shared77++ParkAData.shared78)) ((ParkAData.shared79++ParkAData.shared80)++(ParkAData.shared81++ParkAData.shared82)))).trans (C163Touch.append_left ((ParkAData.shared76++(ParkAData.shared77++ParkAData.shared78))++((ParkAData.shared79++ParkAData.shared80)++(ParkAData.shared81++ParkAData.shared82))) (((ParkAData.shared83++ParkAData.shared84)++(ParkAData.shared85++ParkAData.shared86))++((ParkAData.shared87++ParkAData.shared88)++(ParkAData.shared89++ParkAData.shared90))))).trans (C163Touch.append_right (((ParkAData.shared61++(ParkAData.shared62++ParkAData.shared63))++((ParkAData.shared64++ParkAData.shared65)++(ParkAData.shared66++ParkAData.shared67)))++(((ParkAData.shared68++ParkAData.shared69)++(ParkAData.shared70++ParkAData.shared71))++((ParkAData.shared72++ParkAData.shared73)++(ParkAData.shared74++ParkAData.shared75)))) (((ParkAData.shared76++(ParkAData.shared77++ParkAData.shared78))++((ParkAData.shared79++ParkAData.shared80)++(ParkAData.shared81++ParkAData.shared82)))++(((ParkAData.shared83++ParkAData.shared84)++(ParkAData.shared85++ParkAData.shared86))++((ParkAData.shared87++ParkAData.shared88)++(ParkAData.shared89++ParkAData.shared90)))))).trans (C163Touch.append_left ((((ParkAData.shared61++(ParkAData.shared62++ParkAData.shared63))++((ParkAData.shared64++ParkAData.shared65)++(ParkAData.shared66++ParkAData.shared67)))++(((ParkAData.shared68++ParkAData.shared69)++(ParkAData.shared70++ParkAData.shared71))++((ParkAData.shared72++ParkAData.shared73)++(ParkAData.shared74++ParkAData.shared75))))++(((ParkAData.shared76++(ParkAData.shared77++ParkAData.shared78))++((ParkAData.shared79++ParkAData.shared80)++(ParkAData.shared81++ParkAData.shared82)))++(((ParkAData.shared83++ParkAData.shared84)++(ParkAData.shared85++ParkAData.shared86))++((ParkAData.shared87++ParkAData.shared88)++(ParkAData.shared89++ParkAData.shared90))))) ((((ParkAData.shared91++(ParkAData.shared92++ParkAData.shared93))++((ParkAData.shared94++ParkAData.shared95)++(ParkAData.shared96++ParkAData.shared97)))++(((ParkAData.shared98++ParkAData.shared99)++(ParkAData.shared100++ParkAData.shared101))++((ParkAData.shared102++ParkAData.shared103)++(ParkAData.shared104++ParkAData.shared105))))++((((ParkAData.shared106++ParkAData.shared107)++(ParkAData.shared108++ParkAData.shared109))++((ParkAData.shared110++ParkAData.shared111)++(ParkAData.shared112++ParkAData.shared113)))++(((ParkAData.shared114++ParkAData.shared115)++(ParkAData.shared116++ParkAData.shared117))++((ParkAData.shared118++ParkAData.shared1)++(ParkAData.shared2++ParkAData.shared119))))))).trans (C163Touch.append_right (((((ParkAData.shared0++(ParkAData.shared1++ParkAData.shared2))++((ParkAData.shared3++ParkAData.shared4)++(ParkAData.shared5++ParkAData.shared6)))++(((ParkAData.shared7++ParkAData.shared8)++(ParkAData.shared9++ParkAData.shared10))++((ParkAData.shared11++ParkAData.shared12)++(ParkAData.shared13++ParkAData.shared14))))++(((ParkAData.shared15++(ParkAData.shared16++ParkAData.shared17))++((ParkAData.shared18++ParkAData.shared19)++(ParkAData.shared20++ParkAData.shared21)))++(((ParkAData.shared22++ParkAData.shared23)++(ParkAData.shared24++ParkAData.shared25))++((ParkAData.shared26++ParkAData.shared27)++(ParkAData.shared28++ParkAData.shared29)))))++((((ParkAData.shared30++(ParkAData.shared31++ParkAData.shared32))++((ParkAData.shared33++ParkAData.shared34)++(ParkAData.shared35++ParkAData.shared36)))++(((ParkAData.shared37++ParkAData.shared38)++(ParkAData.shared39++ParkAData.shared40))++((ParkAData.shared41++ParkAData.shared42)++(ParkAData.shared43++ParkAData.shared44))))++((((ParkAData.shared45++ParkAData.shared46)++(ParkAData.shared47++ParkAData.shared48))++((ParkAData.shared49++ParkAData.shared50)++(ParkAData.shared51++ParkAData.shared52)))++(((ParkAData.shared53++ParkAData.shared54)++(ParkAData.shared55++ParkAData.shared56))++((ParkAData.shared57++ParkAData.shared58)++(ParkAData.shared59++ParkAData.shared60)))))) (((((ParkAData.shared61++(ParkAData.shared62++ParkAData.shared63))++((ParkAData.shared64++ParkAData.shared65)++(ParkAData.shared66++ParkAData.shared67)))++(((ParkAData.shared68++ParkAData.shared69)++(ParkAData.shared70++ParkAData.shared71))++((ParkAData.shared72++ParkAData.shared73)++(ParkAData.shared74++ParkAData.shared75))))++(((ParkAData.shared76++(ParkAData.shared77++ParkAData.shared78))++((ParkAData.shared79++ParkAData.shared80)++(ParkAData.shared81++ParkAData.shared82)))++(((ParkAData.shared83++ParkAData.shared84)++(ParkAData.shared85++ParkAData.shared86))++((ParkAData.shared87++ParkAData.shared88)++(ParkAData.shared89++ParkAData.shared90)))))++((((ParkAData.shared91++(ParkAData.shared92++ParkAData.shared93))++((ParkAData.shared94++ParkAData.shared95)++(ParkAData.shared96++ParkAData.shared97)))++(((ParkAData.shared98++ParkAData.shared99)++(ParkAData.shared100++ParkAData.shared101))++((ParkAData.shared102++ParkAData.shared103)++(ParkAData.shared104++ParkAData.shared105))))++((((ParkAData.shared106++ParkAData.shared107)++(ParkAData.shared108++ParkAData.shared109))++((ParkAData.shared110++ParkAData.shared111)++(ParkAData.shared112++ParkAData.shared113)))++(((ParkAData.shared114++ParkAData.shared115)++(ParkAData.shared116++ParkAData.shared117))++((ParkAData.shared118++ParkAData.shared1)++(ParkAData.shared2++ParkAData.shared119)))))))
def known79:List Wire:=[4495, 4496, 4497, 4498, 4499, 4500, 4764, 4765, 4766, 4767, 4768, 4769, 4770, 4771, 4790, 4791, 4792, 4793, 4794, 4795, 4796, 4797, 4798]
theorem known79_checked:(known79.all (C163Touch.touched ParkAData.shared79))=true:=by decide +kernel
theorem known79_support:∀u∈known79,u∈wires ParkAData.p0:=by
 intro u hu
 exact shared79_support ((C163Touch.touched_spec _ _).mp (List.all_eq_true.mp known79_checked u hu))

theorem shared36_support:wires ParkAData.shared36⊆wires ParkAData.p0:=by
 change wires ParkAData.shared36⊆wires ((((((ParkAData.shared0++(ParkAData.shared1++ParkAData.shared2))++((ParkAData.shared3++ParkAData.shared4)++(ParkAData.shared5++ParkAData.shared6)))++(((ParkAData.shared7++ParkAData.shared8)++(ParkAData.shared9++ParkAData.shared10))++((ParkAData.shared11++ParkAData.shared12)++(ParkAData.shared13++ParkAData.shared14))))++(((ParkAData.shared15++(ParkAData.shared16++ParkAData.shared17))++((ParkAData.shared18++ParkAData.shared19)++(ParkAData.shared20++ParkAData.shared21)))++(((ParkAData.shared22++ParkAData.shared23)++(ParkAData.shared24++ParkAData.shared25))++((ParkAData.shared26++ParkAData.shared27)++(ParkAData.shared28++ParkAData.shared29)))))++((((ParkAData.shared30++(ParkAData.shared31++ParkAData.shared32))++((ParkAData.shared33++ParkAData.shared34)++(ParkAData.shared35++ParkAData.shared36)))++(((ParkAData.shared37++ParkAData.shared38)++(ParkAData.shared39++ParkAData.shared40))++((ParkAData.shared41++ParkAData.shared42)++(ParkAData.shared43++ParkAData.shared44))))++((((ParkAData.shared45++ParkAData.shared46)++(ParkAData.shared47++ParkAData.shared48))++((ParkAData.shared49++ParkAData.shared50)++(ParkAData.shared51++ParkAData.shared52)))++(((ParkAData.shared53++ParkAData.shared54)++(ParkAData.shared55++ParkAData.shared56))++((ParkAData.shared57++ParkAData.shared58)++(ParkAData.shared59++ParkAData.shared60))))))++(((((ParkAData.shared61++(ParkAData.shared62++ParkAData.shared63))++((ParkAData.shared64++ParkAData.shared65)++(ParkAData.shared66++ParkAData.shared67)))++(((ParkAData.shared68++ParkAData.shared69)++(ParkAData.shared70++ParkAData.shared71))++((ParkAData.shared72++ParkAData.shared73)++(ParkAData.shared74++ParkAData.shared75))))++(((ParkAData.shared76++(ParkAData.shared77++ParkAData.shared78))++((ParkAData.shared79++ParkAData.shared80)++(ParkAData.shared81++ParkAData.shared82)))++(((ParkAData.shared83++ParkAData.shared84)++(ParkAData.shared85++ParkAData.shared86))++((ParkAData.shared87++ParkAData.shared88)++(ParkAData.shared89++ParkAData.shared90)))))++((((ParkAData.shared91++(ParkAData.shared92++ParkAData.shared93))++((ParkAData.shared94++ParkAData.shared95)++(ParkAData.shared96++ParkAData.shared97)))++(((ParkAData.shared98++ParkAData.shared99)++(ParkAData.shared100++ParkAData.shared101))++((ParkAData.shared102++ParkAData.shared103)++(ParkAData.shared104++ParkAData.shared105))))++((((ParkAData.shared106++ParkAData.shared107)++(ParkAData.shared108++ParkAData.shared109))++((ParkAData.shared110++ParkAData.shared111)++(ParkAData.shared112++ParkAData.shared113)))++(((ParkAData.shared114++ParkAData.shared115)++(ParkAData.shared116++ParkAData.shared117))++((ParkAData.shared118++ParkAData.shared1)++(ParkAData.shared2++ParkAData.shared119)))))))
 exact ((((((((show wires ParkAData.shared36⊆wires ParkAData.shared36 from fun _ h=>h)).trans (C163Touch.append_right ParkAData.shared35 ParkAData.shared36)).trans (C163Touch.append_right (ParkAData.shared33++ParkAData.shared34) (ParkAData.shared35++ParkAData.shared36))).trans (C163Touch.append_right (ParkAData.shared30++(ParkAData.shared31++ParkAData.shared32)) ((ParkAData.shared33++ParkAData.shared34)++(ParkAData.shared35++ParkAData.shared36)))).trans (C163Touch.append_left ((ParkAData.shared30++(ParkAData.shared31++ParkAData.shared32))++((ParkAData.shared33++ParkAData.shared34)++(ParkAData.shared35++ParkAData.shared36))) (((ParkAData.shared37++ParkAData.shared38)++(ParkAData.shared39++ParkAData.shared40))++((ParkAData.shared41++ParkAData.shared42)++(ParkAData.shared43++ParkAData.shared44))))).trans (C163Touch.append_left (((ParkAData.shared30++(ParkAData.shared31++ParkAData.shared32))++((ParkAData.shared33++ParkAData.shared34)++(ParkAData.shared35++ParkAData.shared36)))++(((ParkAData.shared37++ParkAData.shared38)++(ParkAData.shared39++ParkAData.shared40))++((ParkAData.shared41++ParkAData.shared42)++(ParkAData.shared43++ParkAData.shared44)))) ((((ParkAData.shared45++ParkAData.shared46)++(ParkAData.shared47++ParkAData.shared48))++((ParkAData.shared49++ParkAData.shared50)++(ParkAData.shared51++ParkAData.shared52)))++(((ParkAData.shared53++ParkAData.shared54)++(ParkAData.shared55++ParkAData.shared56))++((ParkAData.shared57++ParkAData.shared58)++(ParkAData.shared59++ParkAData.shared60)))))).trans (C163Touch.append_right ((((ParkAData.shared0++(ParkAData.shared1++ParkAData.shared2))++((ParkAData.shared3++ParkAData.shared4)++(ParkAData.shared5++ParkAData.shared6)))++(((ParkAData.shared7++ParkAData.shared8)++(ParkAData.shared9++ParkAData.shared10))++((ParkAData.shared11++ParkAData.shared12)++(ParkAData.shared13++ParkAData.shared14))))++(((ParkAData.shared15++(ParkAData.shared16++ParkAData.shared17))++((ParkAData.shared18++ParkAData.shared19)++(ParkAData.shared20++ParkAData.shared21)))++(((ParkAData.shared22++ParkAData.shared23)++(ParkAData.shared24++ParkAData.shared25))++((ParkAData.shared26++ParkAData.shared27)++(ParkAData.shared28++ParkAData.shared29))))) ((((ParkAData.shared30++(ParkAData.shared31++ParkAData.shared32))++((ParkAData.shared33++ParkAData.shared34)++(ParkAData.shared35++ParkAData.shared36)))++(((ParkAData.shared37++ParkAData.shared38)++(ParkAData.shared39++ParkAData.shared40))++((ParkAData.shared41++ParkAData.shared42)++(ParkAData.shared43++ParkAData.shared44))))++((((ParkAData.shared45++ParkAData.shared46)++(ParkAData.shared47++ParkAData.shared48))++((ParkAData.shared49++ParkAData.shared50)++(ParkAData.shared51++ParkAData.shared52)))++(((ParkAData.shared53++ParkAData.shared54)++(ParkAData.shared55++ParkAData.shared56))++((ParkAData.shared57++ParkAData.shared58)++(ParkAData.shared59++ParkAData.shared60))))))).trans (C163Touch.append_left (((((ParkAData.shared0++(ParkAData.shared1++ParkAData.shared2))++((ParkAData.shared3++ParkAData.shared4)++(ParkAData.shared5++ParkAData.shared6)))++(((ParkAData.shared7++ParkAData.shared8)++(ParkAData.shared9++ParkAData.shared10))++((ParkAData.shared11++ParkAData.shared12)++(ParkAData.shared13++ParkAData.shared14))))++(((ParkAData.shared15++(ParkAData.shared16++ParkAData.shared17))++((ParkAData.shared18++ParkAData.shared19)++(ParkAData.shared20++ParkAData.shared21)))++(((ParkAData.shared22++ParkAData.shared23)++(ParkAData.shared24++ParkAData.shared25))++((ParkAData.shared26++ParkAData.shared27)++(ParkAData.shared28++ParkAData.shared29)))))++((((ParkAData.shared30++(ParkAData.shared31++ParkAData.shared32))++((ParkAData.shared33++ParkAData.shared34)++(ParkAData.shared35++ParkAData.shared36)))++(((ParkAData.shared37++ParkAData.shared38)++(ParkAData.shared39++ParkAData.shared40))++((ParkAData.shared41++ParkAData.shared42)++(ParkAData.shared43++ParkAData.shared44))))++((((ParkAData.shared45++ParkAData.shared46)++(ParkAData.shared47++ParkAData.shared48))++((ParkAData.shared49++ParkAData.shared50)++(ParkAData.shared51++ParkAData.shared52)))++(((ParkAData.shared53++ParkAData.shared54)++(ParkAData.shared55++ParkAData.shared56))++((ParkAData.shared57++ParkAData.shared58)++(ParkAData.shared59++ParkAData.shared60)))))) (((((ParkAData.shared61++(ParkAData.shared62++ParkAData.shared63))++((ParkAData.shared64++ParkAData.shared65)++(ParkAData.shared66++ParkAData.shared67)))++(((ParkAData.shared68++ParkAData.shared69)++(ParkAData.shared70++ParkAData.shared71))++((ParkAData.shared72++ParkAData.shared73)++(ParkAData.shared74++ParkAData.shared75))))++(((ParkAData.shared76++(ParkAData.shared77++ParkAData.shared78))++((ParkAData.shared79++ParkAData.shared80)++(ParkAData.shared81++ParkAData.shared82)))++(((ParkAData.shared83++ParkAData.shared84)++(ParkAData.shared85++ParkAData.shared86))++((ParkAData.shared87++ParkAData.shared88)++(ParkAData.shared89++ParkAData.shared90)))))++((((ParkAData.shared91++(ParkAData.shared92++ParkAData.shared93))++((ParkAData.shared94++ParkAData.shared95)++(ParkAData.shared96++ParkAData.shared97)))++(((ParkAData.shared98++ParkAData.shared99)++(ParkAData.shared100++ParkAData.shared101))++((ParkAData.shared102++ParkAData.shared103)++(ParkAData.shared104++ParkAData.shared105))))++((((ParkAData.shared106++ParkAData.shared107)++(ParkAData.shared108++ParkAData.shared109))++((ParkAData.shared110++ParkAData.shared111)++(ParkAData.shared112++ParkAData.shared113)))++(((ParkAData.shared114++ParkAData.shared115)++(ParkAData.shared116++ParkAData.shared117))++((ParkAData.shared118++ParkAData.shared1)++(ParkAData.shared2++ParkAData.shared119)))))))
def known36:List Wire:=[4834, 4835]
theorem known36_checked:(known36.all (C163Touch.touched ParkAData.shared36))=true:=by decide +kernel
theorem known36_support:∀u∈known36,u∈wires ParkAData.p0:=by
 intro u hu
 exact shared36_support ((C163Touch.touched_spec _ _).mp (List.all_eq_true.mp known36_checked u hu))

theorem shared15_support:wires ParkAData.shared15⊆wires ParkAData.p0:=by
 change wires ParkAData.shared15⊆wires ((((((ParkAData.shared0++(ParkAData.shared1++ParkAData.shared2))++((ParkAData.shared3++ParkAData.shared4)++(ParkAData.shared5++ParkAData.shared6)))++(((ParkAData.shared7++ParkAData.shared8)++(ParkAData.shared9++ParkAData.shared10))++((ParkAData.shared11++ParkAData.shared12)++(ParkAData.shared13++ParkAData.shared14))))++(((ParkAData.shared15++(ParkAData.shared16++ParkAData.shared17))++((ParkAData.shared18++ParkAData.shared19)++(ParkAData.shared20++ParkAData.shared21)))++(((ParkAData.shared22++ParkAData.shared23)++(ParkAData.shared24++ParkAData.shared25))++((ParkAData.shared26++ParkAData.shared27)++(ParkAData.shared28++ParkAData.shared29)))))++((((ParkAData.shared30++(ParkAData.shared31++ParkAData.shared32))++((ParkAData.shared33++ParkAData.shared34)++(ParkAData.shared35++ParkAData.shared36)))++(((ParkAData.shared37++ParkAData.shared38)++(ParkAData.shared39++ParkAData.shared40))++((ParkAData.shared41++ParkAData.shared42)++(ParkAData.shared43++ParkAData.shared44))))++((((ParkAData.shared45++ParkAData.shared46)++(ParkAData.shared47++ParkAData.shared48))++((ParkAData.shared49++ParkAData.shared50)++(ParkAData.shared51++ParkAData.shared52)))++(((ParkAData.shared53++ParkAData.shared54)++(ParkAData.shared55++ParkAData.shared56))++((ParkAData.shared57++ParkAData.shared58)++(ParkAData.shared59++ParkAData.shared60))))))++(((((ParkAData.shared61++(ParkAData.shared62++ParkAData.shared63))++((ParkAData.shared64++ParkAData.shared65)++(ParkAData.shared66++ParkAData.shared67)))++(((ParkAData.shared68++ParkAData.shared69)++(ParkAData.shared70++ParkAData.shared71))++((ParkAData.shared72++ParkAData.shared73)++(ParkAData.shared74++ParkAData.shared75))))++(((ParkAData.shared76++(ParkAData.shared77++ParkAData.shared78))++((ParkAData.shared79++ParkAData.shared80)++(ParkAData.shared81++ParkAData.shared82)))++(((ParkAData.shared83++ParkAData.shared84)++(ParkAData.shared85++ParkAData.shared86))++((ParkAData.shared87++ParkAData.shared88)++(ParkAData.shared89++ParkAData.shared90)))))++((((ParkAData.shared91++(ParkAData.shared92++ParkAData.shared93))++((ParkAData.shared94++ParkAData.shared95)++(ParkAData.shared96++ParkAData.shared97)))++(((ParkAData.shared98++ParkAData.shared99)++(ParkAData.shared100++ParkAData.shared101))++((ParkAData.shared102++ParkAData.shared103)++(ParkAData.shared104++ParkAData.shared105))))++((((ParkAData.shared106++ParkAData.shared107)++(ParkAData.shared108++ParkAData.shared109))++((ParkAData.shared110++ParkAData.shared111)++(ParkAData.shared112++ParkAData.shared113)))++(((ParkAData.shared114++ParkAData.shared115)++(ParkAData.shared116++ParkAData.shared117))++((ParkAData.shared118++ParkAData.shared1)++(ParkAData.shared2++ParkAData.shared119)))))))
 exact (((((((show wires ParkAData.shared15⊆wires ParkAData.shared15 from fun _ h=>h)).trans (C163Touch.append_left ParkAData.shared15 (ParkAData.shared16++ParkAData.shared17))).trans (C163Touch.append_left (ParkAData.shared15++(ParkAData.shared16++ParkAData.shared17)) ((ParkAData.shared18++ParkAData.shared19)++(ParkAData.shared20++ParkAData.shared21)))).trans (C163Touch.append_left ((ParkAData.shared15++(ParkAData.shared16++ParkAData.shared17))++((ParkAData.shared18++ParkAData.shared19)++(ParkAData.shared20++ParkAData.shared21))) (((ParkAData.shared22++ParkAData.shared23)++(ParkAData.shared24++ParkAData.shared25))++((ParkAData.shared26++ParkAData.shared27)++(ParkAData.shared28++ParkAData.shared29))))).trans (C163Touch.append_right (((ParkAData.shared0++(ParkAData.shared1++ParkAData.shared2))++((ParkAData.shared3++ParkAData.shared4)++(ParkAData.shared5++ParkAData.shared6)))++(((ParkAData.shared7++ParkAData.shared8)++(ParkAData.shared9++ParkAData.shared10))++((ParkAData.shared11++ParkAData.shared12)++(ParkAData.shared13++ParkAData.shared14)))) (((ParkAData.shared15++(ParkAData.shared16++ParkAData.shared17))++((ParkAData.shared18++ParkAData.shared19)++(ParkAData.shared20++ParkAData.shared21)))++(((ParkAData.shared22++ParkAData.shared23)++(ParkAData.shared24++ParkAData.shared25))++((ParkAData.shared26++ParkAData.shared27)++(ParkAData.shared28++ParkAData.shared29)))))).trans (C163Touch.append_left ((((ParkAData.shared0++(ParkAData.shared1++ParkAData.shared2))++((ParkAData.shared3++ParkAData.shared4)++(ParkAData.shared5++ParkAData.shared6)))++(((ParkAData.shared7++ParkAData.shared8)++(ParkAData.shared9++ParkAData.shared10))++((ParkAData.shared11++ParkAData.shared12)++(ParkAData.shared13++ParkAData.shared14))))++(((ParkAData.shared15++(ParkAData.shared16++ParkAData.shared17))++((ParkAData.shared18++ParkAData.shared19)++(ParkAData.shared20++ParkAData.shared21)))++(((ParkAData.shared22++ParkAData.shared23)++(ParkAData.shared24++ParkAData.shared25))++((ParkAData.shared26++ParkAData.shared27)++(ParkAData.shared28++ParkAData.shared29))))) ((((ParkAData.shared30++(ParkAData.shared31++ParkAData.shared32))++((ParkAData.shared33++ParkAData.shared34)++(ParkAData.shared35++ParkAData.shared36)))++(((ParkAData.shared37++ParkAData.shared38)++(ParkAData.shared39++ParkAData.shared40))++((ParkAData.shared41++ParkAData.shared42)++(ParkAData.shared43++ParkAData.shared44))))++((((ParkAData.shared45++ParkAData.shared46)++(ParkAData.shared47++ParkAData.shared48))++((ParkAData.shared49++ParkAData.shared50)++(ParkAData.shared51++ParkAData.shared52)))++(((ParkAData.shared53++ParkAData.shared54)++(ParkAData.shared55++ParkAData.shared56))++((ParkAData.shared57++ParkAData.shared58)++(ParkAData.shared59++ParkAData.shared60))))))).trans (C163Touch.append_left (((((ParkAData.shared0++(ParkAData.shared1++ParkAData.shared2))++((ParkAData.shared3++ParkAData.shared4)++(ParkAData.shared5++ParkAData.shared6)))++(((ParkAData.shared7++ParkAData.shared8)++(ParkAData.shared9++ParkAData.shared10))++((ParkAData.shared11++ParkAData.shared12)++(ParkAData.shared13++ParkAData.shared14))))++(((ParkAData.shared15++(ParkAData.shared16++ParkAData.shared17))++((ParkAData.shared18++ParkAData.shared19)++(ParkAData.shared20++ParkAData.shared21)))++(((ParkAData.shared22++ParkAData.shared23)++(ParkAData.shared24++ParkAData.shared25))++((ParkAData.shared26++ParkAData.shared27)++(ParkAData.shared28++ParkAData.shared29)))))++((((ParkAData.shared30++(ParkAData.shared31++ParkAData.shared32))++((ParkAData.shared33++ParkAData.shared34)++(ParkAData.shared35++ParkAData.shared36)))++(((ParkAData.shared37++ParkAData.shared38)++(ParkAData.shared39++ParkAData.shared40))++((ParkAData.shared41++ParkAData.shared42)++(ParkAData.shared43++ParkAData.shared44))))++((((ParkAData.shared45++ParkAData.shared46)++(ParkAData.shared47++ParkAData.shared48))++((ParkAData.shared49++ParkAData.shared50)++(ParkAData.shared51++ParkAData.shared52)))++(((ParkAData.shared53++ParkAData.shared54)++(ParkAData.shared55++ParkAData.shared56))++((ParkAData.shared57++ParkAData.shared58)++(ParkAData.shared59++ParkAData.shared60)))))) (((((ParkAData.shared61++(ParkAData.shared62++ParkAData.shared63))++((ParkAData.shared64++ParkAData.shared65)++(ParkAData.shared66++ParkAData.shared67)))++(((ParkAData.shared68++ParkAData.shared69)++(ParkAData.shared70++ParkAData.shared71))++((ParkAData.shared72++ParkAData.shared73)++(ParkAData.shared74++ParkAData.shared75))))++(((ParkAData.shared76++(ParkAData.shared77++ParkAData.shared78))++((ParkAData.shared79++ParkAData.shared80)++(ParkAData.shared81++ParkAData.shared82)))++(((ParkAData.shared83++ParkAData.shared84)++(ParkAData.shared85++ParkAData.shared86))++((ParkAData.shared87++ParkAData.shared88)++(ParkAData.shared89++ParkAData.shared90)))))++((((ParkAData.shared91++(ParkAData.shared92++ParkAData.shared93))++((ParkAData.shared94++ParkAData.shared95)++(ParkAData.shared96++ParkAData.shared97)))++(((ParkAData.shared98++ParkAData.shared99)++(ParkAData.shared100++ParkAData.shared101))++((ParkAData.shared102++ParkAData.shared103)++(ParkAData.shared104++ParkAData.shared105))))++((((ParkAData.shared106++ParkAData.shared107)++(ParkAData.shared108++ParkAData.shared109))++((ParkAData.shared110++ParkAData.shared111)++(ParkAData.shared112++ParkAData.shared113)))++(((ParkAData.shared114++ParkAData.shared115)++(ParkAData.shared116++ParkAData.shared117))++((ParkAData.shared118++ParkAData.shared1)++(ParkAData.shared2++ParkAData.shared119)))))))
def known15:List Wire:=[4433, 4434]
theorem known15_checked:(known15.all (C163Touch.touched ParkAData.shared15))=true:=by decide +kernel
theorem known15_support:∀u∈known15,u∈wires ParkAData.p0:=by
 intro u hu
 exact shared15_support ((C163Touch.touched_spec _ _).mp (List.all_eq_true.mp known15_checked u hu))

theorem shared102_support:wires ParkAData.shared102⊆wires ParkAData.p0:=by
 change wires ParkAData.shared102⊆wires ((((((ParkAData.shared0++(ParkAData.shared1++ParkAData.shared2))++((ParkAData.shared3++ParkAData.shared4)++(ParkAData.shared5++ParkAData.shared6)))++(((ParkAData.shared7++ParkAData.shared8)++(ParkAData.shared9++ParkAData.shared10))++((ParkAData.shared11++ParkAData.shared12)++(ParkAData.shared13++ParkAData.shared14))))++(((ParkAData.shared15++(ParkAData.shared16++ParkAData.shared17))++((ParkAData.shared18++ParkAData.shared19)++(ParkAData.shared20++ParkAData.shared21)))++(((ParkAData.shared22++ParkAData.shared23)++(ParkAData.shared24++ParkAData.shared25))++((ParkAData.shared26++ParkAData.shared27)++(ParkAData.shared28++ParkAData.shared29)))))++((((ParkAData.shared30++(ParkAData.shared31++ParkAData.shared32))++((ParkAData.shared33++ParkAData.shared34)++(ParkAData.shared35++ParkAData.shared36)))++(((ParkAData.shared37++ParkAData.shared38)++(ParkAData.shared39++ParkAData.shared40))++((ParkAData.shared41++ParkAData.shared42)++(ParkAData.shared43++ParkAData.shared44))))++((((ParkAData.shared45++ParkAData.shared46)++(ParkAData.shared47++ParkAData.shared48))++((ParkAData.shared49++ParkAData.shared50)++(ParkAData.shared51++ParkAData.shared52)))++(((ParkAData.shared53++ParkAData.shared54)++(ParkAData.shared55++ParkAData.shared56))++((ParkAData.shared57++ParkAData.shared58)++(ParkAData.shared59++ParkAData.shared60))))))++(((((ParkAData.shared61++(ParkAData.shared62++ParkAData.shared63))++((ParkAData.shared64++ParkAData.shared65)++(ParkAData.shared66++ParkAData.shared67)))++(((ParkAData.shared68++ParkAData.shared69)++(ParkAData.shared70++ParkAData.shared71))++((ParkAData.shared72++ParkAData.shared73)++(ParkAData.shared74++ParkAData.shared75))))++(((ParkAData.shared76++(ParkAData.shared77++ParkAData.shared78))++((ParkAData.shared79++ParkAData.shared80)++(ParkAData.shared81++ParkAData.shared82)))++(((ParkAData.shared83++ParkAData.shared84)++(ParkAData.shared85++ParkAData.shared86))++((ParkAData.shared87++ParkAData.shared88)++(ParkAData.shared89++ParkAData.shared90)))))++((((ParkAData.shared91++(ParkAData.shared92++ParkAData.shared93))++((ParkAData.shared94++ParkAData.shared95)++(ParkAData.shared96++ParkAData.shared97)))++(((ParkAData.shared98++ParkAData.shared99)++(ParkAData.shared100++ParkAData.shared101))++((ParkAData.shared102++ParkAData.shared103)++(ParkAData.shared104++ParkAData.shared105))))++((((ParkAData.shared106++ParkAData.shared107)++(ParkAData.shared108++ParkAData.shared109))++((ParkAData.shared110++ParkAData.shared111)++(ParkAData.shared112++ParkAData.shared113)))++(((ParkAData.shared114++ParkAData.shared115)++(ParkAData.shared116++ParkAData.shared117))++((ParkAData.shared118++ParkAData.shared1)++(ParkAData.shared2++ParkAData.shared119)))))))
 exact ((((((((show wires ParkAData.shared102⊆wires ParkAData.shared102 from fun _ h=>h)).trans (C163Touch.append_left ParkAData.shared102 ParkAData.shared103)).trans (C163Touch.append_left (ParkAData.shared102++ParkAData.shared103) (ParkAData.shared104++ParkAData.shared105))).trans (C163Touch.append_right ((ParkAData.shared98++ParkAData.shared99)++(ParkAData.shared100++ParkAData.shared101)) ((ParkAData.shared102++ParkAData.shared103)++(ParkAData.shared104++ParkAData.shared105)))).trans (C163Touch.append_right ((ParkAData.shared91++(ParkAData.shared92++ParkAData.shared93))++((ParkAData.shared94++ParkAData.shared95)++(ParkAData.shared96++ParkAData.shared97))) (((ParkAData.shared98++ParkAData.shared99)++(ParkAData.shared100++ParkAData.shared101))++((ParkAData.shared102++ParkAData.shared103)++(ParkAData.shared104++ParkAData.shared105))))).trans (C163Touch.append_left (((ParkAData.shared91++(ParkAData.shared92++ParkAData.shared93))++((ParkAData.shared94++ParkAData.shared95)++(ParkAData.shared96++ParkAData.shared97)))++(((ParkAData.shared98++ParkAData.shared99)++(ParkAData.shared100++ParkAData.shared101))++((ParkAData.shared102++ParkAData.shared103)++(ParkAData.shared104++ParkAData.shared105)))) ((((ParkAData.shared106++ParkAData.shared107)++(ParkAData.shared108++ParkAData.shared109))++((ParkAData.shared110++ParkAData.shared111)++(ParkAData.shared112++ParkAData.shared113)))++(((ParkAData.shared114++ParkAData.shared115)++(ParkAData.shared116++ParkAData.shared117))++((ParkAData.shared118++ParkAData.shared1)++(ParkAData.shared2++ParkAData.shared119)))))).trans (C163Touch.append_right ((((ParkAData.shared61++(ParkAData.shared62++ParkAData.shared63))++((ParkAData.shared64++ParkAData.shared65)++(ParkAData.shared66++ParkAData.shared67)))++(((ParkAData.shared68++ParkAData.shared69)++(ParkAData.shared70++ParkAData.shared71))++((ParkAData.shared72++ParkAData.shared73)++(ParkAData.shared74++ParkAData.shared75))))++(((ParkAData.shared76++(ParkAData.shared77++ParkAData.shared78))++((ParkAData.shared79++ParkAData.shared80)++(ParkAData.shared81++ParkAData.shared82)))++(((ParkAData.shared83++ParkAData.shared84)++(ParkAData.shared85++ParkAData.shared86))++((ParkAData.shared87++ParkAData.shared88)++(ParkAData.shared89++ParkAData.shared90))))) ((((ParkAData.shared91++(ParkAData.shared92++ParkAData.shared93))++((ParkAData.shared94++ParkAData.shared95)++(ParkAData.shared96++ParkAData.shared97)))++(((ParkAData.shared98++ParkAData.shared99)++(ParkAData.shared100++ParkAData.shared101))++((ParkAData.shared102++ParkAData.shared103)++(ParkAData.shared104++ParkAData.shared105))))++((((ParkAData.shared106++ParkAData.shared107)++(ParkAData.shared108++ParkAData.shared109))++((ParkAData.shared110++ParkAData.shared111)++(ParkAData.shared112++ParkAData.shared113)))++(((ParkAData.shared114++ParkAData.shared115)++(ParkAData.shared116++ParkAData.shared117))++((ParkAData.shared118++ParkAData.shared1)++(ParkAData.shared2++ParkAData.shared119))))))).trans (C163Touch.append_right (((((ParkAData.shared0++(ParkAData.shared1++ParkAData.shared2))++((ParkAData.shared3++ParkAData.shared4)++(ParkAData.shared5++ParkAData.shared6)))++(((ParkAData.shared7++ParkAData.shared8)++(ParkAData.shared9++ParkAData.shared10))++((ParkAData.shared11++ParkAData.shared12)++(ParkAData.shared13++ParkAData.shared14))))++(((ParkAData.shared15++(ParkAData.shared16++ParkAData.shared17))++((ParkAData.shared18++ParkAData.shared19)++(ParkAData.shared20++ParkAData.shared21)))++(((ParkAData.shared22++ParkAData.shared23)++(ParkAData.shared24++ParkAData.shared25))++((ParkAData.shared26++ParkAData.shared27)++(ParkAData.shared28++ParkAData.shared29)))))++((((ParkAData.shared30++(ParkAData.shared31++ParkAData.shared32))++((ParkAData.shared33++ParkAData.shared34)++(ParkAData.shared35++ParkAData.shared36)))++(((ParkAData.shared37++ParkAData.shared38)++(ParkAData.shared39++ParkAData.shared40))++((ParkAData.shared41++ParkAData.shared42)++(ParkAData.shared43++ParkAData.shared44))))++((((ParkAData.shared45++ParkAData.shared46)++(ParkAData.shared47++ParkAData.shared48))++((ParkAData.shared49++ParkAData.shared50)++(ParkAData.shared51++ParkAData.shared52)))++(((ParkAData.shared53++ParkAData.shared54)++(ParkAData.shared55++ParkAData.shared56))++((ParkAData.shared57++ParkAData.shared58)++(ParkAData.shared59++ParkAData.shared60)))))) (((((ParkAData.shared61++(ParkAData.shared62++ParkAData.shared63))++((ParkAData.shared64++ParkAData.shared65)++(ParkAData.shared66++ParkAData.shared67)))++(((ParkAData.shared68++ParkAData.shared69)++(ParkAData.shared70++ParkAData.shared71))++((ParkAData.shared72++ParkAData.shared73)++(ParkAData.shared74++ParkAData.shared75))))++(((ParkAData.shared76++(ParkAData.shared77++ParkAData.shared78))++((ParkAData.shared79++ParkAData.shared80)++(ParkAData.shared81++ParkAData.shared82)))++(((ParkAData.shared83++ParkAData.shared84)++(ParkAData.shared85++ParkAData.shared86))++((ParkAData.shared87++ParkAData.shared88)++(ParkAData.shared89++ParkAData.shared90)))))++((((ParkAData.shared91++(ParkAData.shared92++ParkAData.shared93))++((ParkAData.shared94++ParkAData.shared95)++(ParkAData.shared96++ParkAData.shared97)))++(((ParkAData.shared98++ParkAData.shared99)++(ParkAData.shared100++ParkAData.shared101))++((ParkAData.shared102++ParkAData.shared103)++(ParkAData.shared104++ParkAData.shared105))))++((((ParkAData.shared106++ParkAData.shared107)++(ParkAData.shared108++ParkAData.shared109))++((ParkAData.shared110++ParkAData.shared111)++(ParkAData.shared112++ParkAData.shared113)))++(((ParkAData.shared114++ParkAData.shared115)++(ParkAData.shared116++ParkAData.shared117))++((ParkAData.shared118++ParkAData.shared1)++(ParkAData.shared2++ParkAData.shared119)))))))
def known102:List Wire:=[4887, 4888]
theorem known102_checked:(known102.all (C163Touch.touched ParkAData.shared102))=true:=by decide +kernel
theorem known102_support:∀u∈known102,u∈wires ParkAData.p0:=by
 intro u hu
 exact shared102_support ((C163Touch.touched_spec _ _).mp (List.all_eq_true.mp known102_checked u hu))

theorem shared13_support:wires ParkAData.shared13⊆wires ParkAData.p0:=by
 change wires ParkAData.shared13⊆wires ((((((ParkAData.shared0++(ParkAData.shared1++ParkAData.shared2))++((ParkAData.shared3++ParkAData.shared4)++(ParkAData.shared5++ParkAData.shared6)))++(((ParkAData.shared7++ParkAData.shared8)++(ParkAData.shared9++ParkAData.shared10))++((ParkAData.shared11++ParkAData.shared12)++(ParkAData.shared13++ParkAData.shared14))))++(((ParkAData.shared15++(ParkAData.shared16++ParkAData.shared17))++((ParkAData.shared18++ParkAData.shared19)++(ParkAData.shared20++ParkAData.shared21)))++(((ParkAData.shared22++ParkAData.shared23)++(ParkAData.shared24++ParkAData.shared25))++((ParkAData.shared26++ParkAData.shared27)++(ParkAData.shared28++ParkAData.shared29)))))++((((ParkAData.shared30++(ParkAData.shared31++ParkAData.shared32))++((ParkAData.shared33++ParkAData.shared34)++(ParkAData.shared35++ParkAData.shared36)))++(((ParkAData.shared37++ParkAData.shared38)++(ParkAData.shared39++ParkAData.shared40))++((ParkAData.shared41++ParkAData.shared42)++(ParkAData.shared43++ParkAData.shared44))))++((((ParkAData.shared45++ParkAData.shared46)++(ParkAData.shared47++ParkAData.shared48))++((ParkAData.shared49++ParkAData.shared50)++(ParkAData.shared51++ParkAData.shared52)))++(((ParkAData.shared53++ParkAData.shared54)++(ParkAData.shared55++ParkAData.shared56))++((ParkAData.shared57++ParkAData.shared58)++(ParkAData.shared59++ParkAData.shared60))))))++(((((ParkAData.shared61++(ParkAData.shared62++ParkAData.shared63))++((ParkAData.shared64++ParkAData.shared65)++(ParkAData.shared66++ParkAData.shared67)))++(((ParkAData.shared68++ParkAData.shared69)++(ParkAData.shared70++ParkAData.shared71))++((ParkAData.shared72++ParkAData.shared73)++(ParkAData.shared74++ParkAData.shared75))))++(((ParkAData.shared76++(ParkAData.shared77++ParkAData.shared78))++((ParkAData.shared79++ParkAData.shared80)++(ParkAData.shared81++ParkAData.shared82)))++(((ParkAData.shared83++ParkAData.shared84)++(ParkAData.shared85++ParkAData.shared86))++((ParkAData.shared87++ParkAData.shared88)++(ParkAData.shared89++ParkAData.shared90)))))++((((ParkAData.shared91++(ParkAData.shared92++ParkAData.shared93))++((ParkAData.shared94++ParkAData.shared95)++(ParkAData.shared96++ParkAData.shared97)))++(((ParkAData.shared98++ParkAData.shared99)++(ParkAData.shared100++ParkAData.shared101))++((ParkAData.shared102++ParkAData.shared103)++(ParkAData.shared104++ParkAData.shared105))))++((((ParkAData.shared106++ParkAData.shared107)++(ParkAData.shared108++ParkAData.shared109))++((ParkAData.shared110++ParkAData.shared111)++(ParkAData.shared112++ParkAData.shared113)))++(((ParkAData.shared114++ParkAData.shared115)++(ParkAData.shared116++ParkAData.shared117))++((ParkAData.shared118++ParkAData.shared1)++(ParkAData.shared2++ParkAData.shared119)))))))
 exact ((((((((show wires ParkAData.shared13⊆wires ParkAData.shared13 from fun _ h=>h)).trans (C163Touch.append_left ParkAData.shared13 ParkAData.shared14)).trans (C163Touch.append_right (ParkAData.shared11++ParkAData.shared12) (ParkAData.shared13++ParkAData.shared14))).trans (C163Touch.append_right ((ParkAData.shared7++ParkAData.shared8)++(ParkAData.shared9++ParkAData.shared10)) ((ParkAData.shared11++ParkAData.shared12)++(ParkAData.shared13++ParkAData.shared14)))).trans (C163Touch.append_right ((ParkAData.shared0++(ParkAData.shared1++ParkAData.shared2))++((ParkAData.shared3++ParkAData.shared4)++(ParkAData.shared5++ParkAData.shared6))) (((ParkAData.shared7++ParkAData.shared8)++(ParkAData.shared9++ParkAData.shared10))++((ParkAData.shared11++ParkAData.shared12)++(ParkAData.shared13++ParkAData.shared14))))).trans (C163Touch.append_left (((ParkAData.shared0++(ParkAData.shared1++ParkAData.shared2))++((ParkAData.shared3++ParkAData.shared4)++(ParkAData.shared5++ParkAData.shared6)))++(((ParkAData.shared7++ParkAData.shared8)++(ParkAData.shared9++ParkAData.shared10))++((ParkAData.shared11++ParkAData.shared12)++(ParkAData.shared13++ParkAData.shared14)))) (((ParkAData.shared15++(ParkAData.shared16++ParkAData.shared17))++((ParkAData.shared18++ParkAData.shared19)++(ParkAData.shared20++ParkAData.shared21)))++(((ParkAData.shared22++ParkAData.shared23)++(ParkAData.shared24++ParkAData.shared25))++((ParkAData.shared26++ParkAData.shared27)++(ParkAData.shared28++ParkAData.shared29)))))).trans (C163Touch.append_left ((((ParkAData.shared0++(ParkAData.shared1++ParkAData.shared2))++((ParkAData.shared3++ParkAData.shared4)++(ParkAData.shared5++ParkAData.shared6)))++(((ParkAData.shared7++ParkAData.shared8)++(ParkAData.shared9++ParkAData.shared10))++((ParkAData.shared11++ParkAData.shared12)++(ParkAData.shared13++ParkAData.shared14))))++(((ParkAData.shared15++(ParkAData.shared16++ParkAData.shared17))++((ParkAData.shared18++ParkAData.shared19)++(ParkAData.shared20++ParkAData.shared21)))++(((ParkAData.shared22++ParkAData.shared23)++(ParkAData.shared24++ParkAData.shared25))++((ParkAData.shared26++ParkAData.shared27)++(ParkAData.shared28++ParkAData.shared29))))) ((((ParkAData.shared30++(ParkAData.shared31++ParkAData.shared32))++((ParkAData.shared33++ParkAData.shared34)++(ParkAData.shared35++ParkAData.shared36)))++(((ParkAData.shared37++ParkAData.shared38)++(ParkAData.shared39++ParkAData.shared40))++((ParkAData.shared41++ParkAData.shared42)++(ParkAData.shared43++ParkAData.shared44))))++((((ParkAData.shared45++ParkAData.shared46)++(ParkAData.shared47++ParkAData.shared48))++((ParkAData.shared49++ParkAData.shared50)++(ParkAData.shared51++ParkAData.shared52)))++(((ParkAData.shared53++ParkAData.shared54)++(ParkAData.shared55++ParkAData.shared56))++((ParkAData.shared57++ParkAData.shared58)++(ParkAData.shared59++ParkAData.shared60))))))).trans (C163Touch.append_left (((((ParkAData.shared0++(ParkAData.shared1++ParkAData.shared2))++((ParkAData.shared3++ParkAData.shared4)++(ParkAData.shared5++ParkAData.shared6)))++(((ParkAData.shared7++ParkAData.shared8)++(ParkAData.shared9++ParkAData.shared10))++((ParkAData.shared11++ParkAData.shared12)++(ParkAData.shared13++ParkAData.shared14))))++(((ParkAData.shared15++(ParkAData.shared16++ParkAData.shared17))++((ParkAData.shared18++ParkAData.shared19)++(ParkAData.shared20++ParkAData.shared21)))++(((ParkAData.shared22++ParkAData.shared23)++(ParkAData.shared24++ParkAData.shared25))++((ParkAData.shared26++ParkAData.shared27)++(ParkAData.shared28++ParkAData.shared29)))))++((((ParkAData.shared30++(ParkAData.shared31++ParkAData.shared32))++((ParkAData.shared33++ParkAData.shared34)++(ParkAData.shared35++ParkAData.shared36)))++(((ParkAData.shared37++ParkAData.shared38)++(ParkAData.shared39++ParkAData.shared40))++((ParkAData.shared41++ParkAData.shared42)++(ParkAData.shared43++ParkAData.shared44))))++((((ParkAData.shared45++ParkAData.shared46)++(ParkAData.shared47++ParkAData.shared48))++((ParkAData.shared49++ParkAData.shared50)++(ParkAData.shared51++ParkAData.shared52)))++(((ParkAData.shared53++ParkAData.shared54)++(ParkAData.shared55++ParkAData.shared56))++((ParkAData.shared57++ParkAData.shared58)++(ParkAData.shared59++ParkAData.shared60)))))) (((((ParkAData.shared61++(ParkAData.shared62++ParkAData.shared63))++((ParkAData.shared64++ParkAData.shared65)++(ParkAData.shared66++ParkAData.shared67)))++(((ParkAData.shared68++ParkAData.shared69)++(ParkAData.shared70++ParkAData.shared71))++((ParkAData.shared72++ParkAData.shared73)++(ParkAData.shared74++ParkAData.shared75))))++(((ParkAData.shared76++(ParkAData.shared77++ParkAData.shared78))++((ParkAData.shared79++ParkAData.shared80)++(ParkAData.shared81++ParkAData.shared82)))++(((ParkAData.shared83++ParkAData.shared84)++(ParkAData.shared85++ParkAData.shared86))++((ParkAData.shared87++ParkAData.shared88)++(ParkAData.shared89++ParkAData.shared90)))))++((((ParkAData.shared91++(ParkAData.shared92++ParkAData.shared93))++((ParkAData.shared94++ParkAData.shared95)++(ParkAData.shared96++ParkAData.shared97)))++(((ParkAData.shared98++ParkAData.shared99)++(ParkAData.shared100++ParkAData.shared101))++((ParkAData.shared102++ParkAData.shared103)++(ParkAData.shared104++ParkAData.shared105))))++((((ParkAData.shared106++ParkAData.shared107)++(ParkAData.shared108++ParkAData.shared109))++((ParkAData.shared110++ParkAData.shared111)++(ParkAData.shared112++ParkAData.shared113)))++(((ParkAData.shared114++ParkAData.shared115)++(ParkAData.shared116++ParkAData.shared117))++((ParkAData.shared118++ParkAData.shared1)++(ParkAData.shared2++ParkAData.shared119)))))))
def known13:List Wire:=[4430]
theorem known13_checked:(known13.all (C163Touch.touched ParkAData.shared13))=true:=by decide +kernel
theorem known13_support:∀u∈known13,u∈wires ParkAData.p0:=by
 intro u hu
 exact shared13_support ((C163Touch.touched_spec _ _).mp (List.all_eq_true.mp known13_checked u hu))

theorem shared33_support:wires ParkAData.shared33⊆wires ParkAData.p0:=by
 change wires ParkAData.shared33⊆wires ((((((ParkAData.shared0++(ParkAData.shared1++ParkAData.shared2))++((ParkAData.shared3++ParkAData.shared4)++(ParkAData.shared5++ParkAData.shared6)))++(((ParkAData.shared7++ParkAData.shared8)++(ParkAData.shared9++ParkAData.shared10))++((ParkAData.shared11++ParkAData.shared12)++(ParkAData.shared13++ParkAData.shared14))))++(((ParkAData.shared15++(ParkAData.shared16++ParkAData.shared17))++((ParkAData.shared18++ParkAData.shared19)++(ParkAData.shared20++ParkAData.shared21)))++(((ParkAData.shared22++ParkAData.shared23)++(ParkAData.shared24++ParkAData.shared25))++((ParkAData.shared26++ParkAData.shared27)++(ParkAData.shared28++ParkAData.shared29)))))++((((ParkAData.shared30++(ParkAData.shared31++ParkAData.shared32))++((ParkAData.shared33++ParkAData.shared34)++(ParkAData.shared35++ParkAData.shared36)))++(((ParkAData.shared37++ParkAData.shared38)++(ParkAData.shared39++ParkAData.shared40))++((ParkAData.shared41++ParkAData.shared42)++(ParkAData.shared43++ParkAData.shared44))))++((((ParkAData.shared45++ParkAData.shared46)++(ParkAData.shared47++ParkAData.shared48))++((ParkAData.shared49++ParkAData.shared50)++(ParkAData.shared51++ParkAData.shared52)))++(((ParkAData.shared53++ParkAData.shared54)++(ParkAData.shared55++ParkAData.shared56))++((ParkAData.shared57++ParkAData.shared58)++(ParkAData.shared59++ParkAData.shared60))))))++(((((ParkAData.shared61++(ParkAData.shared62++ParkAData.shared63))++((ParkAData.shared64++ParkAData.shared65)++(ParkAData.shared66++ParkAData.shared67)))++(((ParkAData.shared68++ParkAData.shared69)++(ParkAData.shared70++ParkAData.shared71))++((ParkAData.shared72++ParkAData.shared73)++(ParkAData.shared74++ParkAData.shared75))))++(((ParkAData.shared76++(ParkAData.shared77++ParkAData.shared78))++((ParkAData.shared79++ParkAData.shared80)++(ParkAData.shared81++ParkAData.shared82)))++(((ParkAData.shared83++ParkAData.shared84)++(ParkAData.shared85++ParkAData.shared86))++((ParkAData.shared87++ParkAData.shared88)++(ParkAData.shared89++ParkAData.shared90)))))++((((ParkAData.shared91++(ParkAData.shared92++ParkAData.shared93))++((ParkAData.shared94++ParkAData.shared95)++(ParkAData.shared96++ParkAData.shared97)))++(((ParkAData.shared98++ParkAData.shared99)++(ParkAData.shared100++ParkAData.shared101))++((ParkAData.shared102++ParkAData.shared103)++(ParkAData.shared104++ParkAData.shared105))))++((((ParkAData.shared106++ParkAData.shared107)++(ParkAData.shared108++ParkAData.shared109))++((ParkAData.shared110++ParkAData.shared111)++(ParkAData.shared112++ParkAData.shared113)))++(((ParkAData.shared114++ParkAData.shared115)++(ParkAData.shared116++ParkAData.shared117))++((ParkAData.shared118++ParkAData.shared1)++(ParkAData.shared2++ParkAData.shared119)))))))
 exact ((((((((show wires ParkAData.shared33⊆wires ParkAData.shared33 from fun _ h=>h)).trans (C163Touch.append_left ParkAData.shared33 ParkAData.shared34)).trans (C163Touch.append_left (ParkAData.shared33++ParkAData.shared34) (ParkAData.shared35++ParkAData.shared36))).trans (C163Touch.append_right (ParkAData.shared30++(ParkAData.shared31++ParkAData.shared32)) ((ParkAData.shared33++ParkAData.shared34)++(ParkAData.shared35++ParkAData.shared36)))).trans (C163Touch.append_left ((ParkAData.shared30++(ParkAData.shared31++ParkAData.shared32))++((ParkAData.shared33++ParkAData.shared34)++(ParkAData.shared35++ParkAData.shared36))) (((ParkAData.shared37++ParkAData.shared38)++(ParkAData.shared39++ParkAData.shared40))++((ParkAData.shared41++ParkAData.shared42)++(ParkAData.shared43++ParkAData.shared44))))).trans (C163Touch.append_left (((ParkAData.shared30++(ParkAData.shared31++ParkAData.shared32))++((ParkAData.shared33++ParkAData.shared34)++(ParkAData.shared35++ParkAData.shared36)))++(((ParkAData.shared37++ParkAData.shared38)++(ParkAData.shared39++ParkAData.shared40))++((ParkAData.shared41++ParkAData.shared42)++(ParkAData.shared43++ParkAData.shared44)))) ((((ParkAData.shared45++ParkAData.shared46)++(ParkAData.shared47++ParkAData.shared48))++((ParkAData.shared49++ParkAData.shared50)++(ParkAData.shared51++ParkAData.shared52)))++(((ParkAData.shared53++ParkAData.shared54)++(ParkAData.shared55++ParkAData.shared56))++((ParkAData.shared57++ParkAData.shared58)++(ParkAData.shared59++ParkAData.shared60)))))).trans (C163Touch.append_right ((((ParkAData.shared0++(ParkAData.shared1++ParkAData.shared2))++((ParkAData.shared3++ParkAData.shared4)++(ParkAData.shared5++ParkAData.shared6)))++(((ParkAData.shared7++ParkAData.shared8)++(ParkAData.shared9++ParkAData.shared10))++((ParkAData.shared11++ParkAData.shared12)++(ParkAData.shared13++ParkAData.shared14))))++(((ParkAData.shared15++(ParkAData.shared16++ParkAData.shared17))++((ParkAData.shared18++ParkAData.shared19)++(ParkAData.shared20++ParkAData.shared21)))++(((ParkAData.shared22++ParkAData.shared23)++(ParkAData.shared24++ParkAData.shared25))++((ParkAData.shared26++ParkAData.shared27)++(ParkAData.shared28++ParkAData.shared29))))) ((((ParkAData.shared30++(ParkAData.shared31++ParkAData.shared32))++((ParkAData.shared33++ParkAData.shared34)++(ParkAData.shared35++ParkAData.shared36)))++(((ParkAData.shared37++ParkAData.shared38)++(ParkAData.shared39++ParkAData.shared40))++((ParkAData.shared41++ParkAData.shared42)++(ParkAData.shared43++ParkAData.shared44))))++((((ParkAData.shared45++ParkAData.shared46)++(ParkAData.shared47++ParkAData.shared48))++((ParkAData.shared49++ParkAData.shared50)++(ParkAData.shared51++ParkAData.shared52)))++(((ParkAData.shared53++ParkAData.shared54)++(ParkAData.shared55++ParkAData.shared56))++((ParkAData.shared57++ParkAData.shared58)++(ParkAData.shared59++ParkAData.shared60))))))).trans (C163Touch.append_left (((((ParkAData.shared0++(ParkAData.shared1++ParkAData.shared2))++((ParkAData.shared3++ParkAData.shared4)++(ParkAData.shared5++ParkAData.shared6)))++(((ParkAData.shared7++ParkAData.shared8)++(ParkAData.shared9++ParkAData.shared10))++((ParkAData.shared11++ParkAData.shared12)++(ParkAData.shared13++ParkAData.shared14))))++(((ParkAData.shared15++(ParkAData.shared16++ParkAData.shared17))++((ParkAData.shared18++ParkAData.shared19)++(ParkAData.shared20++ParkAData.shared21)))++(((ParkAData.shared22++ParkAData.shared23)++(ParkAData.shared24++ParkAData.shared25))++((ParkAData.shared26++ParkAData.shared27)++(ParkAData.shared28++ParkAData.shared29)))))++((((ParkAData.shared30++(ParkAData.shared31++ParkAData.shared32))++((ParkAData.shared33++ParkAData.shared34)++(ParkAData.shared35++ParkAData.shared36)))++(((ParkAData.shared37++ParkAData.shared38)++(ParkAData.shared39++ParkAData.shared40))++((ParkAData.shared41++ParkAData.shared42)++(ParkAData.shared43++ParkAData.shared44))))++((((ParkAData.shared45++ParkAData.shared46)++(ParkAData.shared47++ParkAData.shared48))++((ParkAData.shared49++ParkAData.shared50)++(ParkAData.shared51++ParkAData.shared52)))++(((ParkAData.shared53++ParkAData.shared54)++(ParkAData.shared55++ParkAData.shared56))++((ParkAData.shared57++ParkAData.shared58)++(ParkAData.shared59++ParkAData.shared60)))))) (((((ParkAData.shared61++(ParkAData.shared62++ParkAData.shared63))++((ParkAData.shared64++ParkAData.shared65)++(ParkAData.shared66++ParkAData.shared67)))++(((ParkAData.shared68++ParkAData.shared69)++(ParkAData.shared70++ParkAData.shared71))++((ParkAData.shared72++ParkAData.shared73)++(ParkAData.shared74++ParkAData.shared75))))++(((ParkAData.shared76++(ParkAData.shared77++ParkAData.shared78))++((ParkAData.shared79++ParkAData.shared80)++(ParkAData.shared81++ParkAData.shared82)))++(((ParkAData.shared83++ParkAData.shared84)++(ParkAData.shared85++ParkAData.shared86))++((ParkAData.shared87++ParkAData.shared88)++(ParkAData.shared89++ParkAData.shared90)))))++((((ParkAData.shared91++(ParkAData.shared92++ParkAData.shared93))++((ParkAData.shared94++ParkAData.shared95)++(ParkAData.shared96++ParkAData.shared97)))++(((ParkAData.shared98++ParkAData.shared99)++(ParkAData.shared100++ParkAData.shared101))++((ParkAData.shared102++ParkAData.shared103)++(ParkAData.shared104++ParkAData.shared105))))++((((ParkAData.shared106++ParkAData.shared107)++(ParkAData.shared108++ParkAData.shared109))++((ParkAData.shared110++ParkAData.shared111)++(ParkAData.shared112++ParkAData.shared113)))++(((ParkAData.shared114++ParkAData.shared115)++(ParkAData.shared116++ParkAData.shared117))++((ParkAData.shared118++ParkAData.shared1)++(ParkAData.shared2++ParkAData.shared119)))))))
def known33:List Wire:=[4758, 4759]
theorem known33_checked:(known33.all (C163Touch.touched ParkAData.shared33))=true:=by decide +kernel
theorem known33_support:∀u∈known33,u∈wires ParkAData.p0:=by
 intro u hu
 exact shared33_support ((C163Touch.touched_spec _ _).mp (List.all_eq_true.mp known33_checked u hu))

theorem shared11_support:wires ParkAData.shared11⊆wires ParkAData.p0:=by
 change wires ParkAData.shared11⊆wires ((((((ParkAData.shared0++(ParkAData.shared1++ParkAData.shared2))++((ParkAData.shared3++ParkAData.shared4)++(ParkAData.shared5++ParkAData.shared6)))++(((ParkAData.shared7++ParkAData.shared8)++(ParkAData.shared9++ParkAData.shared10))++((ParkAData.shared11++ParkAData.shared12)++(ParkAData.shared13++ParkAData.shared14))))++(((ParkAData.shared15++(ParkAData.shared16++ParkAData.shared17))++((ParkAData.shared18++ParkAData.shared19)++(ParkAData.shared20++ParkAData.shared21)))++(((ParkAData.shared22++ParkAData.shared23)++(ParkAData.shared24++ParkAData.shared25))++((ParkAData.shared26++ParkAData.shared27)++(ParkAData.shared28++ParkAData.shared29)))))++((((ParkAData.shared30++(ParkAData.shared31++ParkAData.shared32))++((ParkAData.shared33++ParkAData.shared34)++(ParkAData.shared35++ParkAData.shared36)))++(((ParkAData.shared37++ParkAData.shared38)++(ParkAData.shared39++ParkAData.shared40))++((ParkAData.shared41++ParkAData.shared42)++(ParkAData.shared43++ParkAData.shared44))))++((((ParkAData.shared45++ParkAData.shared46)++(ParkAData.shared47++ParkAData.shared48))++((ParkAData.shared49++ParkAData.shared50)++(ParkAData.shared51++ParkAData.shared52)))++(((ParkAData.shared53++ParkAData.shared54)++(ParkAData.shared55++ParkAData.shared56))++((ParkAData.shared57++ParkAData.shared58)++(ParkAData.shared59++ParkAData.shared60))))))++(((((ParkAData.shared61++(ParkAData.shared62++ParkAData.shared63))++((ParkAData.shared64++ParkAData.shared65)++(ParkAData.shared66++ParkAData.shared67)))++(((ParkAData.shared68++ParkAData.shared69)++(ParkAData.shared70++ParkAData.shared71))++((ParkAData.shared72++ParkAData.shared73)++(ParkAData.shared74++ParkAData.shared75))))++(((ParkAData.shared76++(ParkAData.shared77++ParkAData.shared78))++((ParkAData.shared79++ParkAData.shared80)++(ParkAData.shared81++ParkAData.shared82)))++(((ParkAData.shared83++ParkAData.shared84)++(ParkAData.shared85++ParkAData.shared86))++((ParkAData.shared87++ParkAData.shared88)++(ParkAData.shared89++ParkAData.shared90)))))++((((ParkAData.shared91++(ParkAData.shared92++ParkAData.shared93))++((ParkAData.shared94++ParkAData.shared95)++(ParkAData.shared96++ParkAData.shared97)))++(((ParkAData.shared98++ParkAData.shared99)++(ParkAData.shared100++ParkAData.shared101))++((ParkAData.shared102++ParkAData.shared103)++(ParkAData.shared104++ParkAData.shared105))))++((((ParkAData.shared106++ParkAData.shared107)++(ParkAData.shared108++ParkAData.shared109))++((ParkAData.shared110++ParkAData.shared111)++(ParkAData.shared112++ParkAData.shared113)))++(((ParkAData.shared114++ParkAData.shared115)++(ParkAData.shared116++ParkAData.shared117))++((ParkAData.shared118++ParkAData.shared1)++(ParkAData.shared2++ParkAData.shared119)))))))
 exact ((((((((show wires ParkAData.shared11⊆wires ParkAData.shared11 from fun _ h=>h)).trans (C163Touch.append_left ParkAData.shared11 ParkAData.shared12)).trans (C163Touch.append_left (ParkAData.shared11++ParkAData.shared12) (ParkAData.shared13++ParkAData.shared14))).trans (C163Touch.append_right ((ParkAData.shared7++ParkAData.shared8)++(ParkAData.shared9++ParkAData.shared10)) ((ParkAData.shared11++ParkAData.shared12)++(ParkAData.shared13++ParkAData.shared14)))).trans (C163Touch.append_right ((ParkAData.shared0++(ParkAData.shared1++ParkAData.shared2))++((ParkAData.shared3++ParkAData.shared4)++(ParkAData.shared5++ParkAData.shared6))) (((ParkAData.shared7++ParkAData.shared8)++(ParkAData.shared9++ParkAData.shared10))++((ParkAData.shared11++ParkAData.shared12)++(ParkAData.shared13++ParkAData.shared14))))).trans (C163Touch.append_left (((ParkAData.shared0++(ParkAData.shared1++ParkAData.shared2))++((ParkAData.shared3++ParkAData.shared4)++(ParkAData.shared5++ParkAData.shared6)))++(((ParkAData.shared7++ParkAData.shared8)++(ParkAData.shared9++ParkAData.shared10))++((ParkAData.shared11++ParkAData.shared12)++(ParkAData.shared13++ParkAData.shared14)))) (((ParkAData.shared15++(ParkAData.shared16++ParkAData.shared17))++((ParkAData.shared18++ParkAData.shared19)++(ParkAData.shared20++ParkAData.shared21)))++(((ParkAData.shared22++ParkAData.shared23)++(ParkAData.shared24++ParkAData.shared25))++((ParkAData.shared26++ParkAData.shared27)++(ParkAData.shared28++ParkAData.shared29)))))).trans (C163Touch.append_left ((((ParkAData.shared0++(ParkAData.shared1++ParkAData.shared2))++((ParkAData.shared3++ParkAData.shared4)++(ParkAData.shared5++ParkAData.shared6)))++(((ParkAData.shared7++ParkAData.shared8)++(ParkAData.shared9++ParkAData.shared10))++((ParkAData.shared11++ParkAData.shared12)++(ParkAData.shared13++ParkAData.shared14))))++(((ParkAData.shared15++(ParkAData.shared16++ParkAData.shared17))++((ParkAData.shared18++ParkAData.shared19)++(ParkAData.shared20++ParkAData.shared21)))++(((ParkAData.shared22++ParkAData.shared23)++(ParkAData.shared24++ParkAData.shared25))++((ParkAData.shared26++ParkAData.shared27)++(ParkAData.shared28++ParkAData.shared29))))) ((((ParkAData.shared30++(ParkAData.shared31++ParkAData.shared32))++((ParkAData.shared33++ParkAData.shared34)++(ParkAData.shared35++ParkAData.shared36)))++(((ParkAData.shared37++ParkAData.shared38)++(ParkAData.shared39++ParkAData.shared40))++((ParkAData.shared41++ParkAData.shared42)++(ParkAData.shared43++ParkAData.shared44))))++((((ParkAData.shared45++ParkAData.shared46)++(ParkAData.shared47++ParkAData.shared48))++((ParkAData.shared49++ParkAData.shared50)++(ParkAData.shared51++ParkAData.shared52)))++(((ParkAData.shared53++ParkAData.shared54)++(ParkAData.shared55++ParkAData.shared56))++((ParkAData.shared57++ParkAData.shared58)++(ParkAData.shared59++ParkAData.shared60))))))).trans (C163Touch.append_left (((((ParkAData.shared0++(ParkAData.shared1++ParkAData.shared2))++((ParkAData.shared3++ParkAData.shared4)++(ParkAData.shared5++ParkAData.shared6)))++(((ParkAData.shared7++ParkAData.shared8)++(ParkAData.shared9++ParkAData.shared10))++((ParkAData.shared11++ParkAData.shared12)++(ParkAData.shared13++ParkAData.shared14))))++(((ParkAData.shared15++(ParkAData.shared16++ParkAData.shared17))++((ParkAData.shared18++ParkAData.shared19)++(ParkAData.shared20++ParkAData.shared21)))++(((ParkAData.shared22++ParkAData.shared23)++(ParkAData.shared24++ParkAData.shared25))++((ParkAData.shared26++ParkAData.shared27)++(ParkAData.shared28++ParkAData.shared29)))))++((((ParkAData.shared30++(ParkAData.shared31++ParkAData.shared32))++((ParkAData.shared33++ParkAData.shared34)++(ParkAData.shared35++ParkAData.shared36)))++(((ParkAData.shared37++ParkAData.shared38)++(ParkAData.shared39++ParkAData.shared40))++((ParkAData.shared41++ParkAData.shared42)++(ParkAData.shared43++ParkAData.shared44))))++((((ParkAData.shared45++ParkAData.shared46)++(ParkAData.shared47++ParkAData.shared48))++((ParkAData.shared49++ParkAData.shared50)++(ParkAData.shared51++ParkAData.shared52)))++(((ParkAData.shared53++ParkAData.shared54)++(ParkAData.shared55++ParkAData.shared56))++((ParkAData.shared57++ParkAData.shared58)++(ParkAData.shared59++ParkAData.shared60)))))) (((((ParkAData.shared61++(ParkAData.shared62++ParkAData.shared63))++((ParkAData.shared64++ParkAData.shared65)++(ParkAData.shared66++ParkAData.shared67)))++(((ParkAData.shared68++ParkAData.shared69)++(ParkAData.shared70++ParkAData.shared71))++((ParkAData.shared72++ParkAData.shared73)++(ParkAData.shared74++ParkAData.shared75))))++(((ParkAData.shared76++(ParkAData.shared77++ParkAData.shared78))++((ParkAData.shared79++ParkAData.shared80)++(ParkAData.shared81++ParkAData.shared82)))++(((ParkAData.shared83++ParkAData.shared84)++(ParkAData.shared85++ParkAData.shared86))++((ParkAData.shared87++ParkAData.shared88)++(ParkAData.shared89++ParkAData.shared90)))))++((((ParkAData.shared91++(ParkAData.shared92++ParkAData.shared93))++((ParkAData.shared94++ParkAData.shared95)++(ParkAData.shared96++ParkAData.shared97)))++(((ParkAData.shared98++ParkAData.shared99)++(ParkAData.shared100++ParkAData.shared101))++((ParkAData.shared102++ParkAData.shared103)++(ParkAData.shared104++ParkAData.shared105))))++((((ParkAData.shared106++ParkAData.shared107)++(ParkAData.shared108++ParkAData.shared109))++((ParkAData.shared110++ParkAData.shared111)++(ParkAData.shared112++ParkAData.shared113)))++(((ParkAData.shared114++ParkAData.shared115)++(ParkAData.shared116++ParkAData.shared117))++((ParkAData.shared118++ParkAData.shared1)++(ParkAData.shared2++ParkAData.shared119)))))))
def known11:List Wire:=[4427]
theorem known11_checked:(known11.all (C163Touch.touched ParkAData.shared11))=true:=by decide +kernel
theorem known11_support:∀u∈known11,u∈wires ParkAData.p0:=by
 intro u hu
 exact shared11_support ((C163Touch.touched_spec _ _).mp (List.all_eq_true.mp known11_checked u hu))

def known:List Wire:=(((((known44++known47)++(known105++(known108++known113)))++((known116++(known5++known4))++(known6++(known3++known8))))++(((known10++(known12++known14))++(known24++(known27++known32)))++((known52++(known59++known70))++(known96++(known80++known76)))))++((((known78++known30)++(known84++(known114++known117)))++((known43++(known77++known42))++(known35++(known48++known73))))++(((known118++(known34++known58))++(known104++(known81++known79)))++((known36++(known15++known102))++(known13++(known33++known11))))))
theorem known_support:∀u∈known,u∈wires ParkAData.p0:=(combine ((((known44++known47)++(known105++(known108++known113)))++((known116++(known5++known4))++(known6++(known3++known8))))++(((known10++(known12++known14))++(known24++(known27++known32)))++((known52++(known59++known70))++(known96++(known80++known76))))) ((((known78++known30)++(known84++(known114++known117)))++((known43++(known77++known42))++(known35++(known48++known73))))++(((known118++(known34++known58))++(known104++(known81++known79)))++((known36++(known15++known102))++(known13++(known33++known11))))) (fun u=>u∈wires ParkAData.p0) (combine (((known44++known47)++(known105++(known108++known113)))++((known116++(known5++known4))++(known6++(known3++known8)))) (((known10++(known12++known14))++(known24++(known27++known32)))++((known52++(known59++known70))++(known96++(known80++known76)))) (fun u=>u∈wires ParkAData.p0) (combine ((known44++known47)++(known105++(known108++known113))) ((known116++(known5++known4))++(known6++(known3++known8))) (fun u=>u∈wires ParkAData.p0) (combine (known44++known47) (known105++(known108++known113)) (fun u=>u∈wires ParkAData.p0) (combine known44 known47 (fun u=>u∈wires ParkAData.p0) known44_support known47_support) (combine known105 (known108++known113) (fun u=>u∈wires ParkAData.p0) known105_support (combine known108 known113 (fun u=>u∈wires ParkAData.p0) known108_support known113_support))) (combine (known116++(known5++known4)) (known6++(known3++known8)) (fun u=>u∈wires ParkAData.p0) (combine known116 (known5++known4) (fun u=>u∈wires ParkAData.p0) known116_support (combine known5 known4 (fun u=>u∈wires ParkAData.p0) known5_support known4_support)) (combine known6 (known3++known8) (fun u=>u∈wires ParkAData.p0) known6_support (combine known3 known8 (fun u=>u∈wires ParkAData.p0) known3_support known8_support)))) (combine ((known10++(known12++known14))++(known24++(known27++known32))) ((known52++(known59++known70))++(known96++(known80++known76))) (fun u=>u∈wires ParkAData.p0) (combine (known10++(known12++known14)) (known24++(known27++known32)) (fun u=>u∈wires ParkAData.p0) (combine known10 (known12++known14) (fun u=>u∈wires ParkAData.p0) known10_support (combine known12 known14 (fun u=>u∈wires ParkAData.p0) known12_support known14_support)) (combine known24 (known27++known32) (fun u=>u∈wires ParkAData.p0) known24_support (combine known27 known32 (fun u=>u∈wires ParkAData.p0) known27_support known32_support))) (combine (known52++(known59++known70)) (known96++(known80++known76)) (fun u=>u∈wires ParkAData.p0) (combine known52 (known59++known70) (fun u=>u∈wires ParkAData.p0) known52_support (combine known59 known70 (fun u=>u∈wires ParkAData.p0) known59_support known70_support)) (combine known96 (known80++known76) (fun u=>u∈wires ParkAData.p0) known96_support (combine known80 known76 (fun u=>u∈wires ParkAData.p0) known80_support known76_support))))) (combine (((known78++known30)++(known84++(known114++known117)))++((known43++(known77++known42))++(known35++(known48++known73)))) (((known118++(known34++known58))++(known104++(known81++known79)))++((known36++(known15++known102))++(known13++(known33++known11)))) (fun u=>u∈wires ParkAData.p0) (combine ((known78++known30)++(known84++(known114++known117))) ((known43++(known77++known42))++(known35++(known48++known73))) (fun u=>u∈wires ParkAData.p0) (combine (known78++known30) (known84++(known114++known117)) (fun u=>u∈wires ParkAData.p0) (combine known78 known30 (fun u=>u∈wires ParkAData.p0) known78_support known30_support) (combine known84 (known114++known117) (fun u=>u∈wires ParkAData.p0) known84_support (combine known114 known117 (fun u=>u∈wires ParkAData.p0) known114_support known117_support))) (combine (known43++(known77++known42)) (known35++(known48++known73)) (fun u=>u∈wires ParkAData.p0) (combine known43 (known77++known42) (fun u=>u∈wires ParkAData.p0) known43_support (combine known77 known42 (fun u=>u∈wires ParkAData.p0) known77_support known42_support)) (combine known35 (known48++known73) (fun u=>u∈wires ParkAData.p0) known35_support (combine known48 known73 (fun u=>u∈wires ParkAData.p0) known48_support known73_support)))) (combine ((known118++(known34++known58))++(known104++(known81++known79))) ((known36++(known15++known102))++(known13++(known33++known11))) (fun u=>u∈wires ParkAData.p0) (combine (known118++(known34++known58)) (known104++(known81++known79)) (fun u=>u∈wires ParkAData.p0) (combine known118 (known34++known58) (fun u=>u∈wires ParkAData.p0) known118_support (combine known34 known58 (fun u=>u∈wires ParkAData.p0) known34_support known58_support)) (combine known104 (known81++known79) (fun u=>u∈wires ParkAData.p0) known104_support (combine known81 known79 (fun u=>u∈wires ParkAData.p0) known81_support known79_support))) (combine (known36++(known15++known102)) (known13++(known33++known11)) (fun u=>u∈wires ParkAData.p0) (combine known36 (known15++known102) (fun u=>u∈wires ParkAData.p0) known36_support (combine known15 known102 (fun u=>u∈wires ParkAData.p0) known15_support known102_support)) (combine known13 (known33++known11) (fun u=>u∈wires ParkAData.p0) known13_support (combine known33 known11 (fun u=>u∈wires ParkAData.p0) known33_support known11_support))))))

def inside (ranges:List (Nat×Nat)) (u:Wire):Bool:=
 ranges.any (fun r=>decide (r.1≤u ∧ u<r.1+r.2))
def sites(ranges:List (Nat×Nat)):List Wire:=ranges.flatMap (fun r=>List.range' r.1 r.2)
theorem inside_spec(ranges:List (Nat×Nat)) (u:Wire):inside ranges u=true ↔ u∈sites ranges:=by
 simp [inside,sites,List.mem_flatMap,List.mem_range'_1]
def copyRanges:List (Nat×Nat):=[(4115,256),(4501,256)]
def knownRanges:List (Nat×Nat):=[(2,256),(4373,128),(4757,4),(4762,1),(4764,126)]
private theorem covered {a b : List Wire}
    (h : StairLoan.maskOf a &&& StairLoan.maskOf b = StairLoan.maskOf a) (u : Wire)
    (hu : u ∈ a) : u ∈ b := by
  have ha : (StairLoan.maskOf a).testBit u = true := by
    rw [StairLoan.testBit_maskOf]
    exact decide_eq_true hu
  have both := congrArg (fun v : Nat => v.testBit u) h
  change (StairLoan.maskOf a &&& StairLoan.maskOf b).testBit u = (StairLoan.maskOf a).testBit u at both
  rw [Nat.testBit_and, ha, Bool.true_and] at both
  exact StairLoan.mem_of_maskOf both

theorem known_sites_checked : ((sites knownRanges).all (fun u => known.contains u)) = true := by
  have check : StairLoan.maskOf (sites knownRanges) &&& StairLoan.maskOf known =
      StairLoan.maskOf (sites knownRanges) := by decide +kernel
  exact List.all_eq_true.mpr (fun u hu => List.contains_iff_mem.mpr (covered check u hu))

private abbrev copySrc := (negRot L).src
private abbrev copyDst := L.foldDestination (negRot L)

theorem copy_sites_checked : ((sites copyRanges).all (C163Touch.touched copyW)) = true := by
  have check : StairLoan.maskOf (sites copyRanges) &&& StairLoan.maskOf (copySrc ++ copyDst) =
      StairLoan.maskOf (sites copyRanges) := by decide +kernel
  have len : copySrc.length = copyDst.length := by decide +kernel
  have used : copySrc.isEmpty = false := by decide +kernel
  refine List.all_eq_true.mpr (fun u hu => (C163Touch.touched_spec _ _).mpr ?_)
  change u ∈ wires (copyRegister none copySrc copyDst)
  rw [copyRegister_wires _ _ _ len, used]
  exact List.mem_toFinset.mpr (covered check u hu)

theorem copy_fast (u:Wire) (h:inside copyRanges u=true):u∈wires copyW:=
 (C163Touch.touched_spec _ _).mp (List.all_eq_true.mp copy_sites_checked u ((inside_spec _ _).mp h))
theorem known_fast(u:Wire) (h:inside knownRanges u=true):u∈wires ParkAData.p0:=
 known_support u (List.contains_iff_mem.mp (List.all_eq_true.mp known_sites_checked u ((inside_spec _ _).mp h)))
def cover(u:Wire):Bool:=u==d || u==g || u==4371 || u==4372 || inside copyRanges u || inside knownRanges u
theorem used0:(((ambient.drop 0).take 80).all cover)=true:=by decide +kernel
theorem used1:(((ambient.drop 80).take 80).all cover)=true:=by decide +kernel
theorem used2:(((ambient.drop 160).take 80).all cover)=true:=by decide +kernel
theorem used3:(((ambient.drop 240).take 80).all cover)=true:=by decide +kernel
theorem used4:(((ambient.drop 320).take 80).all cover)=true:=by decide +kernel
theorem used5:(((ambient.drop 400).take 80).all cover)=true:=by decide +kernel
theorem used6:(((ambient.drop 480).take 80).all cover)=true:=by decide +kernel
theorem used7:(((ambient.drop 560).take 80).all cover)=true:=by decide +kernel
theorem used8:(((ambient.drop 640).take 80).all cover)=true:=by decide +kernel
theorem used9:(((ambient.drop 720).take 80).all cover)=true:=by decide +kernel
theorem used10:(((ambient.drop 800).take 80).all cover)=true:=by decide +kernel
theorem used11:(((ambient.drop 880).take 80).all cover)=true:=by decide +kernel
theorem used12:(((ambient.drop 960).take 80).all cover)=true:=by decide +kernel
theorem used13:(((ambient.drop 1040).take 80).all cover)=true:=by decide +kernel
theorem used14:(((ambient.drop 1120).take 80).all cover)=true:=by decide +kernel
theorem used15:(((ambient.drop 1200).take 80).all cover)=true:=by decide +kernel
theorem used16:(((ambient.drop 1280).take 80).all cover)=true:=by decide +kernel
theorem partition:ambient=((ambient.drop 0).take 80) ++ ((ambient.drop 80).take 80) ++ ((ambient.drop 160).take 80) ++ ((ambient.drop 240).take 80) ++ ((ambient.drop 320).take 80) ++ ((ambient.drop 400).take 80) ++ ((ambient.drop 480).take 80) ++ ((ambient.drop 560).take 80) ++ ((ambient.drop 640).take 80) ++ ((ambient.drop 720).take 80) ++ ((ambient.drop 800).take 80) ++ ((ambient.drop 880).take 80) ++ ((ambient.drop 960).take 80) ++ ((ambient.drop 1040).take 80) ++ ((ambient.drop 1120).take 80) ++ ((ambient.drop 1200).take 80) ++ ((ambient.drop 1280).take 80) := by decide +kernel
theorem all_cover:ambient.all cover=true:=by
 rw [partition]
 simp only [List.all_append,used0,used1,used2,used3,used4,used5,used6,used7,used8,used9,used10,used11,used12,used13,used14,used15,used16,Bool.true_and]



end ECDSAAdd.Entrant.C163CoverFast

end

-- C163Low4 component PrefixEq
section
namespace ECDSAAdd.Entrant.C163Middle
open Arithmetic Arithmetic.CuccaroStreamedSquareWideLayout OwnDiagAll12Square
 InverseCarryDevelop ThirdSavedCarryDevelop
set_option autoImplicit false

set_option maxRecDepth 100000
set_option maxHeartbeats 50000000
set_option linter.unusedSimpArgs false
attribute [local irreducible] ECDSAAdd.toffoliCount ECDSAAdd.measurementCount Challenge.gateSlots

theorem prefix_eq (K:CuccaroStreamedSquareWideLayout):
 mixFoldsQTq K false [.inl (negRot K)]=measuredFoldQTq K (negRot K):=by
 simp only [mixFoldsQTq,mixNeg,negRot,Bool.false_eq_true,if_false,mixProgQTq,if_true,List.append_nil]

end ECDSAAdd.Entrant.C163Middle

end

-- C163Low4 component AmbientFine
section
namespace ECDSAAdd.Entrant.C163FineFast
open Arithmetic Arithmetic.CuccaroStreamedSquareWideLayout OwnDiagAll12Square
 InverseCarryDevelop ThirdSavedCarryDevelop FourthASavedCarryDevelop C163Middle
set_option autoImplicit false

set_option maxRecDepth 100000
set_option maxHeartbeats 100000000
set_option linter.unusedSimpArgs false
attribute [local irreducible] ECDSAAdd.wires ECDSAAdd.run List.toFinset

theorem copy_subset (K:CuccaroStreamedSquareWideLayout) (control:Wire):
 wires (copyRegister none (negRot K).src (K.foldDestination (negRot K)))⊆wires (bodyCKTq K control):=by
 intro u hu
 simp only [bodyCKTq,wires_append,Finset.mem_union]
 apply Or.inl
 rw [prefix_eq K]
 simp only [measuredFoldQTq,wires_append,Finset.mem_union]
 exact Or.inl (Or.inl hu)

theorem middle_subset (K:CuccaroStreamedSquareWideLayout) (control:Wire):
 wires (aMiddle K control)⊆wires (bodyCKTq K control):=by
 intro u hu
 simp only [aMiddle,wires_append,Finset.mem_union] at hu
 simp only [bodyCKTq,accFoldQFKTq,wires_append,Finset.mem_union]
 tauto

theorem fill_subset(K:CuccaroStreamedSquareWideLayout) (control:Wire):
 wires (fillInK K (accCItem K))⊆wires (bodyCKTq K control):=by
 intro u hu
 simp only [bodyCKTq,accFoldQFKTq,wires_append,Finset.mem_union]
 exact Or.inr (Or.inl hu)

theorem mask_subset(K:CuccaroStreamedSquareWideLayout) (control:Wire):
 wires (maskedConstant control (accReg K) OwnDiagAll12Square.cFlipK)⊆wires (bodyCKTq K control):=by
 intro u hu
 simp only [bodyCKTq,accFoldQFKTq,wires_append,Finset.mem_union]
 exact Or.inr (Or.inr (Or.inl hu))

theorem g_used:C163Touch.touched (maskedConstant g (accReg L) OwnDiagAll12Square.cFlipK) g=true:=by decide +kernel
theorem top0_used:C163Touch.touched (fillInK L (accCItem L)) 4371=true:=by decide +kernel
theorem top1_used:C163Touch.touched (fillInK L (accCItem L)) 4372=true:=by decide +kernel

theorem ambient_fine:ambient.toFinset⊆insert d (wires (bodyCKTq L g)):=by
 intro u hu
 have hit:=List.all_eq_true.mp C163CoverFast.all_cover u (List.mem_toFinset.mp hu)
 simp only [C163CoverFast.cover,Bool.or_eq_true,beq_iff_eq,List.contains_iff_mem] at hit
 rcases hit with ((((h|h)|h)|h)|h)|h
 · exact Finset.mem_insert.mpr (Or.inl h)
 · subst u
   exact Finset.mem_insert_of_mem (mask_subset L g ((C163Touch.touched_spec _ _).mp g_used))
 · subst u
   exact Finset.mem_insert_of_mem (fill_subset L g ((C163Touch.touched_spec _ _).mp top0_used))
 · subst u
   exact Finset.mem_insert_of_mem (fill_subset L g ((C163Touch.touched_spec _ _).mp top1_used))
 · exact Finset.mem_insert_of_mem (copy_subset L g (C163CoverFast.copy_fast u h))
 · have hm:=C163CoverFast.known_fast u h
   have e:=congrArg ECDSAAdd.wires ParkAStagedProof.input_eq
   have oldMid:u∈wires (aMiddle L g):=e ▸ hm
   exact Finset.mem_insert_of_mem (middle_subset L g oldMid)


end ECDSAAdd.Entrant.C163FineFast

end

-- C163Low4 component Low4Basics
section
open ECDSAAdd
-- Low4 component Math
section
namespace C163Low4Math
set_option maxHeartbeats 4000000

theorem mask_xor (n v : Nat) (hv : v<2^n) :
 (2^n-1) ^^^ v=2^n-1-v := by
 apply Nat.eq_of_testBit_eq
 intro i
 rw [Nat.testBit_xor,Nat.testBit_two_pow_sub_one,
  show 2^n-1-v=2^n-(v+1) by omega,Nat.testBit_two_pow_sub_succ hv]
 by_cases h:i<n
 · simp [h]
 · have hi : n ≤ i := by omega
   have z:v.testBit i=false := Nat.testBit_lt_two_pow (lt_of_lt_of_le hv (Nat.pow_le_pow_right (by decide) hi))
   simp [h,z]

theorem shifted_mask_xor (v : Nat) (hv:v<2^159) :
 (2^163-16) ^^^ (16*v)=2^163-16-16*v := by
 have h := @Nat.shiftLeft_xor_distrib 4 (2^159-1) v
 simp only [Nat.shiftLeft_eq] at h
 have flip : (2^163-16) ^^^ (16*v)=((2^159-1) ^^^ v)*16 := by
  norm_num only [Nat.reducePow,Nat.reduceSub] at h ⊢
  simpa only [Nat.mul_comm] using h.symm
 rw [flip,mask_xor 159 v hv]
 norm_num at hv ⊢
 omega










theorem mask_xor_multiple (v : Nat) (hv:v<2^163) (hz:v%16=0) :
 (2^163-16) ^^^ v=2^163-16-v := by
 have hvq : v/16<2^159 := by norm_num at hv ⊢; omega
 have h := shifted_mask_xor (v/16) hvq
 have e : 16*(v/16)=v := by omega
 simpa only [e] using h

end C163Low4Math
end

-- Low4 component Mask
section
namespace ECDSAAdd.Entrant.C163Low4Facts
open Arithmetic
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000

def Klow : Nat := 2^163-16




theorem sub_mod16 (v : Nat) (hz:v%16=0) : (Klow-v)%16=0 := by
 norm_num [Klow]
 omega

theorem flip_run (r : List Wire) (hlen:r.length=163) (hn:r.Nodup)
 (g : Wire) (hg:g∉r) (s : State) (m : List Bool)
 (hz:regValue r s.basis%16=0) :
 (run (maskedConstant g r Klow) m s).phase=s.phase ∧
 (∀q,q∉r → (run (maskedConstant g r Klow) m s).basis q=s.basis q) ∧
 regValue r (run (maskedConstant g r Klow) m s).basis=
 (if s.basis g then Klow-regValue r s.basis else regValue r s.basis) := by
 have hk:Klow<2^r.length := by rw [hlen];norm_num [Klow]
 have h:=maskedConstant_correct g r Klow hn hg hk s m
 refine ⟨h.1,h.2.1,?_⟩
 rw [h.2.2]
 cases s.basis g
 · simp
 · simp only [if_true]
   rw [Nat.xor_comm]
   exact C163Low4Math.mask_xor_multiple _ (by simpa only [hlen] using regValue_lt r s.basis) hz

end ECDSAAdd.Entrant.C163Low4Facts
end

-- Low4 component Ghost
section
namespace ECDSAAdd.Entrant.C163Low4Ghost
open Arithmetic Arithmetic.CuccaroStreamedSquareWideLayout
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000

def ghosts (L : CuccaroStreamedSquareWideLayout) : List Wire :=
 [L.core.productHigh,L.core.outHigh,L.core.workHigh,L.core.normFlag]
def reg (L : CuccaroStreamedSquareWideLayout) : List Wire := L.core.work.take 163
def ghostAcc (L : CuccaroStreamedSquareWideLayout) : List Wire := ghosts L ++ (reg L).drop 4

theorem ghostAcc_value (L : CuccaroStreamedSquareWideLayout) (hw : L.Widths)
 (b : BasisState) (K : Nat) (hv : regValue (reg L) b=16*K)
 (hz : ∀w∈ghosts L,b w=false) : regValue (ghostAcc L) b=regValue (reg L) b := by
 have len : (reg L).length=163 := by simp [reg,hw.core.work]
 have low : regValue ((reg L).take 4) b=0 := by
  rw [regValue_take_mod _ 4 (by omega) b,hv]
  omega
 have old : regValue (reg L) b=16*regValue ((reg L).drop 4) b := by
  calc
   _=regValue (((reg L).take 4)++(reg L).drop 4) b := by rw [List.take_append_drop]
   _=_ := by rw [regValue_append,low];simp [len]
 have gz : regValue (ghosts L) b=0 := (regValue_zero _ _).mpr hz
 rw [ghostAcc,regValue_append,gz]
 simpa [ghosts] using old.symm

theorem ghostAcc_drop (L : CuccaroStreamedSquareWideLayout) (n : Nat) (hn : 4≤n) :
 (ghostAcc L).drop n = (reg L).drop n := by
 have gl : (ghosts L).length=4 := rfl
 have gd : (ghosts L).drop n=[] := List.drop_eq_nil_of_le (by omega)
 rw [ghostAcc,List.drop_append,gd,List.nil_append,gl,List.drop_drop]
 congr 1
 omega

theorem ghostAcc_take_drop (L : CuccaroStreamedSquareWideLayout) (w n : Nat) (hn : 4≤n) :
 ((ghostAcc L).take w).drop n = ((reg L).take w).drop n := by
 rw [List.drop_take,List.drop_take,ghostAcc_drop L n hn]

theorem ghostAcc_length (L : CuccaroStreamedSquareWideLayout) (hw : L.Widths) :
 (ghostAcc L).length=163 := by simp [ghostAcc,ghosts,reg,hw.core.work]
theorem ghosts_clean (L:CuccaroStreamedSquareWideLayout) (base:BasisState) (hc:L.PairClean base) :
 ∀q∈ghosts L,base q=false := by
 intro q hq
 simp only [ghosts,List.mem_cons,List.not_mem_nil,or_false] at hq
 rcases hq with rfl|rfl|rfl|rfl
 · exact hc.productHigh
 · exact hc.outHigh
 · exact hc.workHigh
 · exact hc.normFlag

theorem ghosts_out_free (L:CuccaroStreamedSquareWideLayout) (hn:L.wires.Nodup) :
 ∀q∈ghosts L,q∉L.core.out := by
 intro q hq
 simp only [ghosts,List.mem_cons,List.not_mem_nil,or_false] at hq
 rcases hq with rfl|rfl|rfl|rfl
 all_goals exact (L.pairAuxAway hn _ (by simp)).2
theorem ghostAcc_zero (L:CuccaroStreamedSquareWideLayout) (base:BasisState) (hc:L.PairClean base) :
 regValue (ghostAcc L) base=0 := by
 apply (regValue_zero _ _).mpr
 intro q hq
 rcases List.mem_append.mp hq with hq|hq
 · exact ghosts_clean L base hc q hq
 · exact (regValue_zero _ _).mp hc.work q (List.mem_of_mem_take (List.mem_of_mem_drop hq))
theorem ghosts_work_free (L:CuccaroStreamedSquareWideLayout) (hn:L.wires.Nodup) :
 ∀q∈ghosts L,q∉L.core.work := by
 intro q hq bad
 have parent:=List.nodup_iff_count_le_one.mp hn q
 have work:=List.count_pos_iff.mpr bad
 have flag:=List.count_pos_iff.mpr hq
 simp only [ghosts,List.count_cons,List.count_nil] at flag
 simp only [CuccaroStreamedSquareWideLayout.wires,CuccaroStreamedSquareLayout.wires,
  List.count_cons,List.count_append,List.count_nil] at parent
 omega


end ECDSAAdd.Entrant.C163Low4Ghost
end

-- Low4 component Domains
section
namespace ECDSAAdd.Entrant.C163Low4Domains
open Arithmetic Arithmetic.CuccaroStreamedSquareWideLayout C163Low4Ghost

set_option maxRecDepth 100000
set_option maxHeartbeats 50000000

def smallPad (L:CuccaroStreamedSquareWideLayout) : List Wire := (L.foldPad.drop 160).take 33

theorem small_domain_nodup (L:CuccaroStreamedSquareWideLayout) (hn:L.wires.Nodup) :
 (L.core.cin::(C163Fold.src L++ghostAcc L++smallPad L++accBank L)).Nodup := by
 apply List.nodup_iff_count_le_one.mpr
 intro w
 have parent:=List.nodup_iff_count_le_one.mp hn w
 have src:(C163Fold.src L).count w≤L.core.product.count w :=
  (List.drop_sublist 128 L.core.product).count_le w
 have work:((reg L).drop 4).count w≤L.core.work.count w :=
  ((List.drop_sublist 4 (L.core.work.take 163)).trans (List.take_sublist 163 L.core.work)).count_le w
 have ps : (L.foldPad.take 160++(L.foldPad.drop 160).take 33).Sublist L.foldPad := by
  have h:=(List.Sublist.refl (L.foldPad.take 160)).append (List.take_sublist 33 (L.foldPad.drop 160))
  rwa [List.take_append_drop] at h
 have pb:=ps.count_le w
 simp only [List.count_append] at pb
 change (accBank L).count w+(smallPad L).count w≤L.foldPad.count w at pb
 simp only [CuccaroStreamedSquareWideLayout.wires,CuccaroStreamedSquareLayout.wires,foldPad,
  List.count_cons,List.count_append,List.count_nil] at parent pb
 simp only [ghostAcc,ghosts,List.count_cons,List.count_append,List.count_nil]
 omega


























end ECDSAAdd.Entrant.C163Low4Domains
end


end

-- C163Low4 component Low4Structural
section
section
namespace ECDSAAdd.Entrant.C163Low4StructuralBase
open Arithmetic Arithmetic.CuccaroStreamedSquareWideLayout C163Low4Ghost
set_option maxHeartbeats 4000000






















end ECDSAAdd.Entrant.C163Low4StructuralBase
end

-- Low4 component Structural
section
namespace ECDSAAdd.Entrant.C163Low4Structural
open Arithmetic Arithmetic.CuccaroStreamedSquareWideLayout C163Low4Ghost

set_option maxRecDepth 100000
set_option maxHeartbeats 50000000
set_option linter.unusedSimpArgs false

-- Uses the retained ghost-register structural technique from LowAccCarry.lean.
theorem ty (L:CuccaroStreamedSquareWideLayout) (src:List Wire) (neg:Bool) (n:Nat) (hn:4≤n) :
 Acc.ty (ghostAcc L) (Acc.earlyTerm src neg n)=Acc.ty (C163Fold.acc L) (Acc.earlyTerm src neg n) := by
 change (ghostAcc L).drop n=(reg L).drop n
 exact ghostAcc_drop L n hn

theorem ty_take (L:CuccaroStreamedSquareWideLayout) (src:List Wire) (neg:Bool) (w n:Nat) (hn:4≤n) :
 Acc.ty ((ghostAcc L).take w) (Acc.earlyTerm src neg n)=Acc.ty ((C163Fold.acc L).take w) (Acc.earlyTerm src neg n) := by
 change ((ghostAcc L).take w).drop n=((reg L).take w).drop n
 exact ghostAcc_take_drop L w n hn

theorem build_eq (L:CuccaroStreamedSquareWideLayout) (Z bank src:List Wire) (cin:Wire) :
 C163NarrowAcc.build8 (ghostAcc L) Z bank cin src=C163NarrowAcc.build8 (C163Fold.acc L) Z bank cin src := by
 simp only [C163NarrowAcc.build8,C163NarrowAcc.pre8,CodexNarrowSub.accSub,Acc.seedOp,Acc.op]
 rw [ty L src false 4 (by decide),ty_take L src false 141 10 (by decide),
  ty_take L src true 141 6 (by decide),ty_take L src false 163 32 (by decide)]

theorem unbuild_eq (L:CuccaroStreamedSquareWideLayout) (Z bank src:List Wire) (cin:Wire) :
 C163SourceAdd.unbuild (ghostAcc L) Z bank cin src=C163SourceAdd.unbuild (C163Fold.acc L) Z bank cin src := by
 simp only [C163SourceAdd.unbuild,CodexKnownOnesTail.accSub,C163SourceAdd.add,C163SourceTail.tail,Acc.seedOp]
 rw [ty_take L src false 163 32 (by decide),ghostAcc_take_drop L 141 6 (by decide),
  ghostAcc_take_drop L 141 10 (by decide),ty L src false 4 (by decide)]
 all_goals rfl

















end ECDSAAdd.Entrant.C163Low4Structural
end


end

-- C163Low4 component Low4Input
section
section
namespace ECDSAAdd.Entrant.C163Low4Facts
open Arithmetic Arithmetic.CuccaroStreamedSquareWideLayout

set_option maxRecDepth 100000
set_option maxHeartbeats 500000000
set_option linter.unusedSimpArgs false
def acc163 := C163Fold.acc

def trimMasks (P:Program) : Program :=
 P.filter (fun i => decide (i≠.CX 4113 4501 ∧ i≠.CX 4113 4502 ∧ i≠.CX 4113 4503 ∧
  i≠.CX 4113 4504))
def pLow := trimMasks ParkAData.p0
def middleLow (L:CuccaroStreamedSquareWideLayout) (g:Wire) : Program :=
 maskedConstant g (acc163 L) Klow++(qprogTq L.measuredCore SquareReduction.p++maskedConstant g (acc163 L) Klow)

theorem trimMasks_append (P Q : Program) :
 trimMasks (P++Q)=trimMasks P++trimMasks Q := List.filter_append P Q

theorem trimMasks_eq (P : Program) (hg : 4113∉wires P) : trimMasks P=P := by
 induction P with
 | nil => rfl
 | cons i P ih =>
   have hgi : 4113∉i.wires := fun h => hg (Finset.mem_union_left _ h)
   have hgp : 4113∉wires P := fun h => hg (Finset.mem_union_right _ h)
   have neq (w : Wire) : i≠.CX 4113 w := by
    intro e;subst i;exact hgi (by simp [Instr.wires])
   have keep : decide (i≠.CX 4113 4501 ∧ i≠.CX 4113 4502 ∧ i≠.CX 4113 4503 ∧
    i≠.CX 4113 4504)=true := by simp [neq]
   simp only [trimMasks,List.filter_cons,keep,ite_true]
   exact congrArg (List.cons i) (ih hgp)

set_option maxRecDepth 100000
set_option maxHeartbeats 500000000

theorem trim_mask :
 trimMasks (maskedConstant C163Middle.g (accReg C163Middle.L)
   OwnDiagAll12Square.cFlipK)=maskedConstant C163Middle.g (acc163 C163Middle.L) Klow := by
 rfl

theorem trim_core_general (K : MeasuredCanonicalModLayout) (p : Nat)
 (free : 4113∉K.wires.toFinset) : trimMasks (qprogTq K p)=qprogTq K p :=
 trimMasks_eq (qprogTq K p) (fun h => free (QCore.qprog_supportTq K p h))

theorem trim_core : trimMasks (qprogTq C163Middle.L.measuredCore SquareReduction.p)=
 qprogTq C163Middle.L.measuredCore SquareReduction.p := by
 have freeList : 4113∉C163Middle.L.measuredCore.wires := by decide
 have freeSet : 4113∉C163Middle.L.measuredCore.wires.toFinset := by
  simpa only [List.mem_toFinset] using freeList
 exact trim_core_general C163Middle.L.measuredCore SquareReduction.p freeSet

theorem input_eq : pLow=middleLow C163Middle.L C163Middle.g := by
 let A := maskedConstant C163Middle.g (accReg C163Middle.L) OwnDiagAll12Square.cFlipK
 let Q := qprogTq C163Middle.L.measuredCore SquareReduction.p
 let N := maskedConstant C163Middle.g (acc163 C163Middle.L) Klow
 calc
  pLow=trimMasks (InverseCarryDevelop.aMiddle C163Middle.L C163Middle.g) :=
   congrArg trimMasks ParkAStagedProof.input_eq
  _ = trimMasks A++(trimMasks Q++trimMasks A) :=
   (trimMasks_append A (Q++A)).trans
    (congrArg (fun t => trimMasks A++t) (trimMasks_append Q A))
  _ = N++(Q++N) :=
   congrArg₂ (fun (P R : Program) => P++R) trim_mask
    (congrArg₂ (fun (P R : Program) => P++R) trim_core trim_mask)
  _ = middleLow C163Middle.L C163Middle.g := rfl



end ECDSAAdd.Entrant.C163Low4Facts
end


end

-- C163Low4 component Low4Middle
section
namespace ECDSAAdd.Entrant.C163Low4Middle
open Arithmetic Arithmetic.CuccaroStreamedSquareWideLayout
set_option autoImplicit false

set_option maxRecDepth 100000
set_option maxHeartbeats 100000000
abbrev L:=C163Middle.L
abbrev g:=C163Middle.g
abbrev acc:=C163Middle.acc
abbrev pad:=C163Middle.pad
abbrev bank:=C163Middle.bank
abbrev src:=C163Middle.src
abbrev q:=C163Middle.q
abbrev r:=C163Middle.r
abbrev p:=C163Middle.p
abbrev d:=C163Middle.d
abbrev hs:=C163Middle.hs++L.core.work.take 4

def middle:Program:=C163Middle.topIn++(C163Low4Facts.middleLow L g++C163Middle.topOut)
def literal:Program:=C163Middle.topIn++(C163Low4Facts.pLow++C163Middle.topOut)
theorem input_eq:literal=middle:=
 congrArg (fun P:Program=>C163Middle.topIn++(P++C163Middle.topOut)) C163Low4Facts.input_eq

/-- replay relief (odd-word): the first ZeroSet compile on `owCompile`. -/
theorem compiled_specials_fast:(ZeroSetDevelop.owCompile (ZeroSetDevelop.owMask [q,r]) literal).isSome=true:=by
 decide +kernel
theorem compiled_specials:(ZeroSetDevelop.compileS? [q,r] literal).isSome=true:=by
 have h := compiled_specials_fast
 rw [ZeroSetDevelop.owCompile_eq [q,r] _ (ZeroSetDevelop.owMask_testBit _)] at h
 simpa using h
def specialChecked:ZeroSetDevelop.CheckedS [q,r] literal:=
 (ZeroSetDevelop.compileS? [q,r] literal).get compiled_specials
theorem specialChecked_fast :
    ZeroSetDevelop.owCompile (ZeroSetDevelop.owMask [q,r]) literal = some specialChecked.out := by
 rw [ZeroSetDevelop.owCompile_eq [q,r] _ (ZeroSetDevelop.owMask_testBit _)]
 rw [show some specialChecked.out = (some specialChecked).map ZeroSetDevelop.CheckedS.out from rfl]
 rw [show specialChecked = (ZeroSetDevelop.compileS? [q,r] literal).get compiled_specials from rfl, Option.some_get]
attribute [local irreducible] specialChecked

theorem special_cert:ZeroSetDevelop.SRewrites [q,r] middle specialChecked.out:=
 Eq.mp (congrArg (fun P:Program=>ZeroSetDevelop.SRewrites [q,r] P specialChecked.out) input_eq) specialChecked.proof

end ECDSAAdd.Entrant.C163Low4Middle

end

-- C163Low4 component Low4Bank

-- D1 (gate margin): output literal of compileS? hs specialChecked.out; moved verbatim from KnownZeroArithmetic (same names).
section
open ECDSAAdd ECDSAAdd.Entrant
namespace ECDSAAdd.Entrant.KnownCMidStaged
set_option autoImplicit false
set_option maxRecDepth 100000

def block0:Program:=[
.CX 4371 4629,
.CX 4371 4760,
.CCX 4629 4760 4373,
.CX 4371 4373,
.CX 4371 4760,
.CX 4371 4629,
.CX 4372 4630,
.CX 4372 4373,
.CCX 4630 4373 4374,
.CX 4372 4374,
.CX 4372 4373,
.CX 4372 4630,
.CX 4796 4631,
.CX 4796 4374,
.CCX 4631 4374 4375,
.CX 4796 4375,
.CX 4796 4374,
.CX 4796 4631,
.CX 4797 4632,
.CX 4797 4375,
.CCX 4632 4375 4376,
.CX 4797 4376,
.CX 4797 4375,
.CX 4797 4632,
.CX 4798 4633,
.CX 4798 4376,
.CCX 4633 4376 4377,
.CX 4798 4377,
.CX 4798 4376,
.CX 4798 4633,
.CX 4799 4634,
.CX 4799 4377,
.CCX 4634 4377 4378,
.CX 4799 4378,
.CX 4799 4377,
.CX 4799 4634,
.CX 4800 4635,
.CX 4800 4378,
.CCX 4635 4378 4379,
.CX 4800 4379,
.CX 4800 4378,
.CX 4800 4635,
.CX 4801 4636,
.CX 4801 4379,
.CCX 4636 4379 4380,
.CX 4801 4380,
.CX 4801 4379,
.CX 4801 4636,
.CX 4802 4637,
.CX 4802 4380,
.CCX 4637 4380 4381,
.CX 4802 4381,
.CX 4802 4380,
.CX 4802 4637,
.CX 4803 4638,
.CX 4803 4381,
.CCX 4638 4381 4382,
.CX 4803 4382,
.CX 4803 4381,
.CX 4803 4638,
.CX 4804 4639,
.CX 4804 4382,
.CCX 4639 4382 4383,
.CX 4804 4383,
.CX 4804 4382,
.CX 4804 4639,
.CX 4805 4640,
.CX 4805 4383,
.CCX 4640 4383 4384,
.CX 4805 4384,
.CX 4805 4383,
.CX 4805 4640,
.CX 4806 4641,
.CX 4806 4384,
.CCX 4641 4384 4385,
.CX 4806 4385,
.CX 4806 4384,
.CX 4806 4641,
.CX 4807 4642,
.CX 4807 4385,
.CCX 4642 4385 4386,
.CX 4807 4386,
.CX 4807 4385,
.CX 4807 4642,
.CX 4808 4643,
.CX 4808 4386,
.CCX 4643 4386 4387,
.CX 4808 4387,
.CX 4808 4386,
.CX 4808 4643,
.CX 4809 4644,
.CX 4809 4387,
.CCX 4644 4387 4388,
.CX 4809 4388,
.CX 4809 4387,
.CX 4809 4644,
.CX 4810 4645,
.CX 4810 4388,
.CCX 4645 4388 4389,
.CX 4810 4389,
.CX 4810 4388,
.CX 4810 4645,
.CX 4811 4646,
.CX 4811 4389,
.CCX 4646 4389 4390,
.CX 4811 4390,
.CX 4811 4389,
.CX 4811 4646,
.CX 4812 4647,
.CX 4812 4390,
.CCX 4647 4390 4391,
.CX 4812 4391,
.CX 4812 4390,
.CX 4812 4647,
.CX 4813 4648,
.CX 4813 4391,
.CCX 4648 4391 4392,
.CX 4813 4392,
.CX 4813 4391,
.CX 4813 4648,
.CX 4814 4649,
.CX 4814 4392,
.CCX 4649 4392 4393,
.CX 4814 4393,
.CX 4814 4392,
.CX 4814 4649
]
def block1:Program:=[
.CX 4815 4650,
.CX 4815 4393,
.CCX 4650 4393 4394,
.CX 4815 4394,
.CX 4815 4393,
.CX 4815 4650,
.CX 4816 4651,
.CX 4816 4394,
.CCX 4651 4394 4395,
.CX 4816 4395,
.CX 4816 4394,
.CX 4816 4651,
.CX 4817 4652,
.CX 4817 4395,
.CCX 4652 4395 4396,
.CX 4817 4396,
.CX 4817 4395,
.CX 4817 4652,
.CX 4818 4653,
.CX 4818 4396,
.CCX 4653 4396 4397,
.CX 4818 4397,
.CX 4818 4396,
.CX 4818 4653,
.CX 4819 4654,
.CX 4819 4397,
.CCX 4654 4397 4398,
.CX 4819 4398,
.CX 4819 4397,
.CX 4819 4654,
.CX 4820 4655,
.CX 4820 4398,
.CCX 4655 4398 4399,
.CX 4820 4399,
.CX 4820 4398,
.CX 4820 4655,
.CX 4821 4656,
.CX 4821 4399,
.CCX 4656 4399 4400,
.CX 4821 4400,
.CX 4821 4399,
.CX 4821 4656,
.CX 4822 4657,
.CX 4822 4400,
.CCX 4657 4400 4401,
.CX 4822 4401,
.CX 4822 4400,
.CX 4822 4657,
.CX 4823 4658,
.CX 4823 4401,
.CCX 4658 4401 4402,
.CX 4823 4402,
.CX 4823 4401,
.CX 4823 4658,
.CX 4824 4659,
.CX 4824 4402,
.CCX 4659 4402 4403,
.CX 4824 4403,
.CX 4824 4402,
.CX 4824 4659,
.CX 4825 4660,
.CX 4825 4403,
.CCX 4660 4403 4404,
.CX 4825 4404,
.CX 4825 4403,
.CX 4825 4660,
.CX 4826 4661,
.CX 4826 4404,
.CCX 4661 4404 4405,
.CX 4826 4405,
.CX 4826 4404,
.CX 4826 4661,
.CX 4827 4662,
.CX 4827 4405,
.CCX 4662 4405 4406,
.CX 4827 4406,
.CX 4827 4405,
.CX 4827 4662,
.CX 4828 4663,
.CX 4406 4663,
.measureX 4406 [] [.CZ 4827 4662,.CZ 4827 4405,.CZ 4662 4405],
.CX 4827 4662,
.CX 4405 4662,
.measureX 4405 [] [.CZ 4826 4661,.CZ 4826 4404,.CZ 4661 4404],
.CX 4826 4661,
.CX 4404 4661,
.measureX 4404 [] [.CZ 4825 4660,.CZ 4825 4403,.CZ 4660 4403],
.CX 4825 4660,
.CX 4403 4660,
.measureX 4403 [] [.CZ 4824 4659,.CZ 4824 4402,.CZ 4659 4402],
.CX 4824 4659,
.CX 4402 4659,
.measureX 4402 [] [.CZ 4823 4658,.CZ 4823 4401,.CZ 4658 4401],
.CX 4823 4658,
.CX 4401 4658,
.measureX 4401 [] [.CZ 4822 4657,.CZ 4822 4400,.CZ 4657 4400],
.CX 4822 4657,
.CX 4400 4657,
.measureX 4400 [] [.CZ 4821 4656,.CZ 4821 4399,.CZ 4656 4399],
.CX 4821 4656,
.CX 4399 4656,
.measureX 4399 [] [.CZ 4820 4655,.CZ 4820 4398,.CZ 4655 4398],
.CX 4820 4655,
.CX 4398 4655,
.measureX 4398 [] [.CZ 4819 4654,.CZ 4819 4397,.CZ 4654 4397],
.CX 4819 4654,
.CX 4397 4654,
.measureX 4397 [] [.CZ 4818 4653,.CZ 4818 4396,.CZ 4653 4396],
.CX 4818 4653,
.CX 4396 4653,
.measureX 4396 [] [.CZ 4817 4652,.CZ 4817 4395,.CZ 4652 4395],
.CX 4817 4652,
.CX 4395 4652,
.measureX 4395 [] [.CZ 4816 4651,.CZ 4816 4394,.CZ 4651 4394],
.CX 4816 4651,
.CX 4394 4651,
.measureX 4394 [] [.CZ 4815 4650,.CZ 4815 4393,.CZ 4650 4393],
.CX 4815 4650,
.CX 4393 4650,
.measureX 4393 [] [.CZ 4814 4649,.CZ 4814 4392,.CZ 4649 4392],
.CX 4814 4649,
.CX 4392 4649,
.measureX 4392 [] [.CZ 4813 4648,.CZ 4813 4391,.CZ 4648 4391],
.CX 4813 4648,
.CX 4391 4648,
.measureX 4391 [] [.CZ 4812 4647,.CZ 4812 4390,.CZ 4647 4390],
.CX 4812 4647,
.CX 4390 4647
]
def block2:Program:=[
.measureX 4390 [] [.CZ 4811 4646,.CZ 4811 4389,.CZ 4646 4389],
.CX 4811 4646,
.CX 4389 4646,
.measureX 4389 [] [.CZ 4810 4645,.CZ 4810 4388,.CZ 4645 4388],
.CX 4810 4645,
.CX 4388 4645,
.measureX 4388 [] [.CZ 4809 4644,.CZ 4809 4387,.CZ 4644 4387],
.CX 4809 4644,
.CX 4387 4644,
.measureX 4387 [] [.CZ 4808 4643,.CZ 4808 4386,.CZ 4643 4386],
.CX 4808 4643,
.CX 4386 4643,
.measureX 4386 [] [.CZ 4807 4642,.CZ 4807 4385,.CZ 4642 4385],
.CX 4807 4642,
.CX 4385 4642,
.measureX 4385 [] [.CZ 4806 4641,.CZ 4806 4384,.CZ 4641 4384],
.CX 4806 4641,
.CX 4384 4641,
.measureX 4384 [] [.CZ 4805 4640,.CZ 4805 4383,.CZ 4640 4383],
.CX 4805 4640,
.CX 4383 4640,
.measureX 4383 [] [.CZ 4804 4639,.CZ 4804 4382,.CZ 4639 4382],
.CX 4804 4639,
.CX 4382 4639,
.measureX 4382 [] [.CZ 4803 4638,.CZ 4803 4381,.CZ 4638 4381],
.CX 4803 4638,
.CX 4381 4638,
.measureX 4381 [] [.CZ 4802 4637,.CZ 4802 4380,.CZ 4637 4380],
.CX 4802 4637,
.CX 4380 4637,
.measureX 4380 [] [.CZ 4801 4636,.CZ 4801 4379,.CZ 4636 4379],
.CX 4801 4636,
.CX 4379 4636,
.measureX 4379 [] [.CZ 4800 4635,.CZ 4800 4378,.CZ 4635 4378],
.CX 4800 4635,
.CX 4378 4635,
.measureX 4378 [] [.CZ 4799 4634,.CZ 4799 4377,.CZ 4634 4377],
.CX 4799 4634,
.CX 4377 4634,
.measureX 4377 [] [.CZ 4798 4633,.CZ 4798 4376,.CZ 4633 4376],
.CX 4798 4633,
.CX 4376 4633,
.measureX 4376 [] [.CZ 4797 4632,.CZ 4797 4375,.CZ 4632 4375],
.CX 4797 4632,
.CX 4375 4632,
.measureX 4375 [] [.CZ 4796 4631,.CZ 4796 4374,.CZ 4631 4374],
.CX 4796 4631,
.CX 4374 4631,
.measureX 4374 [] [.CZ 4372 4630,.CZ 4372 4373,.CZ 4630 4373],
.CX 4372 4630,
.CX 4373 4630,
.measureX 4373 [] [.CZ 4371 4629,.CZ 4371 4760,.CZ 4629 4760],
.CX 4371 4629,
.CX 4760 4629,
.CX 4113 4505,
.CX 4113 4506,
.CX 4113 4507,
.CX 4113 4508,
.CX 4113 4509,
.CX 4113 4510,
.CX 4113 4511,
.CX 4113 4512,
.CX 4113 4513,
.CX 4113 4514,
.CX 4113 4515,
.CX 4113 4516,
.CX 4113 4517,
.CX 4113 4518,
.CX 4113 4519,
.CX 4113 4520,
.CX 4113 4521,
.CX 4113 4522,
.CX 4113 4523,
.CX 4113 4524,
.CX 4113 4525,
.CX 4113 4526,
.CX 4113 4527,
.CX 4113 4528,
.CX 4113 4529,
.CX 4113 4530,
.CX 4113 4531,
.CX 4113 4532,
.CX 4113 4533,
.CX 4113 4534,
.CX 4113 4535,
.CX 4113 4536,
.CX 4113 4537,
.CX 4113 4538,
.CX 4113 4539,
.CX 4113 4540,
.CX 4113 4541,
.CX 4113 4542,
.CX 4113 4543,
.CX 4113 4544,
.CX 4113 4545,
.CX 4113 4546,
.CX 4113 4547,
.CX 4113 4548,
.CX 4113 4549,
.CX 4113 4550,
.CX 4113 4551,
.CX 4113 4552,
.CX 4113 4553,
.CX 4113 4554,
.CX 4113 4555,
.CX 4113 4556,
.CX 4113 4557,
.CX 4113 4558,
.CX 4113 4559,
.CX 4113 4560,
.CX 4113 4561,
.CX 4113 4562,
.CX 4113 4563,
.CX 4113 4564,
.CX 4113 4565,
.CX 4113 4566,
.CX 4113 4567,
.CX 4113 4568,
.CX 4113 4569,
.CX 4113 4570,
.CX 4113 4571,
.CX 4113 4572,
.CX 4113 4573,
.CX 4113 4574,
.CX 4113 4575,
.CX 4113 4576,
.CX 4113 4577,
.CX 4113 4578
]
def block3:Program:=[
.CX 4113 4579,
.CX 4113 4580,
.CX 4113 4581,
.CX 4113 4582,
.CX 4113 4583,
.CX 4113 4584,
.CX 4113 4585,
.CX 4113 4586,
.CX 4113 4587,
.CX 4113 4588,
.CX 4113 4589,
.CX 4113 4590,
.CX 4113 4591,
.CX 4113 4592,
.CX 4113 4593,
.CX 4113 4594,
.CX 4113 4595,
.CX 4113 4596,
.CX 4113 4597,
.CX 4113 4598,
.CX 4113 4599,
.CX 4113 4600,
.CX 4113 4601,
.CX 4113 4602,
.CX 4113 4603,
.CX 4113 4604,
.CX 4113 4605,
.CX 4113 4606,
.CX 4113 4607,
.CX 4113 4608,
.CX 4113 4609,
.CX 4113 4610,
.CX 4113 4611,
.CX 4113 4612,
.CX 4113 4613,
.CX 4113 4614,
.CX 4113 4615,
.CX 4113 4616,
.CX 4113 4617,
.CX 4113 4618,
.CX 4113 4619,
.CX 4113 4620,
.CX 4113 4621,
.CX 4113 4622,
.CX 4113 4623,
.CX 4113 4624,
.CX 4113 4625,
.CX 4113 4626,
.CX 4113 4627,
.CX 4113 4628,
.CX 4113 4629,
.CX 4113 4630,
.CX 4113 4631,
.CX 4113 4632,
.CX 4113 4633,
.CX 4113 4634,
.CX 4113 4635,
.CX 4113 4636,
.CX 4113 4637,
.CX 4113 4638,
.CX 4113 4639,
.CX 4113 4640,
.CX 4113 4641,
.CX 4113 4642,
.CX 4113 4643,
.CX 4113 4644,
.CX 4113 4645,
.CX 4113 4646,
.CX 4113 4647,
.CX 4113 4648,
.CX 4113 4649,
.CX 4113 4650,
.CX 4113 4651,
.CX 4113 4652,
.CX 4113 4653,
.CX 4113 4654,
.CX 4113 4655,
.CX 4113 4656,
.CX 4113 4657,
.CX 4113 4658,
.CX 4113 4659,
.CX 4113 4660,
.CX 4113 4661,
.CX 4113 4662,
.CX 4113 4663,
.X 2,
.X 3,
.X 4,
.X 5,
.X 6,
.X 7,
.X 8,
.X 9,
.X 10,
.X 11,
.X 12,
.X 13,
.X 14,
.X 15,
.X 16,
.X 17,
.X 18,
.X 19,
.X 20,
.X 21,
.X 22,
.X 23,
.X 24,
.X 25,
.X 26,
.X 27,
.X 28,
.X 29,
.X 30,
.X 31,
.X 32,
.X 33,
.X 34,
.X 35,
.X 36,
.X 37,
.X 38,
.X 39,
.X 40,
.X 41,
.X 42,
.X 43,
.X 44
]
def block4:Program:=[
.X 45,
.X 46,
.X 47,
.X 48,
.X 49,
.X 50,
.X 51,
.X 52,
.X 53,
.X 54,
.X 55,
.X 56,
.X 57,
.X 58,
.X 59,
.X 60,
.X 61,
.X 62,
.X 63,
.X 64,
.X 65,
.X 66,
.X 67,
.X 68,
.X 69,
.X 70,
.X 71,
.X 72,
.X 73,
.X 74,
.X 75,
.X 76,
.X 77,
.X 78,
.X 79,
.X 80,
.X 81,
.X 82,
.X 83,
.X 84,
.X 85,
.X 86,
.X 87,
.X 88,
.X 89,
.X 90,
.X 91,
.X 92,
.X 93,
.X 94,
.X 95,
.X 96,
.X 97,
.X 98,
.X 99,
.X 100,
.X 101,
.X 102,
.X 103,
.X 104,
.X 105,
.X 106,
.X 107,
.X 108,
.X 109,
.X 110,
.X 111,
.X 112,
.X 113,
.X 114,
.X 115,
.X 116,
.X 117,
.X 118,
.X 119,
.X 120,
.X 121,
.X 122,
.X 123,
.X 124,
.X 125,
.X 126,
.X 127,
.X 128,
.X 129,
.X 130,
.X 131,
.X 132,
.X 133,
.X 134,
.X 135,
.X 136,
.X 137,
.X 138,
.X 139,
.X 140,
.X 141,
.X 142,
.X 143,
.X 144,
.X 145,
.X 146,
.X 147,
.X 148,
.X 149,
.X 150,
.X 151,
.X 152,
.X 153,
.X 154,
.X 155,
.X 156,
.X 157,
.X 158,
.X 159,
.X 160,
.X 161,
.X 162,
.X 163,
.X 164,
.X 165,
.X 166,
.X 167,
.X 168,
.X 169,
.X 170,
.X 171,
.X 172
]
def block5:Program:=[
.X 173,
.X 174,
.X 175,
.X 176,
.X 177,
.X 178,
.X 179,
.X 180,
.X 181,
.X 182,
.X 183,
.X 184,
.X 185,
.X 186,
.X 187,
.X 188,
.X 189,
.X 190,
.X 191,
.X 192,
.X 193,
.X 194,
.X 195,
.X 196,
.X 197,
.X 198,
.X 199,
.X 200,
.X 201,
.X 202,
.X 203,
.X 204,
.X 205,
.X 206,
.X 207,
.X 208,
.X 209,
.X 210,
.X 211,
.X 212,
.X 213,
.X 214,
.X 215,
.X 216,
.X 217,
.X 218,
.X 219,
.X 220,
.X 221,
.X 222,
.X 223,
.X 224,
.X 225,
.X 226,
.X 227,
.X 228,
.X 229,
.X 230,
.X 231,
.X 232,
.X 233,
.X 234,
.X 235,
.X 236,
.X 237,
.X 238,
.X 239,
.X 240,
.X 241,
.X 242,
.X 243,
.X 244,
.X 245,
.X 246,
.X 247,
.X 248,
.X 249,
.X 250,
.X 251,
.X 252,
.X 253,
.X 254,
.X 255,
.X 256,
.X 257,
.CCX 2 4760 4373,
.CCX 3 4373 4374,
.CCX 4 4374 4375,
.CCX 5 4375 4376,
.CX 4505 6,
.CX 4505 4376,
.CCX 6 4376 4377,
.CX 4505 4377,
.CX 4505 4376,
.CX 4505 6,
.CX 4506 7,
.CX 4506 4377,
.CCX 7 4377 4378,
.CX 4506 4378,
.CX 4506 4377,
.CX 4506 7,
.CX 4507 8,
.CX 4507 4378,
.CCX 8 4378 4379,
.CX 4507 4379,
.CX 4507 4378,
.CX 4507 8,
.CX 4508 9,
.CX 4508 4379,
.CCX 9 4379 4380,
.CX 4508 4380,
.CX 4508 4379,
.CX 4508 9,
.CX 4509 10,
.CX 4509 4380,
.CCX 10 4380 4381,
.CX 4509 4381,
.CX 4509 4380,
.CX 4509 10,
.CX 4510 11,
.CX 4510 4381,
.CCX 11 4381 4382,
.CX 4510 4382,
.CX 4510 4381,
.CX 4510 11
]
def block6:Program:=[
.CX 4511 12,
.CX 4511 4382,
.CCX 12 4382 4383,
.CX 4511 4383,
.CX 4511 4382,
.CX 4511 12,
.CX 4512 13,
.CX 4512 4383,
.CCX 13 4383 4384,
.CX 4512 4384,
.CX 4512 4383,
.CX 4512 13,
.CX 4513 14,
.CX 4513 4384,
.CCX 14 4384 4385,
.CX 4513 4385,
.CX 4513 4384,
.CX 4513 14,
.CX 4514 15,
.CX 4514 4385,
.CCX 15 4385 4386,
.CX 4514 4386,
.CX 4514 4385,
.CX 4514 15,
.CX 4515 16,
.CX 4515 4386,
.CCX 16 4386 4387,
.CX 4515 4387,
.CX 4515 4386,
.CX 4515 16,
.CX 4516 17,
.CX 4516 4387,
.CCX 17 4387 4388,
.CX 4516 4388,
.CX 4516 4387,
.CX 4516 17,
.CX 4517 18,
.CX 4517 4388,
.CCX 18 4388 4389,
.CX 4517 4389,
.CX 4517 4388,
.CX 4517 18,
.CX 4518 19,
.CX 4518 4389,
.CCX 19 4389 4390,
.CX 4518 4390,
.CX 4518 4389,
.CX 4518 19,
.CX 4519 20,
.CX 4519 4390,
.CCX 20 4390 4391,
.CX 4519 4391,
.CX 4519 4390,
.CX 4519 20,
.CX 4520 21,
.CX 4520 4391,
.CCX 21 4391 4392,
.CX 4520 4392,
.CX 4520 4391,
.CX 4520 21,
.CX 4521 22,
.CX 4521 4392,
.CCX 22 4392 4393,
.CX 4521 4393,
.CX 4521 4392,
.CX 4521 22,
.CX 4522 23,
.CX 4522 4393,
.CCX 23 4393 4394,
.CX 4522 4394,
.CX 4522 4393,
.CX 4522 23,
.CX 4523 24,
.CX 4523 4394,
.CCX 24 4394 4395,
.CX 4523 4395,
.CX 4523 4394,
.CX 4523 24,
.CX 4524 25,
.CX 4524 4395,
.CCX 25 4395 4396,
.CX 4524 4396,
.CX 4524 4395,
.CX 4524 25,
.CX 4525 26,
.CX 4525 4396,
.CCX 26 4396 4397,
.CX 4525 4397,
.CX 4525 4396,
.CX 4525 26,
.CX 4526 27,
.CX 4526 4397,
.CCX 27 4397 4398,
.CX 4526 4398,
.CX 4526 4397,
.CX 4526 27,
.CX 4527 28,
.CX 4527 4398,
.CCX 28 4398 4399,
.CX 4527 4399,
.CX 4527 4398,
.CX 4527 28,
.CX 4528 29,
.CX 4528 4399,
.CCX 29 4399 4400,
.CX 4528 4400,
.CX 4528 4399,
.CX 4528 29,
.CX 4529 30,
.CX 4529 4400,
.CCX 30 4400 4401,
.CX 4529 4401,
.CX 4529 4400,
.CX 4529 30,
.CX 4530 31,
.CX 4530 4401,
.CCX 31 4401 4402,
.CX 4530 4402,
.CX 4530 4401,
.CX 4530 31,
.CX 4531 32,
.CX 4531 4402,
.CCX 32 4402 4403,
.CX 4531 4403,
.CX 4531 4402,
.CX 4531 32
]
def block7:Program:=[
.CX 4532 33,
.CX 4532 4403,
.CCX 33 4403 4404,
.CX 4532 4404,
.CX 4532 4403,
.CX 4532 33,
.CX 4533 34,
.CX 4533 4404,
.CCX 34 4404 4405,
.CX 4533 4405,
.CX 4533 4404,
.CX 4533 34,
.CX 4534 35,
.CX 4534 4405,
.CCX 35 4405 4406,
.CX 4534 4406,
.CX 4534 4405,
.CX 4534 35,
.CX 4535 36,
.CX 4535 4406,
.CCX 36 4406 4407,
.CX 4535 4407,
.CX 4535 4406,
.CX 4535 36,
.CX 4536 37,
.CX 4536 4407,
.CCX 37 4407 4408,
.CX 4536 4408,
.CX 4536 4407,
.CX 4536 37,
.CX 4537 38,
.CX 4537 4408,
.CCX 38 4408 4409,
.CX 4537 4409,
.CX 4537 4408,
.CX 4537 38,
.CX 4538 39,
.CX 4538 4409,
.CCX 39 4409 4410,
.CX 4538 4410,
.CX 4538 4409,
.CX 4538 39,
.CX 4539 40,
.CX 4539 4410,
.CCX 40 4410 4411,
.CX 4539 4411,
.CX 4539 4410,
.CX 4539 40,
.CX 4540 41,
.CX 4540 4411,
.CCX 41 4411 4412,
.CX 4540 4412,
.CX 4540 4411,
.CX 4540 41,
.CX 4541 42,
.CX 4541 4412,
.CCX 42 4412 4413,
.CX 4541 4413,
.CX 4541 4412,
.CX 4541 42,
.CX 4542 43,
.CX 4542 4413,
.CCX 43 4413 4414,
.CX 4542 4414,
.CX 4542 4413,
.CX 4542 43,
.CX 4543 44,
.CX 4543 4414,
.CCX 44 4414 4415,
.CX 4543 4415,
.CX 4543 4414,
.CX 4543 44,
.CX 4544 45,
.CX 4544 4415,
.CCX 45 4415 4416,
.CX 4544 4416,
.CX 4544 4415,
.CX 4544 45,
.CX 4545 46,
.CX 4545 4416,
.CCX 46 4416 4417,
.CX 4545 4417,
.CX 4545 4416,
.CX 4545 46,
.CX 4546 47,
.CX 4546 4417,
.CCX 47 4417 4418,
.CX 4546 4418,
.CX 4546 4417,
.CX 4546 47,
.CX 4547 48,
.CX 4547 4418,
.CCX 48 4418 4419,
.CX 4547 4419,
.CX 4547 4418,
.CX 4547 48,
.CX 4548 49,
.CX 4548 4419,
.CCX 49 4419 4420,
.CX 4548 4420,
.CX 4548 4419,
.CX 4548 49,
.CX 4549 50,
.CX 4549 4420,
.CCX 50 4420 4421,
.CX 4549 4421,
.CX 4549 4420,
.CX 4549 50,
.CX 4550 51,
.CX 4550 4421,
.CCX 51 4421 4422,
.CX 4550 4422,
.CX 4550 4421,
.CX 4550 51,
.CX 4551 52,
.CX 4551 4422,
.CCX 52 4422 4423,
.CX 4551 4423,
.CX 4551 4422,
.CX 4551 52,
.CX 4552 53,
.CX 4552 4423,
.CCX 53 4423 4424,
.CX 4552 4424,
.CX 4552 4423,
.CX 4552 53
]
def block8:Program:=[
.CX 4553 54,
.CX 4553 4424,
.CCX 54 4424 4425,
.CX 4553 4425,
.CX 4553 4424,
.CX 4553 54,
.CX 4554 55,
.CX 4554 4425,
.CCX 55 4425 4426,
.CX 4554 4426,
.CX 4554 4425,
.CX 4554 55,
.CX 4555 56,
.CX 4555 4426,
.CCX 56 4426 4427,
.CX 4555 4427,
.CX 4555 4426,
.CX 4555 56,
.CX 4556 57,
.CX 4556 4427,
.CCX 57 4427 4428,
.CX 4556 4428,
.CX 4556 4427,
.CX 4556 57,
.CX 4557 58,
.CX 4557 4428,
.CCX 58 4428 4429,
.CX 4557 4429,
.CX 4557 4428,
.CX 4557 58,
.CX 4558 59,
.CX 4558 4429,
.CCX 59 4429 4430,
.CX 4558 4430,
.CX 4558 4429,
.CX 4558 59,
.CX 4559 60,
.CX 4559 4430,
.CCX 60 4430 4431,
.CX 4559 4431,
.CX 4559 4430,
.CX 4559 60,
.CX 4560 61,
.CX 4560 4431,
.CCX 61 4431 4432,
.CX 4560 4432,
.CX 4560 4431,
.CX 4560 61,
.CX 4561 62,
.CX 4561 4432,
.CCX 62 4432 4433,
.CX 4561 4433,
.CX 4561 4432,
.CX 4561 62,
.CX 4562 63,
.CX 4562 4433,
.CCX 63 4433 4434,
.CX 4562 4434,
.CX 4562 4433,
.CX 4562 63,
.CX 4563 64,
.CX 4563 4434,
.CCX 64 4434 4435,
.CX 4563 4435,
.CX 4563 4434,
.CX 4563 64,
.CX 4564 65,
.CX 4564 4435,
.CCX 65 4435 4436,
.CX 4564 4436,
.CX 4564 4435,
.CX 4564 65,
.CX 4565 66,
.CX 4565 4436,
.CCX 66 4436 4437,
.CX 4565 4437,
.CX 4565 4436,
.CX 4565 66,
.CX 4566 67,
.CX 4566 4437,
.CCX 67 4437 4438,
.CX 4566 4438,
.CX 4566 4437,
.CX 4566 67,
.CX 4567 68,
.CX 4567 4438,
.CCX 68 4438 4439,
.CX 4567 4439,
.CX 4567 4438,
.CX 4567 68,
.CX 4568 69,
.CX 4568 4439,
.CCX 69 4439 4440,
.CX 4568 4440,
.CX 4568 4439,
.CX 4568 69,
.CX 4569 70,
.CX 4569 4440,
.CCX 70 4440 4441,
.CX 4569 4441,
.CX 4569 4440,
.CX 4569 70,
.CX 4570 71,
.CX 4570 4441,
.CCX 71 4441 4442,
.CX 4570 4442,
.CX 4570 4441,
.CX 4570 71,
.CX 4571 72,
.CX 4571 4442,
.CCX 72 4442 4443,
.CX 4571 4443,
.CX 4571 4442,
.CX 4571 72,
.CX 4572 73,
.CX 4572 4443,
.CCX 73 4443 4444,
.CX 4572 4444,
.CX 4572 4443,
.CX 4572 73,
.CX 4573 74,
.CX 4573 4444,
.CCX 74 4444 4445,
.CX 4573 4445,
.CX 4573 4444,
.CX 4573 74
]
def block9:Program:=[
.CX 4574 75,
.CX 4574 4445,
.CCX 75 4445 4446,
.CX 4574 4446,
.CX 4574 4445,
.CX 4574 75,
.CX 4575 76,
.CX 4575 4446,
.CCX 76 4446 4447,
.CX 4575 4447,
.CX 4575 4446,
.CX 4575 76,
.CX 4576 77,
.CX 4576 4447,
.CCX 77 4447 4448,
.CX 4576 4448,
.CX 4576 4447,
.CX 4576 77,
.CX 4577 78,
.CX 4577 4448,
.CCX 78 4448 4449,
.CX 4577 4449,
.CX 4577 4448,
.CX 4577 78,
.CX 4578 79,
.CX 4578 4449,
.CCX 79 4449 4450,
.CX 4578 4450,
.CX 4578 4449,
.CX 4578 79,
.CX 4579 80,
.CX 4579 4450,
.CCX 80 4450 4451,
.CX 4579 4451,
.CX 4579 4450,
.CX 4579 80,
.CX 4580 81,
.CX 4580 4451,
.CCX 81 4451 4452,
.CX 4580 4452,
.CX 4580 4451,
.CX 4580 81,
.CX 4581 82,
.CX 4581 4452,
.CCX 82 4452 4453,
.CX 4581 4453,
.CX 4581 4452,
.CX 4581 82,
.CX 4582 83,
.CX 4582 4453,
.CCX 83 4453 4454,
.CX 4582 4454,
.CX 4582 4453,
.CX 4582 83,
.CX 4583 84,
.CX 4583 4454,
.CCX 84 4454 4455,
.CX 4583 4455,
.CX 4583 4454,
.CX 4583 84,
.CX 4584 85,
.CX 4584 4455,
.CCX 85 4455 4456,
.CX 4584 4456,
.CX 4584 4455,
.CX 4584 85,
.CX 4585 86,
.CX 4585 4456,
.CCX 86 4456 4457,
.CX 4585 4457,
.CX 4585 4456,
.CX 4585 86,
.CX 4586 87,
.CX 4586 4457,
.CCX 87 4457 4458,
.CX 4586 4458,
.CX 4586 4457,
.CX 4586 87,
.CX 4587 88,
.CX 4587 4458,
.CCX 88 4458 4459,
.CX 4587 4459,
.CX 4587 4458,
.CX 4587 88,
.CX 4588 89,
.CX 4588 4459,
.CCX 89 4459 4460,
.CX 4588 4460,
.CX 4588 4459,
.CX 4588 89,
.CX 4589 90,
.CX 4589 4460,
.CCX 90 4460 4461,
.CX 4589 4461,
.CX 4589 4460,
.CX 4589 90,
.CX 4590 91,
.CX 4590 4461,
.CCX 91 4461 4462,
.CX 4590 4462,
.CX 4590 4461,
.CX 4590 91,
.CX 4591 92,
.CX 4591 4462,
.CCX 92 4462 4463,
.CX 4591 4463,
.CX 4591 4462,
.CX 4591 92,
.CX 4592 93,
.CX 4592 4463,
.CCX 93 4463 4464,
.CX 4592 4464,
.CX 4592 4463,
.CX 4592 93,
.CX 4593 94,
.CX 4593 4464,
.CCX 94 4464 4465,
.CX 4593 4465,
.CX 4593 4464,
.CX 4593 94,
.CX 4594 95,
.CX 4594 4465,
.CCX 95 4465 4466,
.CX 4594 4466,
.CX 4594 4465,
.CX 4594 95
]
def block10:Program:=[
.CX 4595 96,
.CX 4595 4466,
.CCX 96 4466 4467,
.CX 4595 4467,
.CX 4595 4466,
.CX 4595 96,
.CX 4596 97,
.CX 4596 4467,
.CCX 97 4467 4468,
.CX 4596 4468,
.CX 4596 4467,
.CX 4596 97,
.CX 4597 98,
.CX 4597 4468,
.CCX 98 4468 4469,
.CX 4597 4469,
.CX 4597 4468,
.CX 4597 98,
.CX 4598 99,
.CX 4598 4469,
.CCX 99 4469 4470,
.CX 4598 4470,
.CX 4598 4469,
.CX 4598 99,
.CX 4599 100,
.CX 4599 4470,
.CCX 100 4470 4471,
.CX 4599 4471,
.CX 4599 4470,
.CX 4599 100,
.CX 4600 101,
.CX 4600 4471,
.CCX 101 4471 4472,
.CX 4600 4472,
.CX 4600 4471,
.CX 4600 101,
.CX 4601 102,
.CX 4601 4472,
.CCX 102 4472 4473,
.CX 4601 4473,
.CX 4601 4472,
.CX 4601 102,
.CX 4602 103,
.CX 4602 4473,
.CCX 103 4473 4474,
.CX 4602 4474,
.CX 4602 4473,
.CX 4602 103,
.CX 4603 104,
.CX 4603 4474,
.CCX 104 4474 4475,
.CX 4603 4475,
.CX 4603 4474,
.CX 4603 104,
.CX 4604 105,
.CX 4604 4475,
.CCX 105 4475 4476,
.CX 4604 4476,
.CX 4604 4475,
.CX 4604 105,
.CX 4605 106,
.CX 4605 4476,
.CCX 106 4476 4477,
.CX 4605 4477,
.CX 4605 4476,
.CX 4605 106,
.CX 4606 107,
.CX 4606 4477,
.CCX 107 4477 4478,
.CX 4606 4478,
.CX 4606 4477,
.CX 4606 107,
.CX 4607 108,
.CX 4607 4478,
.CCX 108 4478 4479,
.CX 4607 4479,
.CX 4607 4478,
.CX 4607 108,
.CX 4608 109,
.CX 4608 4479,
.CCX 109 4479 4480,
.CX 4608 4480,
.CX 4608 4479,
.CX 4608 109,
.CX 4609 110,
.CX 4609 4480,
.CCX 110 4480 4481,
.CX 4609 4481,
.CX 4609 4480,
.CX 4609 110,
.CX 4610 111,
.CX 4610 4481,
.CCX 111 4481 4482,
.CX 4610 4482,
.CX 4610 4481,
.CX 4610 111,
.CX 4611 112,
.CX 4611 4482,
.CCX 112 4482 4483,
.CX 4611 4483,
.CX 4611 4482,
.CX 4611 112,
.CX 4612 113,
.CX 4612 4483,
.CCX 113 4483 4484,
.CX 4612 4484,
.CX 4612 4483,
.CX 4612 113,
.CX 4613 114,
.CX 4613 4484,
.CCX 114 4484 4485,
.CX 4613 4485,
.CX 4613 4484,
.CX 4613 114,
.CX 4614 115,
.CX 4614 4485,
.CCX 115 4485 4486,
.CX 4614 4486,
.CX 4614 4485,
.CX 4614 115,
.CX 4615 116,
.CX 4615 4486,
.CCX 116 4486 4487,
.CX 4615 4487,
.CX 4615 4486,
.CX 4615 116
]
def block11:Program:=[
.CX 4616 117,
.CX 4616 4487,
.CCX 117 4487 4488,
.CX 4616 4488,
.CX 4616 4487,
.CX 4616 117,
.CX 4617 118,
.CX 4617 4488,
.CCX 118 4488 4489,
.CX 4617 4489,
.CX 4617 4488,
.CX 4617 118,
.CX 4618 119,
.CX 4618 4489,
.CCX 119 4489 4490,
.CX 4618 4490,
.CX 4618 4489,
.CX 4618 119,
.CX 4619 120,
.CX 4619 4490,
.CCX 120 4490 4491,
.CX 4619 4491,
.CX 4619 4490,
.CX 4619 120,
.CX 4620 121,
.CX 4620 4491,
.CCX 121 4491 4492,
.CX 4620 4492,
.CX 4620 4491,
.CX 4620 121,
.CX 4621 122,
.CX 4621 4492,
.CCX 122 4492 4493,
.CX 4621 4493,
.CX 4621 4492,
.CX 4621 122,
.CX 4622 123,
.CX 4622 4493,
.CCX 123 4493 4494,
.CX 4622 4494,
.CX 4622 4493,
.CX 4622 123,
.CX 4623 124,
.CX 4623 4494,
.CCX 124 4494 4495,
.CX 4623 4495,
.CX 4623 4494,
.CX 4623 124,
.CX 4624 125,
.CX 4624 4495,
.CCX 125 4495 4496,
.CX 4624 4496,
.CX 4624 4495,
.CX 4624 125,
.CX 4625 126,
.CX 4625 4496,
.CCX 126 4496 4497,
.CX 4625 4497,
.CX 4625 4496,
.CX 4625 126,
.CX 4626 127,
.CX 4626 4497,
.CCX 127 4497 4498,
.CX 4626 4498,
.CX 4626 4497,
.CX 4626 127,
.CX 4627 128,
.CX 4627 4498,
.CCX 128 4498 4499,
.CX 4627 4499,
.CX 4627 4498,
.CX 4627 128,
.CX 4628 129,
.CX 4628 4499,
.CCX 129 4499 4500,
.CX 4628 4500,
.CX 4628 4499,
.CX 4628 129,
.CX 4629 130,
.CX 4629 4500,
.CCX 130 4500 4764,
.CX 4629 4764,
.CX 4629 4500,
.CX 4629 130,
.CX 4630 131,
.CX 4630 4764,
.CCX 131 4764 4765,
.CX 4630 4765,
.CX 4630 4764,
.CX 4630 131,
.CX 4631 132,
.CX 4631 4765,
.CCX 132 4765 4766,
.CX 4631 4766,
.CX 4631 4765,
.CX 4631 132,
.CX 4632 133,
.CX 4632 4766,
.CCX 133 4766 4767,
.CX 4632 4767,
.CX 4632 4766,
.CX 4632 133,
.CX 4633 134,
.CX 4633 4767,
.CCX 134 4767 4768,
.CX 4633 4768,
.CX 4633 4767,
.CX 4633 134,
.CX 4634 135,
.CX 4634 4768,
.CCX 135 4768 4769,
.CX 4634 4769,
.CX 4634 4768,
.CX 4634 135,
.CX 4635 136,
.CX 4635 4769,
.CCX 136 4769 4770,
.CX 4635 4770,
.CX 4635 4769,
.CX 4635 136,
.CX 4636 137,
.CX 4636 4770,
.CCX 137 4770 4771,
.CX 4636 4771,
.CX 4636 4770,
.CX 4636 137
]
def block12:Program:=[
.CX 4637 138,
.CX 4637 4771,
.CCX 138 4771 4772,
.CX 4637 4772,
.CX 4637 4771,
.CX 4637 138,
.CX 4638 139,
.CX 4638 4772,
.CCX 139 4772 4773,
.CX 4638 4773,
.CX 4638 4772,
.CX 4638 139,
.CX 4639 140,
.CX 4639 4773,
.CCX 140 4773 4774,
.CX 4639 4774,
.CX 4639 4773,
.CX 4639 140,
.CX 4640 141,
.CX 4640 4774,
.CCX 141 4774 4775,
.CX 4640 4775,
.CX 4640 4774,
.CX 4640 141,
.CX 4641 142,
.CX 4641 4775,
.CCX 142 4775 4776,
.CX 4641 4776,
.CX 4641 4775,
.CX 4641 142,
.CX 4642 143,
.CX 4642 4776,
.CCX 143 4776 4777,
.CX 4642 4777,
.CX 4642 4776,
.CX 4642 143,
.CX 4643 144,
.CX 4643 4777,
.CCX 144 4777 4778,
.CX 4643 4778,
.CX 4643 4777,
.CX 4643 144,
.CX 4644 145,
.CX 4644 4778,
.CCX 145 4778 4779,
.CX 4644 4779,
.CX 4644 4778,
.CX 4644 145,
.CX 4645 146,
.CX 4645 4779,
.CCX 146 4779 4780,
.CX 4645 4780,
.CX 4645 4779,
.CX 4645 146,
.CX 4646 147,
.CX 4646 4780,
.CCX 147 4780 4781,
.CX 4646 4781,
.CX 4646 4780,
.CX 4646 147,
.CX 4647 148,
.CX 4647 4781,
.CCX 148 4781 4782,
.CX 4647 4782,
.CX 4647 4781,
.CX 4647 148,
.CX 4648 149,
.CX 4648 4782,
.CCX 149 4782 4783,
.CX 4648 4783,
.CX 4648 4782,
.CX 4648 149,
.CX 4649 150,
.CX 4649 4783,
.CCX 150 4783 4784,
.CX 4649 4784,
.CX 4649 4783,
.CX 4649 150,
.CX 4650 151,
.CX 4650 4784,
.CCX 151 4784 4785,
.CX 4650 4785,
.CX 4650 4784,
.CX 4650 151,
.CX 4651 152,
.CX 4651 4785,
.CCX 152 4785 4786,
.CX 4651 4786,
.CX 4651 4785,
.CX 4651 152,
.CX 4652 153,
.CX 4652 4786,
.CCX 153 4786 4787,
.CX 4652 4787,
.CX 4652 4786,
.CX 4652 153,
.CX 4653 154,
.CX 4653 4787,
.CCX 154 4787 4788,
.CX 4653 4788,
.CX 4653 4787,
.CX 4653 154,
.CX 4654 155,
.CX 4654 4788,
.CCX 155 4788 4789,
.CX 4654 4789,
.CX 4654 4788,
.CX 4654 155,
.CX 4655 156,
.CX 4655 4789,
.CCX 156 4789 4790,
.CX 4655 4790,
.CX 4655 4789,
.CX 4655 156,
.CX 4656 157,
.CX 4656 4790,
.CCX 157 4790 4791,
.CX 4656 4791,
.CX 4656 4790,
.CX 4656 157,
.CX 4657 158,
.CX 4657 4791,
.CCX 158 4791 4792,
.CX 4657 4792,
.CX 4657 4791,
.CX 4657 158
]
def block13:Program:=[
.CX 4658 159,
.CX 4658 4792,
.CCX 159 4792 4793,
.CX 4658 4793,
.CX 4658 4792,
.CX 4658 159,
.CX 4659 160,
.CX 4659 4793,
.CCX 160 4793 4794,
.CX 4659 4794,
.CX 4659 4793,
.CX 4659 160,
.CX 4660 161,
.CX 4660 4794,
.CCX 161 4794 4795,
.CX 4660 4795,
.CX 4660 4794,
.CX 4660 161,
.CX 4661 162,
.CX 4661 4795,
.CCX 162 4795 4796,
.CX 4661 4796,
.CX 4661 4795,
.CX 4661 162,
.CX 4662 163,
.CX 4662 4796,
.CCX 163 4796 4797,
.CX 4662 4797,
.CX 4662 4796,
.CX 4662 163,
.CX 4663 164,
.CX 4663 4797,
.CCX 164 4797 4798,
.CX 4663 4798,
.CX 4663 4797,
.CX 4663 164,
.CCX 165 4798 4799,
.CCX 166 4799 4800,
.CCX 167 4800 4801,
.CCX 168 4801 4802,
.CCX 169 4802 4803,
.CCX 170 4803 4804,
.CCX 171 4804 4805,
.CCX 172 4805 4806,
.CCX 173 4806 4807,
.CCX 174 4807 4808,
.CCX 175 4808 4809,
.CCX 176 4809 4810,
.CCX 177 4810 4811,
.CCX 178 4811 4812,
.CCX 179 4812 4813,
.CCX 180 4813 4814,
.CCX 181 4814 4815,
.CCX 182 4815 4816,
.CCX 183 4816 4817,
.CCX 184 4817 4818,
.CCX 185 4818 4819,
.CCX 186 4819 4820,
.CCX 187 4820 4821,
.CCX 188 4821 4822,
.CCX 189 4822 4823,
.CCX 190 4823 4824,
.CCX 191 4824 4825,
.CCX 192 4825 4826,
.CCX 193 4826 4827,
.CCX 194 4827 4828,
.CCX 195 4828 4829,
.CCX 196 4829 4830,
.CCX 197 4830 4831,
.CCX 198 4831 4832,
.CCX 199 4832 4833,
.CCX 200 4833 4834,
.CCX 201 4834 4835,
.CCX 202 4835 4836,
.CCX 203 4836 4837,
.CCX 204 4837 4838,
.CCX 205 4838 4839,
.CCX 206 4839 4840,
.CCX 207 4840 4841,
.CCX 208 4841 4842,
.CCX 209 4842 4843,
.CCX 210 4843 4844,
.CCX 211 4844 4845,
.CCX 212 4845 4846,
.CCX 213 4846 4847,
.CCX 214 4847 4848,
.CCX 215 4848 4849,
.CCX 216 4849 4850,
.CCX 217 4850 4851,
.CCX 218 4851 4852,
.CCX 219 4852 4853,
.CCX 220 4853 4854,
.CCX 221 4854 4855,
.CCX 222 4855 4856,
.CCX 223 4856 4857,
.CCX 224 4857 4858,
.CCX 225 4858 4859,
.CCX 226 4859 4860,
.CCX 227 4860 4861,
.CCX 228 4861 4862,
.CCX 229 4862 4863,
.CCX 230 4863 4864,
.CCX 231 4864 4865,
.CCX 232 4865 4866,
.CCX 233 4866 4867,
.CCX 234 4867 4868,
.CCX 235 4868 4869,
.CCX 236 4869 4870,
.CCX 237 4870 4871,
.CCX 238 4871 4872,
.CCX 239 4872 4873,
.CCX 240 4873 4874,
.CCX 241 4874 4875,
.CCX 242 4875 4876,
.CCX 243 4876 4877,
.CCX 244 4877 4878,
.CCX 245 4878 4879,
.CCX 246 4879 4880,
.CCX 247 4880 4881,
.CCX 248 4881 4882,
.CCX 249 4882 4883,
.CCX 250 4883 4884,
.CCX 251 4884 4885,
.CCX 252 4885 4886,
.CCX 253 4886 4887,
.CCX 254 4887 4888,
.CCX 255 4888 4889,
.CCX 256 4889 4757
]
def block14:Program:=[
.CCX 257 4757 4759,
.CX 4759 4758,
.measureX 4759 [] [.CZ 257 4757],
.CX 4757 257,
.measureX 4757 [] [.CZ 256 4889],
.CX 4889 256,
.measureX 4889 [] [.CZ 255 4888],
.CX 4888 255,
.measureX 4888 [] [.CZ 254 4887],
.CX 4887 254,
.measureX 4887 [] [.CZ 253 4886],
.CX 4886 253,
.measureX 4886 [] [.CZ 252 4885],
.CX 4885 252,
.measureX 4885 [] [.CZ 251 4884],
.CX 4884 251,
.measureX 4884 [] [.CZ 250 4883],
.CX 4883 250,
.measureX 4883 [] [.CZ 249 4882],
.CX 4882 249,
.measureX 4882 [] [.CZ 248 4881],
.CX 4881 248,
.measureX 4881 [] [.CZ 247 4880],
.CX 4880 247,
.measureX 4880 [] [.CZ 246 4879],
.CX 4879 246,
.measureX 4879 [] [.CZ 245 4878],
.CX 4878 245,
.measureX 4878 [] [.CZ 244 4877],
.CX 4877 244,
.measureX 4877 [] [.CZ 243 4876],
.CX 4876 243,
.measureX 4876 [] [.CZ 242 4875],
.CX 4875 242,
.measureX 4875 [] [.CZ 241 4874],
.CX 4874 241,
.measureX 4874 [] [.CZ 240 4873],
.CX 4873 240,
.measureX 4873 [] [.CZ 239 4872],
.CX 4872 239,
.measureX 4872 [] [.CZ 238 4871],
.CX 4871 238,
.measureX 4871 [] [.CZ 237 4870],
.CX 4870 237,
.measureX 4870 [] [.CZ 236 4869],
.CX 4869 236,
.measureX 4869 [] [.CZ 235 4868],
.CX 4868 235,
.measureX 4868 [] [.CZ 234 4867],
.CX 4867 234,
.measureX 4867 [] [.CZ 233 4866],
.CX 4866 233,
.measureX 4866 [] [.CZ 232 4865],
.CX 4865 232,
.measureX 4865 [] [.CZ 231 4864],
.CX 4864 231,
.measureX 4864 [] [.CZ 230 4863],
.CX 4863 230,
.measureX 4863 [] [.CZ 229 4862],
.CX 4862 229,
.measureX 4862 [] [.CZ 228 4861],
.CX 4861 228,
.measureX 4861 [] [.CZ 227 4860],
.CX 4860 227,
.measureX 4860 [] [.CZ 226 4859],
.CX 4859 226,
.measureX 4859 [] [.CZ 225 4858],
.CX 4858 225,
.measureX 4858 [] [.CZ 224 4857],
.CX 4857 224,
.measureX 4857 [] [.CZ 223 4856],
.CX 4856 223,
.measureX 4856 [] [.CZ 222 4855],
.CX 4855 222,
.measureX 4855 [] [.CZ 221 4854],
.CX 4854 221,
.measureX 4854 [] [.CZ 220 4853],
.CX 4853 220,
.measureX 4853 [] [.CZ 219 4852],
.CX 4852 219,
.measureX 4852 [] [.CZ 218 4851],
.CX 4851 218,
.measureX 4851 [] [.CZ 217 4850],
.CX 4850 217,
.measureX 4850 [] [.CZ 216 4849],
.CX 4849 216,
.measureX 4849 [] [.CZ 215 4848],
.CX 4848 215,
.measureX 4848 [] [.CZ 214 4847],
.CX 4847 214,
.measureX 4847 [] [.CZ 213 4846],
.CX 4846 213,
.measureX 4846 [] [.CZ 212 4845],
.CX 4845 212,
.measureX 4845 [] [.CZ 211 4844],
.CX 4844 211,
.measureX 4844 [] [.CZ 210 4843],
.CX 4843 210,
.measureX 4843 [] [.CZ 209 4842],
.CX 4842 209,
.measureX 4842 [] [.CZ 208 4841],
.CX 4841 208,
.measureX 4841 [] [.CZ 207 4840],
.CX 4840 207,
.measureX 4840 [] [.CZ 206 4839],
.CX 4839 206,
.measureX 4839 [] [.CZ 205 4838],
.CX 4838 205,
.measureX 4838 [] [.CZ 204 4837],
.CX 4837 204,
.measureX 4837 [] [.CZ 203 4836],
.CX 4836 203,
.measureX 4836 [] [.CZ 202 4835],
.CX 4835 202,
.measureX 4835 [] [.CZ 201 4834],
.CX 4834 201,
.measureX 4834 [] [.CZ 200 4833],
.CX 4833 200,
.measureX 4833 [] [.CZ 199 4832],
.CX 4832 199,
.measureX 4832 [] [.CZ 198 4831],
.CX 4831 198,
.measureX 4831 [] [.CZ 197 4830],
.CX 4830 197,
.measureX 4830 [] [.CZ 196 4829],
.CX 4829 196,
.measureX 4829 [] [.CZ 195 4828],
.CX 4828 195
]
def block15:Program:=[
.measureX 4828 [] [.CZ 194 4827],
.CX 4827 194,
.measureX 4827 [] [.CZ 193 4826],
.CX 4826 193,
.measureX 4826 [] [.CZ 192 4825],
.CX 4825 192,
.measureX 4825 [] [.CZ 191 4824],
.CX 4824 191,
.measureX 4824 [] [.CZ 190 4823],
.CX 4823 190,
.measureX 4823 [] [.CZ 189 4822],
.CX 4822 189,
.measureX 4822 [] [.CZ 188 4821],
.CX 4821 188,
.measureX 4821 [] [.CZ 187 4820],
.CX 4820 187,
.measureX 4820 [] [.CZ 186 4819],
.CX 4819 186,
.measureX 4819 [] [.CZ 185 4818],
.CX 4818 185,
.measureX 4818 [] [.CZ 184 4817],
.CX 4817 184,
.measureX 4817 [] [.CZ 183 4816],
.CX 4816 183,
.measureX 4816 [] [.CZ 182 4815],
.CX 4815 182,
.measureX 4815 [] [.CZ 181 4814],
.CX 4814 181,
.measureX 4814 [] [.CZ 180 4813],
.CX 4813 180,
.measureX 4813 [] [.CZ 179 4812],
.CX 4812 179,
.measureX 4812 [] [.CZ 178 4811],
.CX 4811 178,
.measureX 4811 [] [.CZ 177 4810],
.CX 4810 177,
.measureX 4810 [] [.CZ 176 4809],
.CX 4809 176,
.measureX 4809 [] [.CZ 175 4808],
.CX 4808 175,
.measureX 4808 [] [.CZ 174 4807],
.CX 4807 174,
.measureX 4807 [] [.CZ 173 4806],
.CX 4806 173,
.measureX 4806 [] [.CZ 172 4805],
.CX 4805 172,
.measureX 4805 [] [.CZ 171 4804],
.CX 4804 171,
.measureX 4804 [] [.CZ 170 4803],
.CX 4803 170,
.measureX 4803 [] [.CZ 169 4802],
.CX 4802 169,
.measureX 4802 [] [.CZ 168 4801],
.CX 4801 168,
.measureX 4801 [] [.CZ 167 4800],
.CX 4800 167,
.measureX 4800 [] [.CZ 166 4799],
.CX 4799 166,
.measureX 4799 [] [.CZ 165 4798],
.CX 4798 165,
.measureX 4798 [] [.CZ 4663 164,.CZ 4663 4797,.CZ 164 4797],
.CX 4663 164,
.CX 4797 164,
.measureX 4797 [] [.CZ 4662 163,.CZ 4662 4796,.CZ 163 4796],
.CX 4662 163,
.CX 4796 163,
.measureX 4796 [] [.CZ 4661 162,.CZ 4661 4795,.CZ 162 4795],
.CX 4661 162,
.CX 4795 162,
.measureX 4795 [] [.CZ 4660 161,.CZ 4660 4794,.CZ 161 4794],
.CX 4660 161,
.CX 4794 161,
.measureX 4794 [] [.CZ 4659 160,.CZ 4659 4793,.CZ 160 4793],
.CX 4659 160,
.CX 4793 160,
.measureX 4793 [] [.CZ 4658 159,.CZ 4658 4792,.CZ 159 4792],
.CX 4658 159,
.CX 4792 159,
.measureX 4792 [] [.CZ 4657 158,.CZ 4657 4791,.CZ 158 4791],
.CX 4657 158,
.CX 4791 158,
.measureX 4791 [] [.CZ 4656 157,.CZ 4656 4790,.CZ 157 4790],
.CX 4656 157,
.CX 4790 157,
.measureX 4790 [] [.CZ 4655 156,.CZ 4655 4789,.CZ 156 4789],
.CX 4655 156,
.CX 4789 156,
.measureX 4789 [] [.CZ 4654 155,.CZ 4654 4788,.CZ 155 4788],
.CX 4654 155,
.CX 4788 155,
.measureX 4788 [] [.CZ 4653 154,.CZ 4653 4787,.CZ 154 4787],
.CX 4653 154,
.CX 4787 154,
.measureX 4787 [] [.CZ 4652 153,.CZ 4652 4786,.CZ 153 4786],
.CX 4652 153,
.CX 4786 153,
.measureX 4786 [] [.CZ 4651 152,.CZ 4651 4785,.CZ 152 4785],
.CX 4651 152,
.CX 4785 152,
.measureX 4785 [] [.CZ 4650 151,.CZ 4650 4784,.CZ 151 4784],
.CX 4650 151,
.CX 4784 151,
.measureX 4784 [] [.CZ 4649 150,.CZ 4649 4783,.CZ 150 4783],
.CX 4649 150,
.CX 4783 150,
.measureX 4783 [] [.CZ 4648 149,.CZ 4648 4782,.CZ 149 4782],
.CX 4648 149,
.CX 4782 149,
.measureX 4782 [] [.CZ 4647 148,.CZ 4647 4781,.CZ 148 4781],
.CX 4647 148,
.CX 4781 148,
.measureX 4781 [] [.CZ 4646 147,.CZ 4646 4780,.CZ 147 4780],
.CX 4646 147,
.CX 4780 147,
.measureX 4780 [] [.CZ 4645 146,.CZ 4645 4779,.CZ 146 4779],
.CX 4645 146,
.CX 4779 146,
.measureX 4779 [] [.CZ 4644 145,.CZ 4644 4778,.CZ 145 4778],
.CX 4644 145,
.CX 4778 145,
.measureX 4778 [] [.CZ 4643 144,.CZ 4643 4777,.CZ 144 4777],
.CX 4643 144,
.CX 4777 144,
.measureX 4777 [] [.CZ 4642 143,.CZ 4642 4776,.CZ 143 4776],
.CX 4642 143,
.CX 4776 143,
.measureX 4776 [] [.CZ 4641 142,.CZ 4641 4775,.CZ 142 4775],
.CX 4641 142
]
def block16:Program:=[
.CX 4775 142,
.measureX 4775 [] [.CZ 4640 141,.CZ 4640 4774,.CZ 141 4774],
.CX 4640 141,
.CX 4774 141,
.measureX 4774 [] [.CZ 4639 140,.CZ 4639 4773,.CZ 140 4773],
.CX 4639 140,
.CX 4773 140,
.measureX 4773 [] [.CZ 4638 139,.CZ 4638 4772,.CZ 139 4772],
.CX 4638 139,
.CX 4772 139,
.measureX 4772 [] [.CZ 4637 138,.CZ 4637 4771,.CZ 138 4771],
.CX 4637 138,
.CX 4771 138,
.measureX 4771 [] [.CZ 4636 137,.CZ 4636 4770,.CZ 137 4770],
.CX 4636 137,
.CX 4770 137,
.measureX 4770 [] [.CZ 4635 136,.CZ 4635 4769,.CZ 136 4769],
.CX 4635 136,
.CX 4769 136,
.measureX 4769 [] [.CZ 4634 135,.CZ 4634 4768,.CZ 135 4768],
.CX 4634 135,
.CX 4768 135,
.measureX 4768 [] [.CZ 4633 134,.CZ 4633 4767,.CZ 134 4767],
.CX 4633 134,
.CX 4767 134,
.measureX 4767 [] [.CZ 4632 133,.CZ 4632 4766,.CZ 133 4766],
.CX 4632 133,
.CX 4766 133,
.measureX 4766 [] [.CZ 4631 132,.CZ 4631 4765,.CZ 132 4765],
.CX 4631 132,
.CX 4765 132,
.measureX 4765 [] [.CZ 4630 131,.CZ 4630 4764,.CZ 131 4764],
.CX 4630 131,
.CX 4764 131,
.measureX 4764 [] [.CZ 4629 130,.CZ 4629 4500,.CZ 130 4500],
.CX 4629 130,
.CX 4500 130,
.measureX 4500 [] [.CZ 4628 129,.CZ 4628 4499,.CZ 129 4499],
.CX 4628 129,
.CX 4499 129,
.measureX 4499 [] [.CZ 4627 128,.CZ 4627 4498,.CZ 128 4498],
.CX 4627 128,
.CX 4498 128,
.measureX 4498 [] [.CZ 4626 127,.CZ 4626 4497,.CZ 127 4497],
.CX 4626 127,
.CX 4497 127,
.measureX 4497 [] [.CZ 4625 126,.CZ 4625 4496,.CZ 126 4496],
.CX 4625 126,
.CX 4496 126,
.measureX 4496 [] [.CZ 4624 125,.CZ 4624 4495,.CZ 125 4495],
.CX 4624 125,
.CX 4495 125,
.measureX 4495 [] [.CZ 4623 124,.CZ 4623 4494,.CZ 124 4494],
.CX 4623 124,
.CX 4494 124,
.measureX 4494 [] [.CZ 4622 123,.CZ 4622 4493,.CZ 123 4493],
.CX 4622 123,
.CX 4493 123,
.measureX 4493 [] [.CZ 4621 122,.CZ 4621 4492,.CZ 122 4492],
.CX 4621 122,
.CX 4492 122,
.measureX 4492 [] [.CZ 4620 121,.CZ 4620 4491,.CZ 121 4491],
.CX 4620 121,
.CX 4491 121,
.measureX 4491 [] [.CZ 4619 120,.CZ 4619 4490,.CZ 120 4490],
.CX 4619 120,
.CX 4490 120,
.measureX 4490 [] [.CZ 4618 119,.CZ 4618 4489,.CZ 119 4489],
.CX 4618 119,
.CX 4489 119,
.measureX 4489 [] [.CZ 4617 118,.CZ 4617 4488,.CZ 118 4488],
.CX 4617 118,
.CX 4488 118,
.measureX 4488 [] [.CZ 4616 117,.CZ 4616 4487,.CZ 117 4487],
.CX 4616 117,
.CX 4487 117,
.measureX 4487 [] [.CZ 4615 116,.CZ 4615 4486,.CZ 116 4486],
.CX 4615 116,
.CX 4486 116,
.measureX 4486 [] [.CZ 4614 115,.CZ 4614 4485,.CZ 115 4485],
.CX 4614 115,
.CX 4485 115,
.measureX 4485 [] [.CZ 4613 114,.CZ 4613 4484,.CZ 114 4484],
.CX 4613 114,
.CX 4484 114,
.measureX 4484 [] [.CZ 4612 113,.CZ 4612 4483,.CZ 113 4483],
.CX 4612 113,
.CX 4483 113,
.measureX 4483 [] [.CZ 4611 112,.CZ 4611 4482,.CZ 112 4482],
.CX 4611 112,
.CX 4482 112,
.measureX 4482 [] [.CZ 4610 111,.CZ 4610 4481,.CZ 111 4481],
.CX 4610 111,
.CX 4481 111,
.measureX 4481 [] [.CZ 4609 110,.CZ 4609 4480,.CZ 110 4480],
.CX 4609 110,
.CX 4480 110,
.measureX 4480 [] [.CZ 4608 109,.CZ 4608 4479,.CZ 109 4479],
.CX 4608 109,
.CX 4479 109,
.measureX 4479 [] [.CZ 4607 108,.CZ 4607 4478,.CZ 108 4478],
.CX 4607 108,
.CX 4478 108,
.measureX 4478 [] [.CZ 4606 107,.CZ 4606 4477,.CZ 107 4477],
.CX 4606 107,
.CX 4477 107,
.measureX 4477 [] [.CZ 4605 106,.CZ 4605 4476,.CZ 106 4476],
.CX 4605 106,
.CX 4476 106,
.measureX 4476 [] [.CZ 4604 105,.CZ 4604 4475,.CZ 105 4475],
.CX 4604 105,
.CX 4475 105,
.measureX 4475 [] [.CZ 4603 104,.CZ 4603 4474,.CZ 104 4474],
.CX 4603 104,
.CX 4474 104,
.measureX 4474 [] [.CZ 4602 103,.CZ 4602 4473,.CZ 103 4473],
.CX 4602 103,
.CX 4473 103,
.measureX 4473 [] [.CZ 4601 102,.CZ 4601 4472,.CZ 102 4472],
.CX 4601 102,
.CX 4472 102,
.measureX 4472 [] [.CZ 4600 101,.CZ 4600 4471,.CZ 101 4471],
.CX 4600 101,
.CX 4471 101,
.measureX 4471 [] [.CZ 4599 100,.CZ 4599 4470,.CZ 100 4470],
.CX 4599 100,
.CX 4470 100,
.measureX 4470 [] [.CZ 4598 99,.CZ 4598 4469,.CZ 99 4469]
]
def block17:Program:=[
.CX 4598 99,
.CX 4469 99,
.measureX 4469 [] [.CZ 4597 98,.CZ 4597 4468,.CZ 98 4468],
.CX 4597 98,
.CX 4468 98,
.measureX 4468 [] [.CZ 4596 97,.CZ 4596 4467,.CZ 97 4467],
.CX 4596 97,
.CX 4467 97,
.measureX 4467 [] [.CZ 4595 96,.CZ 4595 4466,.CZ 96 4466],
.CX 4595 96,
.CX 4466 96,
.measureX 4466 [] [.CZ 4594 95,.CZ 4594 4465,.CZ 95 4465],
.CX 4594 95,
.CX 4465 95,
.measureX 4465 [] [.CZ 4593 94,.CZ 4593 4464,.CZ 94 4464],
.CX 4593 94,
.CX 4464 94,
.measureX 4464 [] [.CZ 4592 93,.CZ 4592 4463,.CZ 93 4463],
.CX 4592 93,
.CX 4463 93,
.measureX 4463 [] [.CZ 4591 92,.CZ 4591 4462,.CZ 92 4462],
.CX 4591 92,
.CX 4462 92,
.measureX 4462 [] [.CZ 4590 91,.CZ 4590 4461,.CZ 91 4461],
.CX 4590 91,
.CX 4461 91,
.measureX 4461 [] [.CZ 4589 90,.CZ 4589 4460,.CZ 90 4460],
.CX 4589 90,
.CX 4460 90,
.measureX 4460 [] [.CZ 4588 89,.CZ 4588 4459,.CZ 89 4459],
.CX 4588 89,
.CX 4459 89,
.measureX 4459 [] [.CZ 4587 88,.CZ 4587 4458,.CZ 88 4458],
.CX 4587 88,
.CX 4458 88,
.measureX 4458 [] [.CZ 4586 87,.CZ 4586 4457,.CZ 87 4457],
.CX 4586 87,
.CX 4457 87,
.measureX 4457 [] [.CZ 4585 86,.CZ 4585 4456,.CZ 86 4456],
.CX 4585 86,
.CX 4456 86,
.measureX 4456 [] [.CZ 4584 85,.CZ 4584 4455,.CZ 85 4455],
.CX 4584 85,
.CX 4455 85,
.measureX 4455 [] [.CZ 4583 84,.CZ 4583 4454,.CZ 84 4454],
.CX 4583 84,
.CX 4454 84,
.measureX 4454 [] [.CZ 4582 83,.CZ 4582 4453,.CZ 83 4453],
.CX 4582 83,
.CX 4453 83,
.measureX 4453 [] [.CZ 4581 82,.CZ 4581 4452,.CZ 82 4452],
.CX 4581 82,
.CX 4452 82,
.measureX 4452 [] [.CZ 4580 81,.CZ 4580 4451,.CZ 81 4451],
.CX 4580 81,
.CX 4451 81,
.measureX 4451 [] [.CZ 4579 80,.CZ 4579 4450,.CZ 80 4450],
.CX 4579 80,
.CX 4450 80,
.measureX 4450 [] [.CZ 4578 79,.CZ 4578 4449,.CZ 79 4449],
.CX 4578 79,
.CX 4449 79,
.measureX 4449 [] [.CZ 4577 78,.CZ 4577 4448,.CZ 78 4448],
.CX 4577 78,
.CX 4448 78,
.measureX 4448 [] [.CZ 4576 77,.CZ 4576 4447,.CZ 77 4447],
.CX 4576 77,
.CX 4447 77,
.measureX 4447 [] [.CZ 4575 76,.CZ 4575 4446,.CZ 76 4446],
.CX 4575 76,
.CX 4446 76,
.measureX 4446 [] [.CZ 4574 75,.CZ 4574 4445,.CZ 75 4445],
.CX 4574 75,
.CX 4445 75,
.measureX 4445 [] [.CZ 4573 74,.CZ 4573 4444,.CZ 74 4444],
.CX 4573 74,
.CX 4444 74,
.measureX 4444 [] [.CZ 4572 73,.CZ 4572 4443,.CZ 73 4443],
.CX 4572 73,
.CX 4443 73,
.measureX 4443 [] [.CZ 4571 72,.CZ 4571 4442,.CZ 72 4442],
.CX 4571 72,
.CX 4442 72,
.measureX 4442 [] [.CZ 4570 71,.CZ 4570 4441,.CZ 71 4441],
.CX 4570 71,
.CX 4441 71,
.measureX 4441 [] [.CZ 4569 70,.CZ 4569 4440,.CZ 70 4440],
.CX 4569 70,
.CX 4440 70,
.measureX 4440 [] [.CZ 4568 69,.CZ 4568 4439,.CZ 69 4439],
.CX 4568 69,
.CX 4439 69,
.measureX 4439 [] [.CZ 4567 68,.CZ 4567 4438,.CZ 68 4438],
.CX 4567 68,
.CX 4438 68,
.measureX 4438 [] [.CZ 4566 67,.CZ 4566 4437,.CZ 67 4437],
.CX 4566 67,
.CX 4437 67,
.measureX 4437 [] [.CZ 4565 66,.CZ 4565 4436,.CZ 66 4436],
.CX 4565 66,
.CX 4436 66,
.measureX 4436 [] [.CZ 4564 65,.CZ 4564 4435,.CZ 65 4435],
.CX 4564 65,
.CX 4435 65,
.measureX 4435 [] [.CZ 4563 64,.CZ 4563 4434,.CZ 64 4434],
.CX 4563 64,
.CX 4434 64,
.measureX 4434 [] [.CZ 4562 63,.CZ 4562 4433,.CZ 63 4433],
.CX 4562 63,
.CX 4433 63,
.measureX 4433 [] [.CZ 4561 62,.CZ 4561 4432,.CZ 62 4432],
.CX 4561 62,
.CX 4432 62,
.measureX 4432 [] [.CZ 4560 61,.CZ 4560 4431,.CZ 61 4431],
.CX 4560 61,
.CX 4431 61,
.measureX 4431 [] [.CZ 4559 60,.CZ 4559 4430,.CZ 60 4430],
.CX 4559 60,
.CX 4430 60,
.measureX 4430 [] [.CZ 4558 59,.CZ 4558 4429,.CZ 59 4429],
.CX 4558 59,
.CX 4429 59,
.measureX 4429 [] [.CZ 4557 58,.CZ 4557 4428,.CZ 58 4428],
.CX 4557 58,
.CX 4428 58,
.measureX 4428 [] [.CZ 4556 57,.CZ 4556 4427,.CZ 57 4427],
.CX 4556 57,
.CX 4427 57
]
def block18:Program:=[
.measureX 4427 [] [.CZ 4555 56,.CZ 4555 4426,.CZ 56 4426],
.CX 4555 56,
.CX 4426 56,
.measureX 4426 [] [.CZ 4554 55,.CZ 4554 4425,.CZ 55 4425],
.CX 4554 55,
.CX 4425 55,
.measureX 4425 [] [.CZ 4553 54,.CZ 4553 4424,.CZ 54 4424],
.CX 4553 54,
.CX 4424 54,
.measureX 4424 [] [.CZ 4552 53,.CZ 4552 4423,.CZ 53 4423],
.CX 4552 53,
.CX 4423 53,
.measureX 4423 [] [.CZ 4551 52,.CZ 4551 4422,.CZ 52 4422],
.CX 4551 52,
.CX 4422 52,
.measureX 4422 [] [.CZ 4550 51,.CZ 4550 4421,.CZ 51 4421],
.CX 4550 51,
.CX 4421 51,
.measureX 4421 [] [.CZ 4549 50,.CZ 4549 4420,.CZ 50 4420],
.CX 4549 50,
.CX 4420 50,
.measureX 4420 [] [.CZ 4548 49,.CZ 4548 4419,.CZ 49 4419],
.CX 4548 49,
.CX 4419 49,
.measureX 4419 [] [.CZ 4547 48,.CZ 4547 4418,.CZ 48 4418],
.CX 4547 48,
.CX 4418 48,
.measureX 4418 [] [.CZ 4546 47,.CZ 4546 4417,.CZ 47 4417],
.CX 4546 47,
.CX 4417 47,
.measureX 4417 [] [.CZ 4545 46,.CZ 4545 4416,.CZ 46 4416],
.CX 4545 46,
.CX 4416 46,
.measureX 4416 [] [.CZ 4544 45,.CZ 4544 4415,.CZ 45 4415],
.CX 4544 45,
.CX 4415 45,
.measureX 4415 [] [.CZ 4543 44,.CZ 4543 4414,.CZ 44 4414],
.CX 4543 44,
.CX 4414 44,
.measureX 4414 [] [.CZ 4542 43,.CZ 4542 4413,.CZ 43 4413],
.CX 4542 43,
.CX 4413 43,
.measureX 4413 [] [.CZ 4541 42,.CZ 4541 4412,.CZ 42 4412],
.CX 4541 42,
.CX 4412 42,
.measureX 4412 [] [.CZ 4540 41,.CZ 4540 4411,.CZ 41 4411],
.CX 4540 41,
.CX 4411 41,
.measureX 4411 [] [.CZ 4539 40,.CZ 4539 4410,.CZ 40 4410],
.CX 4539 40,
.CX 4410 40,
.measureX 4410 [] [.CZ 4538 39,.CZ 4538 4409,.CZ 39 4409],
.CX 4538 39,
.CX 4409 39,
.measureX 4409 [] [.CZ 4537 38,.CZ 4537 4408,.CZ 38 4408],
.CX 4537 38,
.CX 4408 38,
.measureX 4408 [] [.CZ 4536 37,.CZ 4536 4407,.CZ 37 4407],
.CX 4536 37,
.CX 4407 37,
.measureX 4407 [] [.CZ 4535 36,.CZ 4535 4406,.CZ 36 4406],
.CX 4535 36,
.CX 4406 36,
.measureX 4406 [] [.CZ 4534 35,.CZ 4534 4405,.CZ 35 4405],
.CX 4534 35,
.CX 4405 35,
.measureX 4405 [] [.CZ 4533 34,.CZ 4533 4404,.CZ 34 4404],
.CX 4533 34,
.CX 4404 34,
.measureX 4404 [] [.CZ 4532 33,.CZ 4532 4403,.CZ 33 4403],
.CX 4532 33,
.CX 4403 33,
.measureX 4403 [] [.CZ 4531 32,.CZ 4531 4402,.CZ 32 4402],
.CX 4531 32,
.CX 4402 32,
.measureX 4402 [] [.CZ 4530 31,.CZ 4530 4401,.CZ 31 4401],
.CX 4530 31,
.CX 4401 31,
.measureX 4401 [] [.CZ 4529 30,.CZ 4529 4400,.CZ 30 4400],
.CX 4529 30,
.CX 4400 30,
.measureX 4400 [] [.CZ 4528 29,.CZ 4528 4399,.CZ 29 4399],
.CX 4528 29,
.CX 4399 29,
.measureX 4399 [] [.CZ 4527 28,.CZ 4527 4398,.CZ 28 4398],
.CX 4527 28,
.CX 4398 28,
.measureX 4398 [] [.CZ 4526 27,.CZ 4526 4397,.CZ 27 4397],
.CX 4526 27,
.CX 4397 27,
.measureX 4397 [] [.CZ 4525 26,.CZ 4525 4396,.CZ 26 4396],
.CX 4525 26,
.CX 4396 26,
.measureX 4396 [] [.CZ 4524 25,.CZ 4524 4395,.CZ 25 4395],
.CX 4524 25,
.CX 4395 25,
.measureX 4395 [] [.CZ 4523 24,.CZ 4523 4394,.CZ 24 4394],
.CX 4523 24,
.CX 4394 24,
.measureX 4394 [] [.CZ 4522 23,.CZ 4522 4393,.CZ 23 4393],
.CX 4522 23,
.CX 4393 23,
.measureX 4393 [] [.CZ 4521 22,.CZ 4521 4392,.CZ 22 4392],
.CX 4521 22,
.CX 4392 22,
.measureX 4392 [] [.CZ 4520 21,.CZ 4520 4391,.CZ 21 4391],
.CX 4520 21,
.CX 4391 21,
.measureX 4391 [] [.CZ 4519 20,.CZ 4519 4390,.CZ 20 4390],
.CX 4519 20,
.CX 4390 20,
.measureX 4390 [] [.CZ 4518 19,.CZ 4518 4389,.CZ 19 4389],
.CX 4518 19,
.CX 4389 19,
.measureX 4389 [] [.CZ 4517 18,.CZ 4517 4388,.CZ 18 4388],
.CX 4517 18,
.CX 4388 18,
.measureX 4388 [] [.CZ 4516 17,.CZ 4516 4387,.CZ 17 4387],
.CX 4516 17,
.CX 4387 17,
.measureX 4387 [] [.CZ 4515 16,.CZ 4515 4386,.CZ 16 4386],
.CX 4515 16,
.CX 4386 16,
.measureX 4386 [] [.CZ 4514 15,.CZ 4514 4385,.CZ 15 4385],
.CX 4514 15,
.CX 4385 15,
.measureX 4385 [] [.CZ 4513 14,.CZ 4513 4384,.CZ 14 4384],
.CX 4513 14
]
def block19:Program:=[
.CX 4384 14,
.measureX 4384 [] [.CZ 4512 13,.CZ 4512 4383,.CZ 13 4383],
.CX 4512 13,
.CX 4383 13,
.measureX 4383 [] [.CZ 4511 12,.CZ 4511 4382,.CZ 12 4382],
.CX 4511 12,
.CX 4382 12,
.measureX 4382 [] [.CZ 4510 11,.CZ 4510 4381,.CZ 11 4381],
.CX 4510 11,
.CX 4381 11,
.measureX 4381 [] [.CZ 4509 10,.CZ 4509 4380,.CZ 10 4380],
.CX 4509 10,
.CX 4380 10,
.measureX 4380 [] [.CZ 4508 9,.CZ 4508 4379,.CZ 9 4379],
.CX 4508 9,
.CX 4379 9,
.measureX 4379 [] [.CZ 4507 8,.CZ 4507 4378,.CZ 8 4378],
.CX 4507 8,
.CX 4378 8,
.measureX 4378 [] [.CZ 4506 7,.CZ 4506 4377,.CZ 7 4377],
.CX 4506 7,
.CX 4377 7,
.measureX 4377 [] [.CZ 4505 6,.CZ 4505 4376,.CZ 6 4376],
.CX 4505 6,
.CX 4376 6,
.measureX 4376 [] [.CZ 5 4375],
.CX 4375 5,
.measureX 4375 [] [.CZ 4 4374],
.CX 4374 4,
.measureX 4374 [] [.CZ 3 4373],
.CX 4373 3,
.measureX 4373 [] [.CZ 2 4760],
.CX 4760 2,
.CX 4758 4762,
.X 4762,
.CX 4762 2,
.CX 4762 4760,
.CCX 2 4760 4373,
.CX 4762 4373,
.CX 4762 4760,
.CX 4762 2,
.CX 4762 3,
.CX 4762 4373,
.CCX 3 4373 4374,
.CX 4762 4374,
.CX 4762 4373,
.CX 4762 3,
.CX 4762 4,
.CX 4762 4374,
.CCX 4 4374 4375,
.CX 4762 4375,
.CX 4762 4374,
.CX 4762 4,
.CX 4762 5,
.CX 4762 4375,
.CCX 5 4375 4376,
.CX 4762 4376,
.CX 4762 4375,
.CX 4762 5,
.CCX 6 4376 4377,
.CX 4762 7,
.CX 4762 4377,
.CCX 7 4377 4378,
.CX 4762 4378,
.CX 4762 4377,
.CX 4762 7,
.CCX 8 4378 4379,
.CCX 9 4379 4380,
.CCX 10 4380 4381,
.CCX 11 4381 4382,
.CX 4762 12,
.CX 4762 4382,
.CCX 12 4382 4383,
.CX 4762 4383,
.CX 4762 4382,
.CX 4762 12,
.CX 4762 13,
.CX 4762 4383,
.CCX 13 4383 4384,
.CX 4762 4384,
.CX 4762 4383,
.CX 4762 13,
.CX 4762 14,
.CX 4762 4384,
.CCX 14 4384 4385,
.CX 4762 4385,
.CX 4762 4384,
.CX 4762 14,
.CX 4762 15,
.CX 4762 4385,
.CCX 15 4385 4386,
.CX 4762 4386,
.CX 4762 4385,
.CX 4762 15,
.CX 4762 16,
.CX 4762 4386,
.CCX 16 4386 4387,
.CX 4762 4387,
.CX 4762 4386,
.CX 4762 16,
.CX 4762 17,
.CX 4762 4387,
.CCX 17 4387 4388,
.CX 4762 4388,
.CX 4762 4387,
.CX 4762 17,
.CX 4762 18,
.CX 4762 4388,
.CCX 18 4388 4389,
.CX 4762 4389,
.CX 4762 4388,
.CX 4762 18,
.CX 4762 19,
.CX 4762 4389,
.CCX 19 4389 4390,
.CX 4762 4390,
.CX 4762 4389,
.CX 4762 19,
.CX 4762 20,
.CX 4762 4390,
.CCX 20 4390 4391,
.CX 4762 4391,
.CX 4762 4390,
.CX 4762 20
]
def block20:Program:=[
.CX 4762 21,
.CX 4762 4391,
.CCX 21 4391 4392,
.CX 4762 4392,
.CX 4762 4391,
.CX 4762 21,
.CX 4762 22,
.CX 4762 4392,
.CCX 22 4392 4393,
.CX 4762 4393,
.CX 4762 4392,
.CX 4762 22,
.CX 4762 23,
.CX 4762 4393,
.CCX 23 4393 4394,
.CX 4762 4394,
.CX 4762 4393,
.CX 4762 23,
.CX 4762 24,
.CX 4762 4394,
.CCX 24 4394 4395,
.CX 4762 4395,
.CX 4762 4394,
.CX 4762 24,
.CX 4762 25,
.CX 4762 4395,
.CCX 25 4395 4396,
.CX 4762 4396,
.CX 4762 4395,
.CX 4762 25,
.CX 4762 26,
.CX 4762 4396,
.CCX 26 4396 4397,
.CX 4762 4397,
.CX 4762 4396,
.CX 4762 26,
.CX 4762 27,
.CX 4762 4397,
.CCX 27 4397 4398,
.CX 4762 4398,
.CX 4762 4397,
.CX 4762 27,
.CX 4762 28,
.CX 4762 4398,
.CCX 28 4398 4399,
.CX 4762 4399,
.CX 4762 4398,
.CX 4762 28,
.CX 4762 29,
.CX 4762 4399,
.CCX 29 4399 4400,
.CX 4762 4400,
.CX 4762 4399,
.CX 4762 29,
.CX 4762 30,
.CX 4762 4400,
.CCX 30 4400 4401,
.CX 4762 4401,
.CX 4762 4400,
.CX 4762 30,
.CX 4762 31,
.CX 4762 4401,
.CCX 31 4401 4402,
.CX 4762 4402,
.CX 4762 4401,
.CX 4762 31,
.CX 4762 32,
.CX 4762 4402,
.CCX 32 4402 4403,
.CX 4762 4403,
.CX 4762 4402,
.CX 4762 32,
.CX 4762 33,
.CX 4762 4403,
.CCX 33 4403 4404,
.CX 4762 4404,
.CX 4762 4403,
.CX 4762 33,
.CCX 34 4404 4405,
.CX 4762 35,
.CX 4762 4405,
.CCX 35 4405 4406,
.CX 4762 4406,
.CX 4762 4405,
.CX 4762 35,
.CX 4762 36,
.CX 4762 4406,
.CCX 36 4406 4407,
.CX 4762 4407,
.CX 4762 4406,
.CX 4762 36,
.CX 4762 37,
.CX 4762 4407,
.CCX 37 4407 4408,
.CX 4762 4408,
.CX 4762 4407,
.CX 4762 37,
.CX 4762 38,
.CX 4762 4408,
.CCX 38 4408 4409,
.CX 4762 4409,
.CX 4762 4408,
.CX 4762 38,
.CX 4762 39,
.CX 4762 4409,
.CCX 39 4409 4410,
.CX 4762 4410,
.CX 4762 4409,
.CX 4762 39,
.CX 4762 40,
.CX 4762 4410,
.CCX 40 4410 4411,
.CX 4762 4411,
.CX 4762 4410,
.CX 4762 40,
.CX 4762 41,
.CX 4762 4411,
.CCX 41 4411 4412,
.CX 4762 4412,
.CX 4762 4411,
.CX 4762 41,
.CX 4762 42,
.CX 4762 4412,
.CCX 42 4412 4413,
.CX 4762 4413,
.CX 4762 4412,
.CX 4762 42
]
def block21:Program:=[
.CX 4762 43,
.CX 4762 4413,
.CCX 43 4413 4414,
.CX 4762 4414,
.CX 4762 4413,
.CX 4762 43,
.CX 4762 44,
.CX 4762 4414,
.CCX 44 4414 4415,
.CX 4762 4415,
.CX 4762 4414,
.CX 4762 44,
.CX 4762 45,
.CX 4762 4415,
.CCX 45 4415 4416,
.CX 4762 4416,
.CX 4762 4415,
.CX 4762 45,
.CX 4762 46,
.CX 4762 4416,
.CCX 46 4416 4417,
.CX 4762 4417,
.CX 4762 4416,
.CX 4762 46,
.CX 4762 47,
.CX 4762 4417,
.CCX 47 4417 4418,
.CX 4762 4418,
.CX 4762 4417,
.CX 4762 47,
.CX 4762 48,
.CX 4762 4418,
.CCX 48 4418 4419,
.CX 4762 4419,
.CX 4762 4418,
.CX 4762 48,
.CX 4762 49,
.CX 4762 4419,
.CCX 49 4419 4420,
.CX 4762 4420,
.CX 4762 4419,
.CX 4762 49,
.CX 4762 50,
.CX 4762 4420,
.CCX 50 4420 4421,
.CX 4762 4421,
.CX 4762 4420,
.CX 4762 50,
.CX 4762 51,
.CX 4762 4421,
.CCX 51 4421 4422,
.CX 4762 4422,
.CX 4762 4421,
.CX 4762 51,
.CX 4762 52,
.CX 4762 4422,
.CCX 52 4422 4423,
.CX 4762 4423,
.CX 4762 4422,
.CX 4762 52,
.CX 4762 53,
.CX 4762 4423,
.CCX 53 4423 4424,
.CX 4762 4424,
.CX 4762 4423,
.CX 4762 53,
.CX 4762 54,
.CX 4762 4424,
.CCX 54 4424 4425,
.CX 4762 4425,
.CX 4762 4424,
.CX 4762 54,
.CX 4762 55,
.CX 4762 4425,
.CCX 55 4425 4426,
.CX 4762 4426,
.CX 4762 4425,
.CX 4762 55,
.CX 4762 56,
.CX 4762 4426,
.CCX 56 4426 4427,
.CX 4762 4427,
.CX 4762 4426,
.CX 4762 56,
.CX 4762 57,
.CX 4762 4427,
.CCX 57 4427 4428,
.CX 4762 4428,
.CX 4762 4427,
.CX 4762 57,
.CX 4762 58,
.CX 4762 4428,
.CCX 58 4428 4429,
.CX 4762 4429,
.CX 4762 4428,
.CX 4762 58,
.CX 4762 59,
.CX 4762 4429,
.CCX 59 4429 4430,
.CX 4762 4430,
.CX 4762 4429,
.CX 4762 59,
.CX 4762 60,
.CX 4762 4430,
.CCX 60 4430 4431,
.CX 4762 4431,
.CX 4762 4430,
.CX 4762 60,
.CX 4762 61,
.CX 4762 4431,
.CCX 61 4431 4432,
.CX 4762 4432,
.CX 4762 4431,
.CX 4762 61,
.CX 4762 62,
.CX 4762 4432,
.CCX 62 4432 4433,
.CX 4762 4433,
.CX 4762 4432,
.CX 4762 62,
.CX 4762 63,
.CX 4762 4433,
.CCX 63 4433 4434,
.CX 4762 4434,
.CX 4762 4433,
.CX 4762 63
]
def block22:Program:=[
.CX 4762 64,
.CX 4762 4434,
.CCX 64 4434 4435,
.CX 4762 4435,
.CX 4762 4434,
.CX 4762 64,
.CX 4762 65,
.CX 4762 4435,
.CCX 65 4435 4436,
.CX 4762 4436,
.CX 4762 4435,
.CX 4762 65,
.CX 4762 66,
.CX 4762 4436,
.CCX 66 4436 4437,
.CX 4762 4437,
.CX 4762 4436,
.CX 4762 66,
.CX 4762 67,
.CX 4762 4437,
.CCX 67 4437 4438,
.CX 4762 4438,
.CX 4762 4437,
.CX 4762 67,
.CX 4762 68,
.CX 4762 4438,
.CCX 68 4438 4439,
.CX 4762 4439,
.CX 4762 4438,
.CX 4762 68,
.CX 4762 69,
.CX 4762 4439,
.CCX 69 4439 4440,
.CX 4762 4440,
.CX 4762 4439,
.CX 4762 69,
.CX 4762 70,
.CX 4762 4440,
.CCX 70 4440 4441,
.CX 4762 4441,
.CX 4762 4440,
.CX 4762 70,
.CX 4762 71,
.CX 4762 4441,
.CCX 71 4441 4442,
.CX 4762 4442,
.CX 4762 4441,
.CX 4762 71,
.CX 4762 72,
.CX 4762 4442,
.CCX 72 4442 4443,
.CX 4762 4443,
.CX 4762 4442,
.CX 4762 72,
.CX 4762 73,
.CX 4762 4443,
.CCX 73 4443 4444,
.CX 4762 4444,
.CX 4762 4443,
.CX 4762 73,
.CX 4762 74,
.CX 4762 4444,
.CCX 74 4444 4445,
.CX 4762 4445,
.CX 4762 4444,
.CX 4762 74,
.CX 4762 75,
.CX 4762 4445,
.CCX 75 4445 4446,
.CX 4762 4446,
.CX 4762 4445,
.CX 4762 75,
.CX 4762 76,
.CX 4762 4446,
.CCX 76 4446 4447,
.CX 4762 4447,
.CX 4762 4446,
.CX 4762 76,
.CX 4762 77,
.CX 4762 4447,
.CCX 77 4447 4448,
.CX 4762 4448,
.CX 4762 4447,
.CX 4762 77,
.CX 4762 78,
.CX 4762 4448,
.CCX 78 4448 4449,
.CX 4762 4449,
.CX 4762 4448,
.CX 4762 78,
.CX 4762 79,
.CX 4762 4449,
.CCX 79 4449 4450,
.CX 4762 4450,
.CX 4762 4449,
.CX 4762 79,
.CX 4762 80,
.CX 4762 4450,
.CCX 80 4450 4451,
.CX 4762 4451,
.CX 4762 4450,
.CX 4762 80,
.CX 4762 81,
.CX 4762 4451,
.CCX 81 4451 4452,
.CX 4762 4452,
.CX 4762 4451,
.CX 4762 81,
.CX 4762 82,
.CX 4762 4452,
.CCX 82 4452 4453,
.CX 4762 4453,
.CX 4762 4452,
.CX 4762 82,
.CX 4762 83,
.CX 4762 4453,
.CCX 83 4453 4454,
.CX 4762 4454,
.CX 4762 4453,
.CX 4762 83,
.CX 4762 84,
.CX 4762 4454,
.CCX 84 4454 4455,
.CX 4762 4455,
.CX 4762 4454,
.CX 4762 84
]
def block23:Program:=[
.CX 4762 85,
.CX 4762 4455,
.CCX 85 4455 4456,
.CX 4762 4456,
.CX 4762 4455,
.CX 4762 85,
.CX 4762 86,
.CX 4762 4456,
.CCX 86 4456 4457,
.CX 4762 4457,
.CX 4762 4456,
.CX 4762 86,
.CX 4762 87,
.CX 4762 4457,
.CCX 87 4457 4458,
.CX 4762 4458,
.CX 4762 4457,
.CX 4762 87,
.CX 4762 88,
.CX 4762 4458,
.CCX 88 4458 4459,
.CX 4762 4459,
.CX 4762 4458,
.CX 4762 88,
.CX 4762 89,
.CX 4762 4459,
.CCX 89 4459 4460,
.CX 4762 4460,
.CX 4762 4459,
.CX 4762 89,
.CX 4762 90,
.CX 4762 4460,
.CCX 90 4460 4461,
.CX 4762 4461,
.CX 4762 4460,
.CX 4762 90,
.CX 4762 91,
.CX 4762 4461,
.CCX 91 4461 4462,
.CX 4762 4462,
.CX 4762 4461,
.CX 4762 91,
.CX 4762 92,
.CX 4762 4462,
.CCX 92 4462 4463,
.CX 4762 4463,
.CX 4762 4462,
.CX 4762 92,
.CX 4762 93,
.CX 4762 4463,
.CCX 93 4463 4464,
.CX 4762 4464,
.CX 4762 4463,
.CX 4762 93,
.CX 4762 94,
.CX 4762 4464,
.CCX 94 4464 4465,
.CX 4762 4465,
.CX 4762 4464,
.CX 4762 94,
.CX 4762 95,
.CX 4762 4465,
.CCX 95 4465 4466,
.CX 4762 4466,
.CX 4762 4465,
.CX 4762 95,
.CX 4762 96,
.CX 4762 4466,
.CCX 96 4466 4467,
.CX 4762 4467,
.CX 4762 4466,
.CX 4762 96,
.CX 4762 97,
.CX 4762 4467,
.CCX 97 4467 4468,
.CX 4762 4468,
.CX 4762 4467,
.CX 4762 97,
.CX 4762 98,
.CX 4762 4468,
.CCX 98 4468 4469,
.CX 4762 4469,
.CX 4762 4468,
.CX 4762 98,
.CX 4762 99,
.CX 4762 4469,
.CCX 99 4469 4470,
.CX 4762 4470,
.CX 4762 4469,
.CX 4762 99,
.CX 4762 100,
.CX 4762 4470,
.CCX 100 4470 4471,
.CX 4762 4471,
.CX 4762 4470,
.CX 4762 100,
.CX 4762 101,
.CX 4762 4471,
.CCX 101 4471 4472,
.CX 4762 4472,
.CX 4762 4471,
.CX 4762 101,
.CX 4762 102,
.CX 4762 4472,
.CCX 102 4472 4473,
.CX 4762 4473,
.CX 4762 4472,
.CX 4762 102,
.CX 4762 103,
.CX 4762 4473,
.CCX 103 4473 4474,
.CX 4762 4474,
.CX 4762 4473,
.CX 4762 103,
.CX 4762 104,
.CX 4762 4474,
.CCX 104 4474 4475,
.CX 4762 4475,
.CX 4762 4474,
.CX 4762 104,
.CX 4762 105,
.CX 4762 4475,
.CCX 105 4475 4476,
.CX 4762 4476,
.CX 4762 4475,
.CX 4762 105
]
def block24:Program:=[
.CX 4762 106,
.CX 4762 4476,
.CCX 106 4476 4477,
.CX 4762 4477,
.CX 4762 4476,
.CX 4762 106,
.CX 4762 107,
.CX 4762 4477,
.CCX 107 4477 4478,
.CX 4762 4478,
.CX 4762 4477,
.CX 4762 107,
.CX 4762 108,
.CX 4762 4478,
.CCX 108 4478 4479,
.CX 4762 4479,
.CX 4762 4478,
.CX 4762 108,
.CX 4762 109,
.CX 4762 4479,
.CCX 109 4479 4480,
.CX 4762 4480,
.CX 4762 4479,
.CX 4762 109,
.CX 4762 110,
.CX 4762 4480,
.CCX 110 4480 4481,
.CX 4762 4481,
.CX 4762 4480,
.CX 4762 110,
.CX 4762 111,
.CX 4762 4481,
.CCX 111 4481 4482,
.CX 4762 4482,
.CX 4762 4481,
.CX 4762 111,
.CX 4762 112,
.CX 4762 4482,
.CCX 112 4482 4483,
.CX 4762 4483,
.CX 4762 4482,
.CX 4762 112,
.CX 4762 113,
.CX 4762 4483,
.CCX 113 4483 4484,
.CX 4762 4484,
.CX 4762 4483,
.CX 4762 113,
.CX 4762 114,
.CX 4762 4484,
.CCX 114 4484 4485,
.CX 4762 4485,
.CX 4762 4484,
.CX 4762 114,
.CX 4762 115,
.CX 4762 4485,
.CCX 115 4485 4486,
.CX 4762 4486,
.CX 4762 4485,
.CX 4762 115,
.CX 4762 116,
.CX 4762 4486,
.CCX 116 4486 4487,
.CX 4762 4487,
.CX 4762 4486,
.CX 4762 116,
.CX 4762 117,
.CX 4762 4487,
.CCX 117 4487 4488,
.CX 4762 4488,
.CX 4762 4487,
.CX 4762 117,
.CX 4762 118,
.CX 4762 4488,
.CCX 118 4488 4489,
.CX 4762 4489,
.CX 4762 4488,
.CX 4762 118,
.CX 4762 119,
.CX 4762 4489,
.CCX 119 4489 4490,
.CX 4762 4490,
.CX 4762 4489,
.CX 4762 119,
.CX 4762 120,
.CX 4762 4490,
.CCX 120 4490 4491,
.CX 4762 4491,
.CX 4762 4490,
.CX 4762 120,
.CX 4762 121,
.CX 4762 4491,
.CCX 121 4491 4492,
.CX 4762 4492,
.CX 4762 4491,
.CX 4762 121,
.CX 4762 122,
.CX 4762 4492,
.CCX 122 4492 4493,
.CX 4762 4493,
.CX 4762 4492,
.CX 4762 122,
.CX 4762 123,
.CX 4762 4493,
.CCX 123 4493 4494,
.CX 4762 4494,
.CX 4762 4493,
.CX 4762 123,
.CX 4762 124,
.CX 4762 4494,
.CCX 124 4494 4495,
.CX 4762 4495,
.CX 4762 4494,
.CX 4762 124,
.CX 4762 125,
.CX 4762 4495,
.CCX 125 4495 4496,
.CX 4762 4496,
.CX 4762 4495,
.CX 4762 125,
.CX 4762 126,
.CX 4762 4496,
.CCX 126 4496 4497,
.CX 4762 4497,
.CX 4762 4496,
.CX 4762 126
]
def block25:Program:=[
.CX 4762 127,
.CX 4762 4497,
.CCX 127 4497 4498,
.CX 4762 4498,
.CX 4762 4497,
.CX 4762 127,
.CX 4762 128,
.CX 4762 4498,
.CCX 128 4498 4499,
.CX 4762 4499,
.CX 4762 4498,
.CX 4762 128,
.CX 4762 129,
.CX 4762 4499,
.CCX 129 4499 4500,
.CX 4762 4500,
.CX 4762 4499,
.CX 4762 129,
.CX 4762 130,
.CX 4762 4500,
.CCX 130 4500 4764,
.CX 4762 4764,
.CX 4762 4500,
.CX 4762 130,
.CX 4762 131,
.CX 4762 4764,
.CCX 131 4764 4765,
.CX 4762 4765,
.CX 4762 4764,
.CX 4762 131,
.CX 4762 132,
.CX 4762 4765,
.CCX 132 4765 4766,
.CX 4762 4766,
.CX 4762 4765,
.CX 4762 132,
.CX 4762 133,
.CX 4762 4766,
.CCX 133 4766 4767,
.CX 4762 4767,
.CX 4762 4766,
.CX 4762 133,
.CX 4762 134,
.CX 4762 4767,
.CCX 134 4767 4768,
.CX 4762 4768,
.CX 4762 4767,
.CX 4762 134,
.CX 4762 135,
.CX 4762 4768,
.CCX 135 4768 4769,
.CX 4762 4769,
.CX 4762 4768,
.CX 4762 135,
.CX 4762 136,
.CX 4762 4769,
.CCX 136 4769 4770,
.CX 4762 4770,
.CX 4762 4769,
.CX 4762 136,
.CX 4762 137,
.CX 4762 4770,
.CCX 137 4770 4771,
.CX 4762 4771,
.CX 4762 4770,
.CX 4762 137,
.CX 4762 138,
.CX 4762 4771,
.CCX 138 4771 4772,
.CX 4762 4772,
.CX 4762 4771,
.CX 4762 138,
.CX 4762 139,
.CX 4762 4772,
.CCX 139 4772 4773,
.CX 4762 4773,
.CX 4762 4772,
.CX 4762 139,
.CX 4762 140,
.CX 4762 4773,
.CCX 140 4773 4774,
.CX 4762 4774,
.CX 4762 4773,
.CX 4762 140,
.CX 4762 141,
.CX 4762 4774,
.CCX 141 4774 4775,
.CX 4762 4775,
.CX 4762 4774,
.CX 4762 141,
.CX 4762 142,
.CX 4762 4775,
.CCX 142 4775 4776,
.CX 4762 4776,
.CX 4762 4775,
.CX 4762 142,
.CX 4762 143,
.CX 4762 4776,
.CCX 143 4776 4777,
.CX 4762 4777,
.CX 4762 4776,
.CX 4762 143,
.CX 4762 144,
.CX 4762 4777,
.CCX 144 4777 4778,
.CX 4762 4778,
.CX 4762 4777,
.CX 4762 144,
.CX 4762 145,
.CX 4762 4778,
.CCX 145 4778 4779,
.CX 4762 4779,
.CX 4762 4778,
.CX 4762 145,
.CX 4762 146,
.CX 4762 4779,
.CCX 146 4779 4780,
.CX 4762 4780,
.CX 4762 4779,
.CX 4762 146,
.CX 4762 147,
.CX 4762 4780,
.CCX 147 4780 4781,
.CX 4762 4781,
.CX 4762 4780,
.CX 4762 147
]
def block26:Program:=[
.CX 4762 148,
.CX 4762 4781,
.CCX 148 4781 4782,
.CX 4762 4782,
.CX 4762 4781,
.CX 4762 148,
.CX 4762 149,
.CX 4762 4782,
.CCX 149 4782 4783,
.CX 4762 4783,
.CX 4762 4782,
.CX 4762 149,
.CX 4762 150,
.CX 4762 4783,
.CCX 150 4783 4784,
.CX 4762 4784,
.CX 4762 4783,
.CX 4762 150,
.CX 4762 151,
.CX 4762 4784,
.CCX 151 4784 4785,
.CX 4762 4785,
.CX 4762 4784,
.CX 4762 151,
.CX 4762 152,
.CX 4762 4785,
.CCX 152 4785 4786,
.CX 4762 4786,
.CX 4762 4785,
.CX 4762 152,
.CX 4762 153,
.CX 4762 4786,
.CCX 153 4786 4787,
.CX 4762 4787,
.CX 4762 4786,
.CX 4762 153,
.CX 4762 154,
.CX 4762 4787,
.CCX 154 4787 4788,
.CX 4762 4788,
.CX 4762 4787,
.CX 4762 154,
.CX 4762 155,
.CX 4762 4788,
.CCX 155 4788 4789,
.CX 4762 4789,
.CX 4762 4788,
.CX 4762 155,
.CX 4762 156,
.CX 4762 4789,
.CCX 156 4789 4790,
.CX 4762 4790,
.CX 4762 4789,
.CX 4762 156,
.CX 4762 157,
.CX 4762 4790,
.CCX 157 4790 4791,
.CX 4762 4791,
.CX 4762 4790,
.CX 4762 157,
.CX 4762 158,
.CX 4762 4791,
.CCX 158 4791 4792,
.CX 4762 4792,
.CX 4762 4791,
.CX 4762 158,
.CX 4762 159,
.CX 4762 4792,
.CCX 159 4792 4793,
.CX 4762 4793,
.CX 4762 4792,
.CX 4762 159,
.CX 4762 160,
.CX 4762 4793,
.CCX 160 4793 4794,
.CX 4762 4794,
.CX 4762 4793,
.CX 4762 160,
.CX 4762 161,
.CX 4762 4794,
.CCX 161 4794 4795,
.CX 4762 4795,
.CX 4762 4794,
.CX 4762 161,
.CX 4762 162,
.CX 4762 4795,
.CCX 162 4795 4796,
.CX 4762 4796,
.CX 4762 4795,
.CX 4762 162,
.CX 4762 163,
.CX 4762 4796,
.CCX 163 4796 4797,
.CX 4762 4797,
.CX 4762 4796,
.CX 4762 163,
.CX 4762 164,
.CX 4762 4797,
.CCX 164 4797 4798,
.CX 4762 4798,
.CX 4762 4797,
.CX 4762 164,
.CX 4762 165,
.CX 4762 4798,
.CCX 165 4798 4799,
.CX 4762 4799,
.CX 4762 4798,
.CX 4762 165,
.CX 4762 166,
.CX 4762 4799,
.CCX 166 4799 4800,
.CX 4762 4800,
.CX 4762 4799,
.CX 4762 166,
.CX 4762 167,
.CX 4762 4800,
.CCX 167 4800 4801,
.CX 4762 4801,
.CX 4762 4800,
.CX 4762 167,
.CX 4762 168,
.CX 4762 4801,
.CCX 168 4801 4802,
.CX 4762 4802,
.CX 4762 4801,
.CX 4762 168
]
def block27:Program:=[
.CX 4762 169,
.CX 4762 4802,
.CCX 169 4802 4803,
.CX 4762 4803,
.CX 4762 4802,
.CX 4762 169,
.CX 4762 170,
.CX 4762 4803,
.CCX 170 4803 4804,
.CX 4762 4804,
.CX 4762 4803,
.CX 4762 170,
.CX 4762 171,
.CX 4762 4804,
.CCX 171 4804 4805,
.CX 4762 4805,
.CX 4762 4804,
.CX 4762 171,
.CX 4762 172,
.CX 4762 4805,
.CCX 172 4805 4806,
.CX 4762 4806,
.CX 4762 4805,
.CX 4762 172,
.CX 4762 173,
.CX 4762 4806,
.CCX 173 4806 4807,
.CX 4762 4807,
.CX 4762 4806,
.CX 4762 173,
.CX 4762 174,
.CX 4762 4807,
.CCX 174 4807 4808,
.CX 4762 4808,
.CX 4762 4807,
.CX 4762 174,
.CX 4762 175,
.CX 4762 4808,
.CCX 175 4808 4809,
.CX 4762 4809,
.CX 4762 4808,
.CX 4762 175,
.CX 4762 176,
.CX 4762 4809,
.CCX 176 4809 4810,
.CX 4762 4810,
.CX 4762 4809,
.CX 4762 176,
.CX 4762 177,
.CX 4762 4810,
.CCX 177 4810 4811,
.CX 4762 4811,
.CX 4762 4810,
.CX 4762 177,
.CX 4762 178,
.CX 4762 4811,
.CCX 178 4811 4812,
.CX 4762 4812,
.CX 4762 4811,
.CX 4762 178,
.CX 4762 179,
.CX 4762 4812,
.CCX 179 4812 4813,
.CX 4762 4813,
.CX 4762 4812,
.CX 4762 179,
.CX 4762 180,
.CX 4762 4813,
.CCX 180 4813 4814,
.CX 4762 4814,
.CX 4762 4813,
.CX 4762 180,
.CX 4762 181,
.CX 4762 4814,
.CCX 181 4814 4815,
.CX 4762 4815,
.CX 4762 4814,
.CX 4762 181,
.CX 4762 182,
.CX 4762 4815,
.CCX 182 4815 4816,
.CX 4762 4816,
.CX 4762 4815,
.CX 4762 182,
.CX 4762 183,
.CX 4762 4816,
.CCX 183 4816 4817,
.CX 4762 4817,
.CX 4762 4816,
.CX 4762 183,
.CX 4762 184,
.CX 4762 4817,
.CCX 184 4817 4818,
.CX 4762 4818,
.CX 4762 4817,
.CX 4762 184,
.CX 4762 185,
.CX 4762 4818,
.CCX 185 4818 4819,
.CX 4762 4819,
.CX 4762 4818,
.CX 4762 185,
.CX 4762 186,
.CX 4762 4819,
.CCX 186 4819 4820,
.CX 4762 4820,
.CX 4762 4819,
.CX 4762 186,
.CX 4762 187,
.CX 4762 4820,
.CCX 187 4820 4821,
.CX 4762 4821,
.CX 4762 4820,
.CX 4762 187,
.CX 4762 188,
.CX 4762 4821,
.CCX 188 4821 4822,
.CX 4762 4822,
.CX 4762 4821,
.CX 4762 188,
.CX 4762 189,
.CX 4762 4822,
.CCX 189 4822 4823,
.CX 4762 4823,
.CX 4762 4822,
.CX 4762 189
]
def block28:Program:=[
.CX 4762 190,
.CX 4762 4823,
.CCX 190 4823 4824,
.CX 4762 4824,
.CX 4762 4823,
.CX 4762 190,
.CX 4762 191,
.CX 4762 4824,
.CCX 191 4824 4825,
.CX 4762 4825,
.CX 4762 4824,
.CX 4762 191,
.CX 4762 192,
.CX 4762 4825,
.CCX 192 4825 4826,
.CX 4762 4826,
.CX 4762 4825,
.CX 4762 192,
.CX 4762 193,
.CX 4762 4826,
.CCX 193 4826 4827,
.CX 4762 4827,
.CX 4762 4826,
.CX 4762 193,
.CX 4762 194,
.CX 4762 4827,
.CCX 194 4827 4828,
.CX 4762 4828,
.CX 4762 4827,
.CX 4762 194,
.CX 4762 195,
.CX 4762 4828,
.CCX 195 4828 4829,
.CX 4762 4829,
.CX 4762 4828,
.CX 4762 195,
.CX 4762 196,
.CX 4762 4829,
.CCX 196 4829 4830,
.CX 4762 4830,
.CX 4762 4829,
.CX 4762 196,
.CX 4762 197,
.CX 4762 4830,
.CCX 197 4830 4831,
.CX 4762 4831,
.CX 4762 4830,
.CX 4762 197,
.CX 4762 198,
.CX 4762 4831,
.CCX 198 4831 4832,
.CX 4762 4832,
.CX 4762 4831,
.CX 4762 198,
.CX 4762 199,
.CX 4762 4832,
.CCX 199 4832 4833,
.CX 4762 4833,
.CX 4762 4832,
.CX 4762 199,
.CX 4762 200,
.CX 4762 4833,
.CCX 200 4833 4834,
.CX 4762 4834,
.CX 4762 4833,
.CX 4762 200,
.CX 4762 201,
.CX 4762 4834,
.CCX 201 4834 4835,
.CX 4762 4835,
.CX 4762 4834,
.CX 4762 201,
.CX 4762 202,
.CX 4762 4835,
.CCX 202 4835 4836,
.CX 4762 4836,
.CX 4762 4835,
.CX 4762 202,
.CX 4762 203,
.CX 4762 4836,
.CCX 203 4836 4837,
.CX 4762 4837,
.CX 4762 4836,
.CX 4762 203,
.CX 4762 204,
.CX 4762 4837,
.CCX 204 4837 4838,
.CX 4762 4838,
.CX 4762 4837,
.CX 4762 204,
.CX 4762 205,
.CX 4762 4838,
.CCX 205 4838 4839,
.CX 4762 4839,
.CX 4762 4838,
.CX 4762 205,
.CX 4762 206,
.CX 4762 4839,
.CCX 206 4839 4840,
.CX 4762 4840,
.CX 4762 4839,
.CX 4762 206,
.CX 4762 207,
.CX 4762 4840,
.CCX 207 4840 4841,
.CX 4762 4841,
.CX 4762 4840,
.CX 4762 207,
.CX 4762 208,
.CX 4762 4841,
.CCX 208 4841 4842,
.CX 4762 4842,
.CX 4762 4841,
.CX 4762 208,
.CX 4762 209,
.CX 4762 4842,
.CCX 209 4842 4843,
.CX 4762 4843,
.CX 4762 4842,
.CX 4762 209,
.CX 4762 210,
.CX 4762 4843,
.CCX 210 4843 4844,
.CX 4762 4844,
.CX 4762 4843,
.CX 4762 210
]
def block29:Program:=[
.CX 4762 211,
.CX 4762 4844,
.CCX 211 4844 4845,
.CX 4762 4845,
.CX 4762 4844,
.CX 4762 211,
.CX 4762 212,
.CX 4762 4845,
.CCX 212 4845 4846,
.CX 4762 4846,
.CX 4762 4845,
.CX 4762 212,
.CX 4762 213,
.CX 4762 4846,
.CCX 213 4846 4847,
.CX 4762 4847,
.CX 4762 4846,
.CX 4762 213,
.CX 4762 214,
.CX 4762 4847,
.CCX 214 4847 4848,
.CX 4762 4848,
.CX 4762 4847,
.CX 4762 214,
.CX 4762 215,
.CX 4762 4848,
.CCX 215 4848 4849,
.CX 4762 4849,
.CX 4762 4848,
.CX 4762 215,
.CX 4762 216,
.CX 4762 4849,
.CCX 216 4849 4850,
.CX 4762 4850,
.CX 4762 4849,
.CX 4762 216,
.CX 4762 217,
.CX 4762 4850,
.CCX 217 4850 4851,
.CX 4762 4851,
.CX 4762 4850,
.CX 4762 217,
.CX 4762 218,
.CX 4762 4851,
.CCX 218 4851 4852,
.CX 4762 4852,
.CX 4762 4851,
.CX 4762 218,
.CX 4762 219,
.CX 4762 4852,
.CCX 219 4852 4853,
.CX 4762 4853,
.CX 4762 4852,
.CX 4762 219,
.CX 4762 220,
.CX 4762 4853,
.CCX 220 4853 4854,
.CX 4762 4854,
.CX 4762 4853,
.CX 4762 220,
.CX 4762 221,
.CX 4762 4854,
.CCX 221 4854 4855,
.CX 4762 4855,
.CX 4762 4854,
.CX 4762 221,
.CX 4762 222,
.CX 4762 4855,
.CCX 222 4855 4856,
.CX 4762 4856,
.CX 4762 4855,
.CX 4762 222,
.CX 4762 223,
.CX 4762 4856,
.CCX 223 4856 4857,
.CX 4762 4857,
.CX 4762 4856,
.CX 4762 223,
.CX 4762 224,
.CX 4762 4857,
.CCX 224 4857 4858,
.CX 4762 4858,
.CX 4762 4857,
.CX 4762 224,
.CX 4762 225,
.CX 4762 4858,
.CCX 225 4858 4859,
.CX 4762 4859,
.CX 4762 4858,
.CX 4762 225,
.CX 4762 226,
.CX 4762 4859,
.CCX 226 4859 4860,
.CX 4762 4860,
.CX 4762 4859,
.CX 4762 226,
.CX 4762 227,
.CX 4762 4860,
.CCX 227 4860 4861,
.CX 4762 4861,
.CX 4762 4860,
.CX 4762 227,
.CX 4762 228,
.CX 4762 4861,
.CCX 228 4861 4862,
.CX 4762 4862,
.CX 4762 4861,
.CX 4762 228,
.CX 4762 229,
.CX 4762 4862,
.CCX 229 4862 4863,
.CX 4762 4863,
.CX 4762 4862,
.CX 4762 229,
.CX 4762 230,
.CX 4762 4863,
.CCX 230 4863 4864,
.CX 4762 4864,
.CX 4762 4863,
.CX 4762 230,
.CX 4762 231,
.CX 4762 4864,
.CCX 231 4864 4865,
.CX 4762 4865,
.CX 4762 4864,
.CX 4762 231
]
def block30:Program:=[
.CX 4762 232,
.CX 4762 4865,
.CCX 232 4865 4866,
.CX 4762 4866,
.CX 4762 4865,
.CX 4762 232,
.CX 4762 233,
.CX 4762 4866,
.CCX 233 4866 4867,
.CX 4762 4867,
.CX 4762 4866,
.CX 4762 233,
.CX 4762 234,
.CX 4762 4867,
.CCX 234 4867 4868,
.CX 4762 4868,
.CX 4762 4867,
.CX 4762 234,
.CX 4762 235,
.CX 4762 4868,
.CCX 235 4868 4869,
.CX 4762 4869,
.CX 4762 4868,
.CX 4762 235,
.CX 4762 236,
.CX 4762 4869,
.CCX 236 4869 4870,
.CX 4762 4870,
.CX 4762 4869,
.CX 4762 236,
.CX 4762 237,
.CX 4762 4870,
.CCX 237 4870 4871,
.CX 4762 4871,
.CX 4762 4870,
.CX 4762 237,
.CX 4762 238,
.CX 4762 4871,
.CCX 238 4871 4872,
.CX 4762 4872,
.CX 4762 4871,
.CX 4762 238,
.CX 4762 239,
.CX 4762 4872,
.CCX 239 4872 4873,
.CX 4762 4873,
.CX 4762 4872,
.CX 4762 239,
.CX 4762 240,
.CX 4762 4873,
.CCX 240 4873 4874,
.CX 4762 4874,
.CX 4762 4873,
.CX 4762 240,
.CX 4762 241,
.CX 4762 4874,
.CCX 241 4874 4875,
.CX 4762 4875,
.CX 4762 4874,
.CX 4762 241,
.CX 4762 242,
.CX 4762 4875,
.CCX 242 4875 4876,
.CX 4762 4876,
.CX 4762 4875,
.CX 4762 242,
.CX 4762 243,
.CX 4762 4876,
.CCX 243 4876 4877,
.CX 4762 4877,
.CX 4762 4876,
.CX 4762 243,
.CX 4762 244,
.CX 4762 4877,
.CCX 244 4877 4878,
.CX 4762 4878,
.CX 4762 4877,
.CX 4762 244,
.CX 4762 245,
.CX 4762 4878,
.CCX 245 4878 4879,
.CX 4762 4879,
.CX 4762 4878,
.CX 4762 245,
.CX 4762 246,
.CX 4762 4879,
.CCX 246 4879 4880,
.CX 4762 4880,
.CX 4762 4879,
.CX 4762 246,
.CX 4762 247,
.CX 4762 4880,
.CCX 247 4880 4881,
.CX 4762 4881,
.CX 4762 4880,
.CX 4762 247,
.CX 4762 248,
.CX 4762 4881,
.CCX 248 4881 4882,
.CX 4762 4882,
.CX 4762 4881,
.CX 4762 248,
.CX 4762 249,
.CX 4762 4882,
.CCX 249 4882 4883,
.CX 4762 4883,
.CX 4762 4882,
.CX 4762 249,
.CX 4762 250,
.CX 4762 4883,
.CCX 250 4883 4884,
.CX 4762 4884,
.CX 4762 4883,
.CX 4762 250,
.CX 4762 251,
.CX 4762 4884,
.CCX 251 4884 4885,
.CX 4762 4885,
.CX 4762 4884,
.CX 4762 251,
.CX 4762 252,
.CX 4762 4885,
.CCX 252 4885 4886,
.CX 4762 4886,
.CX 4762 4885,
.CX 4762 252
]
def block31:Program:=[
.CX 4762 253,
.CX 4762 4886,
.CCX 253 4886 4887,
.CX 4762 4887,
.CX 4762 4886,
.CX 4762 253,
.CX 4762 254,
.CX 4762 4887,
.CCX 254 4887 4888,
.CX 4762 4888,
.CX 4762 4887,
.CX 4762 254,
.CX 4762 255,
.CX 4762 4888,
.CCX 255 4888 4889,
.CX 4762 4889,
.CX 4762 4888,
.CX 4762 255,
.CX 4762 256,
.CX 4762 4889,
.CCX 256 4889 4757,
.CX 4762 4757,
.CX 4762 4889,
.CX 4762 256,
.CX 4762 257,
.CX 4757 257,
.measureX 4757 [] [.CZ 4762 256,.CZ 4762 4889,.CZ 256 4889],
.CX 4762 256,
.CX 4889 256,
.measureX 4889 [] [.CZ 4762 255,.CZ 4762 4888,.CZ 255 4888],
.CX 4762 255,
.CX 4888 255,
.measureX 4888 [] [.CZ 4762 254,.CZ 4762 4887,.CZ 254 4887],
.CX 4762 254,
.CX 4887 254,
.measureX 4887 [] [.CZ 4762 253,.CZ 4762 4886,.CZ 253 4886],
.CX 4762 253,
.CX 4886 253,
.measureX 4886 [] [.CZ 4762 252,.CZ 4762 4885,.CZ 252 4885],
.CX 4762 252,
.CX 4885 252,
.measureX 4885 [] [.CZ 4762 251,.CZ 4762 4884,.CZ 251 4884],
.CX 4762 251,
.CX 4884 251,
.measureX 4884 [] [.CZ 4762 250,.CZ 4762 4883,.CZ 250 4883],
.CX 4762 250,
.CX 4883 250,
.measureX 4883 [] [.CZ 4762 249,.CZ 4762 4882,.CZ 249 4882],
.CX 4762 249,
.CX 4882 249,
.measureX 4882 [] [.CZ 4762 248,.CZ 4762 4881,.CZ 248 4881],
.CX 4762 248,
.CX 4881 248,
.measureX 4881 [] [.CZ 4762 247,.CZ 4762 4880,.CZ 247 4880],
.CX 4762 247,
.CX 4880 247,
.measureX 4880 [] [.CZ 4762 246,.CZ 4762 4879,.CZ 246 4879],
.CX 4762 246,
.CX 4879 246,
.measureX 4879 [] [.CZ 4762 245,.CZ 4762 4878,.CZ 245 4878],
.CX 4762 245,
.CX 4878 245,
.measureX 4878 [] [.CZ 4762 244,.CZ 4762 4877,.CZ 244 4877],
.CX 4762 244,
.CX 4877 244,
.measureX 4877 [] [.CZ 4762 243,.CZ 4762 4876,.CZ 243 4876],
.CX 4762 243,
.CX 4876 243,
.measureX 4876 [] [.CZ 4762 242,.CZ 4762 4875,.CZ 242 4875],
.CX 4762 242,
.CX 4875 242,
.measureX 4875 [] [.CZ 4762 241,.CZ 4762 4874,.CZ 241 4874],
.CX 4762 241,
.CX 4874 241,
.measureX 4874 [] [.CZ 4762 240,.CZ 4762 4873,.CZ 240 4873],
.CX 4762 240,
.CX 4873 240,
.measureX 4873 [] [.CZ 4762 239,.CZ 4762 4872,.CZ 239 4872],
.CX 4762 239,
.CX 4872 239,
.measureX 4872 [] [.CZ 4762 238,.CZ 4762 4871,.CZ 238 4871],
.CX 4762 238,
.CX 4871 238,
.measureX 4871 [] [.CZ 4762 237,.CZ 4762 4870,.CZ 237 4870],
.CX 4762 237,
.CX 4870 237,
.measureX 4870 [] [.CZ 4762 236,.CZ 4762 4869,.CZ 236 4869],
.CX 4762 236,
.CX 4869 236,
.measureX 4869 [] [.CZ 4762 235,.CZ 4762 4868,.CZ 235 4868],
.CX 4762 235,
.CX 4868 235,
.measureX 4868 [] [.CZ 4762 234,.CZ 4762 4867,.CZ 234 4867],
.CX 4762 234,
.CX 4867 234,
.measureX 4867 [] [.CZ 4762 233,.CZ 4762 4866,.CZ 233 4866],
.CX 4762 233,
.CX 4866 233,
.measureX 4866 [] [.CZ 4762 232,.CZ 4762 4865,.CZ 232 4865],
.CX 4762 232,
.CX 4865 232,
.measureX 4865 [] [.CZ 4762 231,.CZ 4762 4864,.CZ 231 4864],
.CX 4762 231,
.CX 4864 231,
.measureX 4864 [] [.CZ 4762 230,.CZ 4762 4863,.CZ 230 4863],
.CX 4762 230,
.CX 4863 230,
.measureX 4863 [] [.CZ 4762 229,.CZ 4762 4862,.CZ 229 4862],
.CX 4762 229,
.CX 4862 229,
.measureX 4862 [] [.CZ 4762 228,.CZ 4762 4861,.CZ 228 4861],
.CX 4762 228,
.CX 4861 228,
.measureX 4861 [] [.CZ 4762 227,.CZ 4762 4860,.CZ 227 4860],
.CX 4762 227,
.CX 4860 227,
.measureX 4860 [] [.CZ 4762 226,.CZ 4762 4859,.CZ 226 4859],
.CX 4762 226,
.CX 4859 226,
.measureX 4859 [] [.CZ 4762 225,.CZ 4762 4858,.CZ 225 4858],
.CX 4762 225,
.CX 4858 225,
.measureX 4858 [] [.CZ 4762 224,.CZ 4762 4857,.CZ 224 4857],
.CX 4762 224,
.CX 4857 224,
.measureX 4857 [] [.CZ 4762 223,.CZ 4762 4856,.CZ 223 4856],
.CX 4762 223,
.CX 4856 223
]
def block32:Program:=[
.measureX 4856 [] [.CZ 4762 222,.CZ 4762 4855,.CZ 222 4855],
.CX 4762 222,
.CX 4855 222,
.measureX 4855 [] [.CZ 4762 221,.CZ 4762 4854,.CZ 221 4854],
.CX 4762 221,
.CX 4854 221,
.measureX 4854 [] [.CZ 4762 220,.CZ 4762 4853,.CZ 220 4853],
.CX 4762 220,
.CX 4853 220,
.measureX 4853 [] [.CZ 4762 219,.CZ 4762 4852,.CZ 219 4852],
.CX 4762 219,
.CX 4852 219,
.measureX 4852 [] [.CZ 4762 218,.CZ 4762 4851,.CZ 218 4851],
.CX 4762 218,
.CX 4851 218,
.measureX 4851 [] [.CZ 4762 217,.CZ 4762 4850,.CZ 217 4850],
.CX 4762 217,
.CX 4850 217,
.measureX 4850 [] [.CZ 4762 216,.CZ 4762 4849,.CZ 216 4849],
.CX 4762 216,
.CX 4849 216,
.measureX 4849 [] [.CZ 4762 215,.CZ 4762 4848,.CZ 215 4848],
.CX 4762 215,
.CX 4848 215,
.measureX 4848 [] [.CZ 4762 214,.CZ 4762 4847,.CZ 214 4847],
.CX 4762 214,
.CX 4847 214,
.measureX 4847 [] [.CZ 4762 213,.CZ 4762 4846,.CZ 213 4846],
.CX 4762 213,
.CX 4846 213,
.measureX 4846 [] [.CZ 4762 212,.CZ 4762 4845,.CZ 212 4845],
.CX 4762 212,
.CX 4845 212,
.measureX 4845 [] [.CZ 4762 211,.CZ 4762 4844,.CZ 211 4844],
.CX 4762 211,
.CX 4844 211,
.measureX 4844 [] [.CZ 4762 210,.CZ 4762 4843,.CZ 210 4843],
.CX 4762 210,
.CX 4843 210,
.measureX 4843 [] [.CZ 4762 209,.CZ 4762 4842,.CZ 209 4842],
.CX 4762 209,
.CX 4842 209,
.measureX 4842 [] [.CZ 4762 208,.CZ 4762 4841,.CZ 208 4841],
.CX 4762 208,
.CX 4841 208,
.measureX 4841 [] [.CZ 4762 207,.CZ 4762 4840,.CZ 207 4840],
.CX 4762 207,
.CX 4840 207,
.measureX 4840 [] [.CZ 4762 206,.CZ 4762 4839,.CZ 206 4839],
.CX 4762 206,
.CX 4839 206,
.measureX 4839 [] [.CZ 4762 205,.CZ 4762 4838,.CZ 205 4838],
.CX 4762 205,
.CX 4838 205,
.measureX 4838 [] [.CZ 4762 204,.CZ 4762 4837,.CZ 204 4837],
.CX 4762 204,
.CX 4837 204,
.measureX 4837 [] [.CZ 4762 203,.CZ 4762 4836,.CZ 203 4836],
.CX 4762 203,
.CX 4836 203,
.measureX 4836 [] [.CZ 4762 202,.CZ 4762 4835,.CZ 202 4835],
.CX 4762 202,
.CX 4835 202,
.measureX 4835 [] [.CZ 4762 201,.CZ 4762 4834,.CZ 201 4834],
.CX 4762 201,
.CX 4834 201,
.measureX 4834 [] [.CZ 4762 200,.CZ 4762 4833,.CZ 200 4833],
.CX 4762 200,
.CX 4833 200,
.measureX 4833 [] [.CZ 4762 199,.CZ 4762 4832,.CZ 199 4832],
.CX 4762 199,
.CX 4832 199,
.measureX 4832 [] [.CZ 4762 198,.CZ 4762 4831,.CZ 198 4831],
.CX 4762 198,
.CX 4831 198,
.measureX 4831 [] [.CZ 4762 197,.CZ 4762 4830,.CZ 197 4830],
.CX 4762 197,
.CX 4830 197,
.measureX 4830 [] [.CZ 4762 196,.CZ 4762 4829,.CZ 196 4829],
.CX 4762 196,
.CX 4829 196,
.measureX 4829 [] [.CZ 4762 195,.CZ 4762 4828,.CZ 195 4828],
.CX 4762 195,
.CX 4828 195,
.measureX 4828 [] [.CZ 4762 194,.CZ 4762 4827,.CZ 194 4827],
.CX 4762 194,
.CX 4827 194,
.measureX 4827 [] [.CZ 4762 193,.CZ 4762 4826,.CZ 193 4826],
.CX 4762 193,
.CX 4826 193,
.measureX 4826 [] [.CZ 4762 192,.CZ 4762 4825,.CZ 192 4825],
.CX 4762 192,
.CX 4825 192,
.measureX 4825 [] [.CZ 4762 191,.CZ 4762 4824,.CZ 191 4824],
.CX 4762 191,
.CX 4824 191,
.measureX 4824 [] [.CZ 4762 190,.CZ 4762 4823,.CZ 190 4823],
.CX 4762 190,
.CX 4823 190,
.measureX 4823 [] [.CZ 4762 189,.CZ 4762 4822,.CZ 189 4822],
.CX 4762 189,
.CX 4822 189,
.measureX 4822 [] [.CZ 4762 188,.CZ 4762 4821,.CZ 188 4821],
.CX 4762 188,
.CX 4821 188,
.measureX 4821 [] [.CZ 4762 187,.CZ 4762 4820,.CZ 187 4820],
.CX 4762 187,
.CX 4820 187,
.measureX 4820 [] [.CZ 4762 186,.CZ 4762 4819,.CZ 186 4819],
.CX 4762 186,
.CX 4819 186,
.measureX 4819 [] [.CZ 4762 185,.CZ 4762 4818,.CZ 185 4818],
.CX 4762 185,
.CX 4818 185,
.measureX 4818 [] [.CZ 4762 184,.CZ 4762 4817,.CZ 184 4817],
.CX 4762 184,
.CX 4817 184,
.measureX 4817 [] [.CZ 4762 183,.CZ 4762 4816,.CZ 183 4816],
.CX 4762 183,
.CX 4816 183,
.measureX 4816 [] [.CZ 4762 182,.CZ 4762 4815,.CZ 182 4815],
.CX 4762 182,
.CX 4815 182,
.measureX 4815 [] [.CZ 4762 181,.CZ 4762 4814,.CZ 181 4814],
.CX 4762 181,
.CX 4814 181,
.measureX 4814 [] [.CZ 4762 180,.CZ 4762 4813,.CZ 180 4813],
.CX 4762 180
]
def block33:Program:=[
.CX 4813 180,
.measureX 4813 [] [.CZ 4762 179,.CZ 4762 4812,.CZ 179 4812],
.CX 4762 179,
.CX 4812 179,
.measureX 4812 [] [.CZ 4762 178,.CZ 4762 4811,.CZ 178 4811],
.CX 4762 178,
.CX 4811 178,
.measureX 4811 [] [.CZ 4762 177,.CZ 4762 4810,.CZ 177 4810],
.CX 4762 177,
.CX 4810 177,
.measureX 4810 [] [.CZ 4762 176,.CZ 4762 4809,.CZ 176 4809],
.CX 4762 176,
.CX 4809 176,
.measureX 4809 [] [.CZ 4762 175,.CZ 4762 4808,.CZ 175 4808],
.CX 4762 175,
.CX 4808 175,
.measureX 4808 [] [.CZ 4762 174,.CZ 4762 4807,.CZ 174 4807],
.CX 4762 174,
.CX 4807 174,
.measureX 4807 [] [.CZ 4762 173,.CZ 4762 4806,.CZ 173 4806],
.CX 4762 173,
.CX 4806 173,
.measureX 4806 [] [.CZ 4762 172,.CZ 4762 4805,.CZ 172 4805],
.CX 4762 172,
.CX 4805 172,
.measureX 4805 [] [.CZ 4762 171,.CZ 4762 4804,.CZ 171 4804],
.CX 4762 171,
.CX 4804 171,
.measureX 4804 [] [.CZ 4762 170,.CZ 4762 4803,.CZ 170 4803],
.CX 4762 170,
.CX 4803 170,
.measureX 4803 [] [.CZ 4762 169,.CZ 4762 4802,.CZ 169 4802],
.CX 4762 169,
.CX 4802 169,
.measureX 4802 [] [.CZ 4762 168,.CZ 4762 4801,.CZ 168 4801],
.CX 4762 168,
.CX 4801 168,
.measureX 4801 [] [.CZ 4762 167,.CZ 4762 4800,.CZ 167 4800],
.CX 4762 167,
.CX 4800 167,
.measureX 4800 [] [.CZ 4762 166,.CZ 4762 4799,.CZ 166 4799],
.CX 4762 166,
.CX 4799 166,
.measureX 4799 [] [.CZ 4762 165,.CZ 4762 4798,.CZ 165 4798],
.CX 4762 165,
.CX 4798 165,
.measureX 4798 [] [.CZ 4762 164,.CZ 4762 4797,.CZ 164 4797],
.CX 4762 164,
.CX 4797 164,
.measureX 4797 [] [.CZ 4762 163,.CZ 4762 4796,.CZ 163 4796],
.CX 4762 163,
.CX 4796 163,
.measureX 4796 [] [.CZ 4762 162,.CZ 4762 4795,.CZ 162 4795],
.CX 4762 162,
.CX 4795 162,
.measureX 4795 [] [.CZ 4762 161,.CZ 4762 4794,.CZ 161 4794],
.CX 4762 161,
.CX 4794 161,
.measureX 4794 [] [.CZ 4762 160,.CZ 4762 4793,.CZ 160 4793],
.CX 4762 160,
.CX 4793 160,
.measureX 4793 [] [.CZ 4762 159,.CZ 4762 4792,.CZ 159 4792],
.CX 4762 159,
.CX 4792 159,
.measureX 4792 [] [.CZ 4762 158,.CZ 4762 4791,.CZ 158 4791],
.CX 4762 158,
.CX 4791 158,
.measureX 4791 [] [.CZ 4762 157,.CZ 4762 4790,.CZ 157 4790],
.CX 4762 157,
.CX 4790 157,
.measureX 4790 [] [.CZ 4762 156,.CZ 4762 4789,.CZ 156 4789],
.CX 4762 156,
.CX 4789 156,
.measureX 4789 [] [.CZ 4762 155,.CZ 4762 4788,.CZ 155 4788],
.CX 4762 155,
.CX 4788 155,
.measureX 4788 [] [.CZ 4762 154,.CZ 4762 4787,.CZ 154 4787],
.CX 4762 154,
.CX 4787 154,
.measureX 4787 [] [.CZ 4762 153,.CZ 4762 4786,.CZ 153 4786],
.CX 4762 153,
.CX 4786 153,
.measureX 4786 [] [.CZ 4762 152,.CZ 4762 4785,.CZ 152 4785],
.CX 4762 152,
.CX 4785 152,
.measureX 4785 [] [.CZ 4762 151,.CZ 4762 4784,.CZ 151 4784],
.CX 4762 151,
.CX 4784 151,
.measureX 4784 [] [.CZ 4762 150,.CZ 4762 4783,.CZ 150 4783],
.CX 4762 150,
.CX 4783 150,
.measureX 4783 [] [.CZ 4762 149,.CZ 4762 4782,.CZ 149 4782],
.CX 4762 149,
.CX 4782 149,
.measureX 4782 [] [.CZ 4762 148,.CZ 4762 4781,.CZ 148 4781],
.CX 4762 148,
.CX 4781 148,
.measureX 4781 [] [.CZ 4762 147,.CZ 4762 4780,.CZ 147 4780],
.CX 4762 147,
.CX 4780 147,
.measureX 4780 [] [.CZ 4762 146,.CZ 4762 4779,.CZ 146 4779],
.CX 4762 146,
.CX 4779 146,
.measureX 4779 [] [.CZ 4762 145,.CZ 4762 4778,.CZ 145 4778],
.CX 4762 145,
.CX 4778 145,
.measureX 4778 [] [.CZ 4762 144,.CZ 4762 4777,.CZ 144 4777],
.CX 4762 144,
.CX 4777 144,
.measureX 4777 [] [.CZ 4762 143,.CZ 4762 4776,.CZ 143 4776],
.CX 4762 143,
.CX 4776 143,
.measureX 4776 [] [.CZ 4762 142,.CZ 4762 4775,.CZ 142 4775],
.CX 4762 142,
.CX 4775 142,
.measureX 4775 [] [.CZ 4762 141,.CZ 4762 4774,.CZ 141 4774],
.CX 4762 141,
.CX 4774 141,
.measureX 4774 [] [.CZ 4762 140,.CZ 4762 4773,.CZ 140 4773],
.CX 4762 140,
.CX 4773 140,
.measureX 4773 [] [.CZ 4762 139,.CZ 4762 4772,.CZ 139 4772],
.CX 4762 139,
.CX 4772 139,
.measureX 4772 [] [.CZ 4762 138,.CZ 4762 4771,.CZ 138 4771],
.CX 4762 138,
.CX 4771 138,
.measureX 4771 [] [.CZ 4762 137,.CZ 4762 4770,.CZ 137 4770]
]
def block34:Program:=[
.CX 4762 137,
.CX 4770 137,
.measureX 4770 [] [.CZ 4762 136,.CZ 4762 4769,.CZ 136 4769],
.CX 4762 136,
.CX 4769 136,
.measureX 4769 [] [.CZ 4762 135,.CZ 4762 4768,.CZ 135 4768],
.CX 4762 135,
.CX 4768 135,
.measureX 4768 [] [.CZ 4762 134,.CZ 4762 4767,.CZ 134 4767],
.CX 4762 134,
.CX 4767 134,
.measureX 4767 [] [.CZ 4762 133,.CZ 4762 4766,.CZ 133 4766],
.CX 4762 133,
.CX 4766 133,
.measureX 4766 [] [.CZ 4762 132,.CZ 4762 4765,.CZ 132 4765],
.CX 4762 132,
.CX 4765 132,
.measureX 4765 [] [.CZ 4762 131,.CZ 4762 4764,.CZ 131 4764],
.CX 4762 131,
.CX 4764 131,
.measureX 4764 [] [.CZ 4762 130,.CZ 4762 4500,.CZ 130 4500],
.CX 4762 130,
.CX 4500 130,
.measureX 4500 [] [.CZ 4762 129,.CZ 4762 4499,.CZ 129 4499],
.CX 4762 129,
.CX 4499 129,
.measureX 4499 [] [.CZ 4762 128,.CZ 4762 4498,.CZ 128 4498],
.CX 4762 128,
.CX 4498 128,
.measureX 4498 [] [.CZ 4762 127,.CZ 4762 4497,.CZ 127 4497],
.CX 4762 127,
.CX 4497 127,
.measureX 4497 [] [.CZ 4762 126,.CZ 4762 4496,.CZ 126 4496],
.CX 4762 126,
.CX 4496 126,
.measureX 4496 [] [.CZ 4762 125,.CZ 4762 4495,.CZ 125 4495],
.CX 4762 125,
.CX 4495 125,
.measureX 4495 [] [.CZ 4762 124,.CZ 4762 4494,.CZ 124 4494],
.CX 4762 124,
.CX 4494 124,
.measureX 4494 [] [.CZ 4762 123,.CZ 4762 4493,.CZ 123 4493],
.CX 4762 123,
.CX 4493 123,
.measureX 4493 [] [.CZ 4762 122,.CZ 4762 4492,.CZ 122 4492],
.CX 4762 122,
.CX 4492 122,
.measureX 4492 [] [.CZ 4762 121,.CZ 4762 4491,.CZ 121 4491],
.CX 4762 121,
.CX 4491 121,
.measureX 4491 [] [.CZ 4762 120,.CZ 4762 4490,.CZ 120 4490],
.CX 4762 120,
.CX 4490 120,
.measureX 4490 [] [.CZ 4762 119,.CZ 4762 4489,.CZ 119 4489],
.CX 4762 119,
.CX 4489 119,
.measureX 4489 [] [.CZ 4762 118,.CZ 4762 4488,.CZ 118 4488],
.CX 4762 118,
.CX 4488 118,
.measureX 4488 [] [.CZ 4762 117,.CZ 4762 4487,.CZ 117 4487],
.CX 4762 117,
.CX 4487 117,
.measureX 4487 [] [.CZ 4762 116,.CZ 4762 4486,.CZ 116 4486],
.CX 4762 116,
.CX 4486 116,
.measureX 4486 [] [.CZ 4762 115,.CZ 4762 4485,.CZ 115 4485],
.CX 4762 115,
.CX 4485 115,
.measureX 4485 [] [.CZ 4762 114,.CZ 4762 4484,.CZ 114 4484],
.CX 4762 114,
.CX 4484 114,
.measureX 4484 [] [.CZ 4762 113,.CZ 4762 4483,.CZ 113 4483],
.CX 4762 113,
.CX 4483 113,
.measureX 4483 [] [.CZ 4762 112,.CZ 4762 4482,.CZ 112 4482],
.CX 4762 112,
.CX 4482 112,
.measureX 4482 [] [.CZ 4762 111,.CZ 4762 4481,.CZ 111 4481],
.CX 4762 111,
.CX 4481 111,
.measureX 4481 [] [.CZ 4762 110,.CZ 4762 4480,.CZ 110 4480],
.CX 4762 110,
.CX 4480 110,
.measureX 4480 [] [.CZ 4762 109,.CZ 4762 4479,.CZ 109 4479],
.CX 4762 109,
.CX 4479 109,
.measureX 4479 [] [.CZ 4762 108,.CZ 4762 4478,.CZ 108 4478],
.CX 4762 108,
.CX 4478 108,
.measureX 4478 [] [.CZ 4762 107,.CZ 4762 4477,.CZ 107 4477],
.CX 4762 107,
.CX 4477 107,
.measureX 4477 [] [.CZ 4762 106,.CZ 4762 4476,.CZ 106 4476],
.CX 4762 106,
.CX 4476 106,
.measureX 4476 [] [.CZ 4762 105,.CZ 4762 4475,.CZ 105 4475],
.CX 4762 105,
.CX 4475 105,
.measureX 4475 [] [.CZ 4762 104,.CZ 4762 4474,.CZ 104 4474],
.CX 4762 104,
.CX 4474 104,
.measureX 4474 [] [.CZ 4762 103,.CZ 4762 4473,.CZ 103 4473],
.CX 4762 103,
.CX 4473 103,
.measureX 4473 [] [.CZ 4762 102,.CZ 4762 4472,.CZ 102 4472],
.CX 4762 102,
.CX 4472 102,
.measureX 4472 [] [.CZ 4762 101,.CZ 4762 4471,.CZ 101 4471],
.CX 4762 101,
.CX 4471 101,
.measureX 4471 [] [.CZ 4762 100,.CZ 4762 4470,.CZ 100 4470],
.CX 4762 100,
.CX 4470 100,
.measureX 4470 [] [.CZ 4762 99,.CZ 4762 4469,.CZ 99 4469],
.CX 4762 99,
.CX 4469 99,
.measureX 4469 [] [.CZ 4762 98,.CZ 4762 4468,.CZ 98 4468],
.CX 4762 98,
.CX 4468 98,
.measureX 4468 [] [.CZ 4762 97,.CZ 4762 4467,.CZ 97 4467],
.CX 4762 97,
.CX 4467 97,
.measureX 4467 [] [.CZ 4762 96,.CZ 4762 4466,.CZ 96 4466],
.CX 4762 96,
.CX 4466 96,
.measureX 4466 [] [.CZ 4762 95,.CZ 4762 4465,.CZ 95 4465],
.CX 4762 95,
.CX 4465 95
]
def block35:Program:=[
.measureX 4465 [] [.CZ 4762 94,.CZ 4762 4464,.CZ 94 4464],
.CX 4762 94,
.CX 4464 94,
.measureX 4464 [] [.CZ 4762 93,.CZ 4762 4463,.CZ 93 4463],
.CX 4762 93,
.CX 4463 93,
.measureX 4463 [] [.CZ 4762 92,.CZ 4762 4462,.CZ 92 4462],
.CX 4762 92,
.CX 4462 92,
.measureX 4462 [] [.CZ 4762 91,.CZ 4762 4461,.CZ 91 4461],
.CX 4762 91,
.CX 4461 91,
.measureX 4461 [] [.CZ 4762 90,.CZ 4762 4460,.CZ 90 4460],
.CX 4762 90,
.CX 4460 90,
.measureX 4460 [] [.CZ 4762 89,.CZ 4762 4459,.CZ 89 4459],
.CX 4762 89,
.CX 4459 89,
.measureX 4459 [] [.CZ 4762 88,.CZ 4762 4458,.CZ 88 4458],
.CX 4762 88,
.CX 4458 88,
.measureX 4458 [] [.CZ 4762 87,.CZ 4762 4457,.CZ 87 4457],
.CX 4762 87,
.CX 4457 87,
.measureX 4457 [] [.CZ 4762 86,.CZ 4762 4456,.CZ 86 4456],
.CX 4762 86,
.CX 4456 86,
.measureX 4456 [] [.CZ 4762 85,.CZ 4762 4455,.CZ 85 4455],
.CX 4762 85,
.CX 4455 85,
.measureX 4455 [] [.CZ 4762 84,.CZ 4762 4454,.CZ 84 4454],
.CX 4762 84,
.CX 4454 84,
.measureX 4454 [] [.CZ 4762 83,.CZ 4762 4453,.CZ 83 4453],
.CX 4762 83,
.CX 4453 83,
.measureX 4453 [] [.CZ 4762 82,.CZ 4762 4452,.CZ 82 4452],
.CX 4762 82,
.CX 4452 82,
.measureX 4452 [] [.CZ 4762 81,.CZ 4762 4451,.CZ 81 4451],
.CX 4762 81,
.CX 4451 81,
.measureX 4451 [] [.CZ 4762 80,.CZ 4762 4450,.CZ 80 4450],
.CX 4762 80,
.CX 4450 80,
.measureX 4450 [] [.CZ 4762 79,.CZ 4762 4449,.CZ 79 4449],
.CX 4762 79,
.CX 4449 79,
.measureX 4449 [] [.CZ 4762 78,.CZ 4762 4448,.CZ 78 4448],
.CX 4762 78,
.CX 4448 78,
.measureX 4448 [] [.CZ 4762 77,.CZ 4762 4447,.CZ 77 4447],
.CX 4762 77,
.CX 4447 77,
.measureX 4447 [] [.CZ 4762 76,.CZ 4762 4446,.CZ 76 4446],
.CX 4762 76,
.CX 4446 76,
.measureX 4446 [] [.CZ 4762 75,.CZ 4762 4445,.CZ 75 4445],
.CX 4762 75,
.CX 4445 75,
.measureX 4445 [] [.CZ 4762 74,.CZ 4762 4444,.CZ 74 4444],
.CX 4762 74,
.CX 4444 74,
.measureX 4444 [] [.CZ 4762 73,.CZ 4762 4443,.CZ 73 4443],
.CX 4762 73,
.CX 4443 73,
.measureX 4443 [] [.CZ 4762 72,.CZ 4762 4442,.CZ 72 4442],
.CX 4762 72,
.CX 4442 72,
.measureX 4442 [] [.CZ 4762 71,.CZ 4762 4441,.CZ 71 4441],
.CX 4762 71,
.CX 4441 71,
.measureX 4441 [] [.CZ 4762 70,.CZ 4762 4440,.CZ 70 4440],
.CX 4762 70,
.CX 4440 70,
.measureX 4440 [] [.CZ 4762 69,.CZ 4762 4439,.CZ 69 4439],
.CX 4762 69,
.CX 4439 69,
.measureX 4439 [] [.CZ 4762 68,.CZ 4762 4438,.CZ 68 4438],
.CX 4762 68,
.CX 4438 68,
.measureX 4438 [] [.CZ 4762 67,.CZ 4762 4437,.CZ 67 4437],
.CX 4762 67,
.CX 4437 67,
.measureX 4437 [] [.CZ 4762 66,.CZ 4762 4436,.CZ 66 4436],
.CX 4762 66,
.CX 4436 66,
.measureX 4436 [] [.CZ 4762 65,.CZ 4762 4435,.CZ 65 4435],
.CX 4762 65,
.CX 4435 65,
.measureX 4435 [] [.CZ 4762 64,.CZ 4762 4434,.CZ 64 4434],
.CX 4762 64,
.CX 4434 64,
.measureX 4434 [] [.CZ 4762 63,.CZ 4762 4433,.CZ 63 4433],
.CX 4762 63,
.CX 4433 63,
.measureX 4433 [] [.CZ 4762 62,.CZ 4762 4432,.CZ 62 4432],
.CX 4762 62,
.CX 4432 62,
.measureX 4432 [] [.CZ 4762 61,.CZ 4762 4431,.CZ 61 4431],
.CX 4762 61,
.CX 4431 61,
.measureX 4431 [] [.CZ 4762 60,.CZ 4762 4430,.CZ 60 4430],
.CX 4762 60,
.CX 4430 60,
.measureX 4430 [] [.CZ 4762 59,.CZ 4762 4429,.CZ 59 4429],
.CX 4762 59,
.CX 4429 59,
.measureX 4429 [] [.CZ 4762 58,.CZ 4762 4428,.CZ 58 4428],
.CX 4762 58,
.CX 4428 58,
.measureX 4428 [] [.CZ 4762 57,.CZ 4762 4427,.CZ 57 4427],
.CX 4762 57,
.CX 4427 57,
.measureX 4427 [] [.CZ 4762 56,.CZ 4762 4426,.CZ 56 4426],
.CX 4762 56,
.CX 4426 56,
.measureX 4426 [] [.CZ 4762 55,.CZ 4762 4425,.CZ 55 4425],
.CX 4762 55,
.CX 4425 55,
.measureX 4425 [] [.CZ 4762 54,.CZ 4762 4424,.CZ 54 4424],
.CX 4762 54,
.CX 4424 54,
.measureX 4424 [] [.CZ 4762 53,.CZ 4762 4423,.CZ 53 4423],
.CX 4762 53,
.CX 4423 53,
.measureX 4423 [] [.CZ 4762 52,.CZ 4762 4422,.CZ 52 4422],
.CX 4762 52
]
def block36:Program:=[
.CX 4422 52,
.measureX 4422 [] [.CZ 4762 51,.CZ 4762 4421,.CZ 51 4421],
.CX 4762 51,
.CX 4421 51,
.measureX 4421 [] [.CZ 4762 50,.CZ 4762 4420,.CZ 50 4420],
.CX 4762 50,
.CX 4420 50,
.measureX 4420 [] [.CZ 4762 49,.CZ 4762 4419,.CZ 49 4419],
.CX 4762 49,
.CX 4419 49,
.measureX 4419 [] [.CZ 4762 48,.CZ 4762 4418,.CZ 48 4418],
.CX 4762 48,
.CX 4418 48,
.measureX 4418 [] [.CZ 4762 47,.CZ 4762 4417,.CZ 47 4417],
.CX 4762 47,
.CX 4417 47,
.measureX 4417 [] [.CZ 4762 46,.CZ 4762 4416,.CZ 46 4416],
.CX 4762 46,
.CX 4416 46,
.measureX 4416 [] [.CZ 4762 45,.CZ 4762 4415,.CZ 45 4415],
.CX 4762 45,
.CX 4415 45,
.measureX 4415 [] [.CZ 4762 44,.CZ 4762 4414,.CZ 44 4414],
.CX 4762 44,
.CX 4414 44,
.measureX 4414 [] [.CZ 4762 43,.CZ 4762 4413,.CZ 43 4413],
.CX 4762 43,
.CX 4413 43,
.measureX 4413 [] [.CZ 4762 42,.CZ 4762 4412,.CZ 42 4412],
.CX 4762 42,
.CX 4412 42,
.measureX 4412 [] [.CZ 4762 41,.CZ 4762 4411,.CZ 41 4411],
.CX 4762 41,
.CX 4411 41,
.measureX 4411 [] [.CZ 4762 40,.CZ 4762 4410,.CZ 40 4410],
.CX 4762 40,
.CX 4410 40,
.measureX 4410 [] [.CZ 4762 39,.CZ 4762 4409,.CZ 39 4409],
.CX 4762 39,
.CX 4409 39,
.measureX 4409 [] [.CZ 4762 38,.CZ 4762 4408,.CZ 38 4408],
.CX 4762 38,
.CX 4408 38,
.measureX 4408 [] [.CZ 4762 37,.CZ 4762 4407,.CZ 37 4407],
.CX 4762 37,
.CX 4407 37,
.measureX 4407 [] [.CZ 4762 36,.CZ 4762 4406,.CZ 36 4406],
.CX 4762 36,
.CX 4406 36,
.measureX 4406 [] [.CZ 4762 35,.CZ 4762 4405,.CZ 35 4405],
.CX 4762 35,
.CX 4405 35,
.measureX 4405 [] [.CZ 34 4404],
.CX 4404 34,
.measureX 4404 [] [.CZ 4762 33,.CZ 4762 4403,.CZ 33 4403],
.CX 4762 33,
.CX 4403 33,
.measureX 4403 [] [.CZ 4762 32,.CZ 4762 4402,.CZ 32 4402],
.CX 4762 32,
.CX 4402 32,
.measureX 4402 [] [.CZ 4762 31,.CZ 4762 4401,.CZ 31 4401],
.CX 4762 31,
.CX 4401 31,
.measureX 4401 [] [.CZ 4762 30,.CZ 4762 4400,.CZ 30 4400],
.CX 4762 30,
.CX 4400 30,
.measureX 4400 [] [.CZ 4762 29,.CZ 4762 4399,.CZ 29 4399],
.CX 4762 29,
.CX 4399 29,
.measureX 4399 [] [.CZ 4762 28,.CZ 4762 4398,.CZ 28 4398],
.CX 4762 28,
.CX 4398 28,
.measureX 4398 [] [.CZ 4762 27,.CZ 4762 4397,.CZ 27 4397],
.CX 4762 27,
.CX 4397 27,
.measureX 4397 [] [.CZ 4762 26,.CZ 4762 4396,.CZ 26 4396],
.CX 4762 26,
.CX 4396 26,
.measureX 4396 [] [.CZ 4762 25,.CZ 4762 4395,.CZ 25 4395],
.CX 4762 25,
.CX 4395 25,
.measureX 4395 [] [.CZ 4762 24,.CZ 4762 4394,.CZ 24 4394],
.CX 4762 24,
.CX 4394 24,
.measureX 4394 [] [.CZ 4762 23,.CZ 4762 4393,.CZ 23 4393],
.CX 4762 23,
.CX 4393 23,
.measureX 4393 [] [.CZ 4762 22,.CZ 4762 4392,.CZ 22 4392],
.CX 4762 22,
.CX 4392 22,
.measureX 4392 [] [.CZ 4762 21,.CZ 4762 4391,.CZ 21 4391],
.CX 4762 21,
.CX 4391 21,
.measureX 4391 [] [.CZ 4762 20,.CZ 4762 4390,.CZ 20 4390],
.CX 4762 20,
.CX 4390 20,
.measureX 4390 [] [.CZ 4762 19,.CZ 4762 4389,.CZ 19 4389],
.CX 4762 19,
.CX 4389 19,
.measureX 4389 [] [.CZ 4762 18,.CZ 4762 4388,.CZ 18 4388],
.CX 4762 18,
.CX 4388 18,
.measureX 4388 [] [.CZ 4762 17,.CZ 4762 4387,.CZ 17 4387],
.CX 4762 17,
.CX 4387 17,
.measureX 4387 [] [.CZ 4762 16,.CZ 4762 4386,.CZ 16 4386],
.CX 4762 16,
.CX 4386 16,
.measureX 4386 [] [.CZ 4762 15,.CZ 4762 4385,.CZ 15 4385],
.CX 4762 15,
.CX 4385 15,
.measureX 4385 [] [.CZ 4762 14,.CZ 4762 4384,.CZ 14 4384],
.CX 4762 14,
.CX 4384 14,
.measureX 4384 [] [.CZ 4762 13,.CZ 4762 4383,.CZ 13 4383],
.CX 4762 13,
.CX 4383 13,
.measureX 4383 [] [.CZ 4762 12,.CZ 4762 4382,.CZ 12 4382],
.CX 4762 12,
.CX 4382 12,
.measureX 4382 [] [.CZ 11 4381],
.CX 4381 11,
.measureX 4381 [] [.CZ 10 4380],
.CX 4380 10,
.measureX 4380 [] [.CZ 9 4379],
.CX 4379 9,
.measureX 4379 [] [.CZ 8 4378],
.CX 4378 8
]
def block37:Program:=[
.measureX 4378 [] [.CZ 4762 7,.CZ 4762 4377,.CZ 7 4377],
.CX 4762 7,
.CX 4377 7,
.measureX 4377 [] [.CZ 6 4376],
.CX 4376 6,
.measureX 4376 [] [.CZ 4762 5,.CZ 4762 4375,.CZ 5 4375],
.CX 4762 5,
.CX 4375 5,
.measureX 4375 [] [.CZ 4762 4,.CZ 4762 4374,.CZ 4 4374],
.CX 4762 4,
.CX 4374 4,
.measureX 4374 [] [.CZ 4762 3,.CZ 4762 4373,.CZ 3 4373],
.CX 4762 3,
.CX 4373 3,
.measureX 4373 [] [.CZ 4762 2,.CZ 4762 4760,.CZ 2 4760],
.CX 4762 2,
.CX 4760 2,
.CX 4762 4758,
.X 4758,
.X 4762,
.X 2,
.CCX 2 4760 4373,
.X 2,
.X 3,
.CCX 3 4373 4374,
.X 3,
.X 4,
.CCX 4 4374 4375,
.X 4,
.X 5,
.CCX 5 4375 4376,
.X 5,
.X 6,
.CX 6 4505,
.CX 6 4376,
.CCX 4505 4376 4377,
.CX 6 4377,
.CX 6 4376,
.CX 6 4505,
.X 6,
.X 7,
.CX 7 4506,
.CX 7 4377,
.CCX 4506 4377 4378,
.CX 7 4378,
.CX 7 4377,
.CX 7 4506,
.X 7,
.X 8,
.CX 8 4507,
.CX 8 4378,
.CCX 4507 4378 4379,
.CX 8 4379,
.CX 8 4378,
.CX 8 4507,
.X 8,
.X 9,
.CX 9 4508,
.CX 9 4379,
.CCX 4508 4379 4380,
.CX 9 4380,
.CX 9 4379,
.CX 9 4508,
.X 9,
.X 10,
.CX 10 4509,
.CX 10 4380,
.CCX 4509 4380 4381,
.CX 10 4381,
.CX 10 4380,
.CX 10 4509,
.X 10,
.X 11,
.CX 11 4510,
.CX 11 4381,
.CCX 4510 4381 4382,
.CX 11 4382,
.CX 11 4381,
.CX 11 4510,
.X 11,
.X 12,
.CX 12 4511,
.CX 12 4382,
.CCX 4511 4382 4383,
.CX 12 4383,
.CX 12 4382,
.CX 12 4511,
.X 12,
.X 13,
.CX 13 4512,
.CX 13 4383,
.CCX 4512 4383 4384,
.CX 13 4384,
.CX 13 4383,
.CX 13 4512,
.X 13,
.X 14,
.CX 14 4513,
.CX 14 4384,
.CCX 4513 4384 4385,
.CX 14 4385,
.CX 14 4384,
.CX 14 4513,
.X 14,
.X 15,
.CX 15 4514,
.CX 15 4385,
.CCX 4514 4385 4386,
.CX 15 4386,
.CX 15 4385,
.CX 15 4514,
.X 15,
.X 16,
.CX 16 4515,
.CX 16 4386,
.CCX 4515 4386 4387,
.CX 16 4387,
.CX 16 4386,
.CX 16 4515,
.X 16,
.X 17,
.CX 17 4516,
.CX 17 4387,
.CCX 4516 4387 4388,
.CX 17 4388,
.CX 17 4387,
.CX 17 4516,
.X 17
]
def block38:Program:=[
.X 18,
.CX 18 4517,
.CX 18 4388,
.CCX 4517 4388 4389,
.CX 18 4389,
.CX 18 4388,
.CX 18 4517,
.X 18,
.X 19,
.CX 19 4518,
.CX 19 4389,
.CCX 4518 4389 4390,
.CX 19 4390,
.CX 19 4389,
.CX 19 4518,
.X 19,
.X 20,
.CX 20 4519,
.CX 20 4390,
.CCX 4519 4390 4391,
.CX 20 4391,
.CX 20 4390,
.CX 20 4519,
.X 20,
.X 21,
.CX 21 4520,
.CX 21 4391,
.CCX 4520 4391 4392,
.CX 21 4392,
.CX 21 4391,
.CX 21 4520,
.X 21,
.X 22,
.CX 22 4521,
.CX 22 4392,
.CCX 4521 4392 4393,
.CX 22 4393,
.CX 22 4392,
.CX 22 4521,
.X 22,
.X 23,
.CX 23 4522,
.CX 23 4393,
.CCX 4522 4393 4394,
.CX 23 4394,
.CX 23 4393,
.CX 23 4522,
.X 23,
.X 24,
.CX 24 4523,
.CX 24 4394,
.CCX 4523 4394 4395,
.CX 24 4395,
.CX 24 4394,
.CX 24 4523,
.X 24,
.X 25,
.CX 25 4524,
.CX 25 4395,
.CCX 4524 4395 4396,
.CX 25 4396,
.CX 25 4395,
.CX 25 4524,
.X 25,
.X 26,
.CX 26 4525,
.CX 26 4396,
.CCX 4525 4396 4397,
.CX 26 4397,
.CX 26 4396,
.CX 26 4525,
.X 26,
.X 27,
.CX 27 4526,
.CX 27 4397,
.CCX 4526 4397 4398,
.CX 27 4398,
.CX 27 4397,
.CX 27 4526,
.X 27,
.X 28,
.CX 28 4527,
.CX 28 4398,
.CCX 4527 4398 4399,
.CX 28 4399,
.CX 28 4398,
.CX 28 4527,
.X 28,
.X 29,
.CX 29 4528,
.CX 29 4399,
.CCX 4528 4399 4400,
.CX 29 4400,
.CX 29 4399,
.CX 29 4528,
.X 29,
.X 30,
.CX 30 4529,
.CX 30 4400,
.CCX 4529 4400 4401,
.CX 30 4401,
.CX 30 4400,
.CX 30 4529,
.X 30,
.X 31,
.CX 31 4530,
.CX 31 4401,
.CCX 4530 4401 4402,
.CX 31 4402,
.CX 31 4401,
.CX 31 4530,
.X 31,
.X 32,
.CX 32 4531,
.CX 32 4402,
.CCX 4531 4402 4403,
.CX 32 4403,
.CX 32 4402,
.CX 32 4531,
.X 32,
.X 33,
.CX 33 4532,
.CX 33 4403,
.CCX 4532 4403 4404,
.CX 33 4404,
.CX 33 4403,
.CX 33 4532,
.X 33
]
def block39:Program:=[
.X 34,
.CX 34 4533,
.CX 34 4404,
.CCX 4533 4404 4405,
.CX 34 4405,
.CX 34 4404,
.CX 34 4533,
.X 34,
.X 35,
.CX 35 4534,
.CX 35 4405,
.CCX 4534 4405 4406,
.CX 35 4406,
.CX 35 4405,
.CX 35 4534,
.X 35,
.X 36,
.CX 36 4535,
.CX 36 4406,
.CCX 4535 4406 4407,
.CX 36 4407,
.CX 36 4406,
.CX 36 4535,
.X 36,
.X 37,
.CX 37 4536,
.CX 37 4407,
.CCX 4536 4407 4408,
.CX 37 4408,
.CX 37 4407,
.CX 37 4536,
.X 37,
.X 38,
.CX 38 4537,
.CX 38 4408,
.CCX 4537 4408 4409,
.CX 38 4409,
.CX 38 4408,
.CX 38 4537,
.X 38,
.X 39,
.CX 39 4538,
.CX 39 4409,
.CCX 4538 4409 4410,
.CX 39 4410,
.CX 39 4409,
.CX 39 4538,
.X 39,
.X 40,
.CX 40 4539,
.CX 40 4410,
.CCX 4539 4410 4411,
.CX 40 4411,
.CX 40 4410,
.CX 40 4539,
.X 40,
.X 41,
.CX 41 4540,
.CX 41 4411,
.CCX 4540 4411 4412,
.CX 41 4412,
.CX 41 4411,
.CX 41 4540,
.X 41,
.X 42,
.CX 42 4541,
.CX 42 4412,
.CCX 4541 4412 4413,
.CX 42 4413,
.CX 42 4412,
.CX 42 4541,
.X 42,
.X 43,
.CX 43 4542,
.CX 43 4413,
.CCX 4542 4413 4414,
.CX 43 4414,
.CX 43 4413,
.CX 43 4542,
.X 43,
.X 44,
.CX 44 4543,
.CX 44 4414,
.CCX 4543 4414 4415,
.CX 44 4415,
.CX 44 4414,
.CX 44 4543,
.X 44,
.X 45,
.CX 45 4544,
.CX 45 4415,
.CCX 4544 4415 4416,
.CX 45 4416,
.CX 45 4415,
.CX 45 4544,
.X 45,
.X 46,
.CX 46 4545,
.CX 46 4416,
.CCX 4545 4416 4417,
.CX 46 4417,
.CX 46 4416,
.CX 46 4545,
.X 46,
.X 47,
.CX 47 4546,
.CX 47 4417,
.CCX 4546 4417 4418,
.CX 47 4418,
.CX 47 4417,
.CX 47 4546,
.X 47,
.X 48,
.CX 48 4547,
.CX 48 4418,
.CCX 4547 4418 4419,
.CX 48 4419,
.CX 48 4418,
.CX 48 4547,
.X 48,
.X 49,
.CX 49 4548,
.CX 49 4419,
.CCX 4548 4419 4420,
.CX 49 4420,
.CX 49 4419,
.CX 49 4548,
.X 49
]
def block40:Program:=[
.X 50,
.CX 50 4549,
.CX 50 4420,
.CCX 4549 4420 4421,
.CX 50 4421,
.CX 50 4420,
.CX 50 4549,
.X 50,
.X 51,
.CX 51 4550,
.CX 51 4421,
.CCX 4550 4421 4422,
.CX 51 4422,
.CX 51 4421,
.CX 51 4550,
.X 51,
.X 52,
.CX 52 4551,
.CX 52 4422,
.CCX 4551 4422 4423,
.CX 52 4423,
.CX 52 4422,
.CX 52 4551,
.X 52,
.X 53,
.CX 53 4552,
.CX 53 4423,
.CCX 4552 4423 4424,
.CX 53 4424,
.CX 53 4423,
.CX 53 4552,
.X 53,
.X 54,
.CX 54 4553,
.CX 54 4424,
.CCX 4553 4424 4425,
.CX 54 4425,
.CX 54 4424,
.CX 54 4553,
.X 54,
.X 55,
.CX 55 4554,
.CX 55 4425,
.CCX 4554 4425 4426,
.CX 55 4426,
.CX 55 4425,
.CX 55 4554,
.X 55,
.X 56,
.CX 56 4555,
.CX 56 4426,
.CCX 4555 4426 4427,
.CX 56 4427,
.CX 56 4426,
.CX 56 4555,
.X 56,
.X 57,
.CX 57 4556,
.CX 57 4427,
.CCX 4556 4427 4428,
.CX 57 4428,
.CX 57 4427,
.CX 57 4556,
.X 57,
.X 58,
.CX 58 4557,
.CX 58 4428,
.CCX 4557 4428 4429,
.CX 58 4429,
.CX 58 4428,
.CX 58 4557,
.X 58,
.X 59,
.CX 59 4558,
.CX 59 4429,
.CCX 4558 4429 4430,
.CX 59 4430,
.CX 59 4429,
.CX 59 4558,
.X 59,
.X 60,
.CX 60 4559,
.CX 60 4430,
.CCX 4559 4430 4431,
.CX 60 4431,
.CX 60 4430,
.CX 60 4559,
.X 60,
.X 61,
.CX 61 4560,
.CX 61 4431,
.CCX 4560 4431 4432,
.CX 61 4432,
.CX 61 4431,
.CX 61 4560,
.X 61,
.X 62,
.CX 62 4561,
.CX 62 4432,
.CCX 4561 4432 4433,
.CX 62 4433,
.CX 62 4432,
.CX 62 4561,
.X 62,
.X 63,
.CX 63 4562,
.CX 63 4433,
.CCX 4562 4433 4434,
.CX 63 4434,
.CX 63 4433,
.CX 63 4562,
.X 63,
.X 64,
.CX 64 4563,
.CX 64 4434,
.CCX 4563 4434 4435,
.CX 64 4435,
.CX 64 4434,
.CX 64 4563,
.X 64,
.X 65,
.CX 65 4564,
.CX 65 4435,
.CCX 4564 4435 4436,
.CX 65 4436,
.CX 65 4435,
.CX 65 4564,
.X 65
]
def block41:Program:=[
.X 66,
.CX 66 4565,
.CX 66 4436,
.CCX 4565 4436 4437,
.CX 66 4437,
.CX 66 4436,
.CX 66 4565,
.X 66,
.X 67,
.CX 67 4566,
.CX 67 4437,
.CCX 4566 4437 4438,
.CX 67 4438,
.CX 67 4437,
.CX 67 4566,
.X 67,
.X 68,
.CX 68 4567,
.CX 68 4438,
.CCX 4567 4438 4439,
.CX 68 4439,
.CX 68 4438,
.CX 68 4567,
.X 68,
.X 69,
.CX 69 4568,
.CX 69 4439,
.CCX 4568 4439 4440,
.CX 69 4440,
.CX 69 4439,
.CX 69 4568,
.X 69,
.X 70,
.CX 70 4569,
.CX 70 4440,
.CCX 4569 4440 4441,
.CX 70 4441,
.CX 70 4440,
.CX 70 4569,
.X 70,
.X 71,
.CX 71 4570,
.CX 71 4441,
.CCX 4570 4441 4442,
.CX 71 4442,
.CX 71 4441,
.CX 71 4570,
.X 71,
.X 72,
.CX 72 4571,
.CX 72 4442,
.CCX 4571 4442 4443,
.CX 72 4443,
.CX 72 4442,
.CX 72 4571,
.X 72,
.X 73,
.CX 73 4572,
.CX 73 4443,
.CCX 4572 4443 4444,
.CX 73 4444,
.CX 73 4443,
.CX 73 4572,
.X 73,
.X 74,
.CX 74 4573,
.CX 74 4444,
.CCX 4573 4444 4445,
.CX 74 4445,
.CX 74 4444,
.CX 74 4573,
.X 74,
.X 75,
.CX 75 4574,
.CX 75 4445,
.CCX 4574 4445 4446,
.CX 75 4446,
.CX 75 4445,
.CX 75 4574,
.X 75,
.X 76,
.CX 76 4575,
.CX 76 4446,
.CCX 4575 4446 4447,
.CX 76 4447,
.CX 76 4446,
.CX 76 4575,
.X 76,
.X 77,
.CX 77 4576,
.CX 77 4447,
.CCX 4576 4447 4448,
.CX 77 4448,
.CX 77 4447,
.CX 77 4576,
.X 77,
.X 78,
.CX 78 4577,
.CX 78 4448,
.CCX 4577 4448 4449,
.CX 78 4449,
.CX 78 4448,
.CX 78 4577,
.X 78,
.X 79,
.CX 79 4578,
.CX 79 4449,
.CCX 4578 4449 4450,
.CX 79 4450,
.CX 79 4449,
.CX 79 4578,
.X 79,
.X 80,
.CX 80 4579,
.CX 80 4450,
.CCX 4579 4450 4451,
.CX 80 4451,
.CX 80 4450,
.CX 80 4579,
.X 80,
.X 81,
.CX 81 4580,
.CX 81 4451,
.CCX 4580 4451 4452,
.CX 81 4452,
.CX 81 4451,
.CX 81 4580,
.X 81
]
def block42:Program:=[
.X 82,
.CX 82 4581,
.CX 82 4452,
.CCX 4581 4452 4453,
.CX 82 4453,
.CX 82 4452,
.CX 82 4581,
.X 82,
.X 83,
.CX 83 4582,
.CX 83 4453,
.CCX 4582 4453 4454,
.CX 83 4454,
.CX 83 4453,
.CX 83 4582,
.X 83,
.X 84,
.CX 84 4583,
.CX 84 4454,
.CCX 4583 4454 4455,
.CX 84 4455,
.CX 84 4454,
.CX 84 4583,
.X 84,
.X 85,
.CX 85 4584,
.CX 85 4455,
.CCX 4584 4455 4456,
.CX 85 4456,
.CX 85 4455,
.CX 85 4584,
.X 85,
.X 86,
.CX 86 4585,
.CX 86 4456,
.CCX 4585 4456 4457,
.CX 86 4457,
.CX 86 4456,
.CX 86 4585,
.X 86,
.X 87,
.CX 87 4586,
.CX 87 4457,
.CCX 4586 4457 4458,
.CX 87 4458,
.CX 87 4457,
.CX 87 4586,
.X 87,
.X 88,
.CX 88 4587,
.CX 88 4458,
.CCX 4587 4458 4459,
.CX 88 4459,
.CX 88 4458,
.CX 88 4587,
.X 88,
.X 89,
.CX 89 4588,
.CX 89 4459,
.CCX 4588 4459 4460,
.CX 89 4460,
.CX 89 4459,
.CX 89 4588,
.X 89,
.X 90,
.CX 90 4589,
.CX 90 4460,
.CCX 4589 4460 4461,
.CX 90 4461,
.CX 90 4460,
.CX 90 4589,
.X 90,
.X 91,
.CX 91 4590,
.CX 91 4461,
.CCX 4590 4461 4462,
.CX 91 4462,
.CX 91 4461,
.CX 91 4590,
.X 91,
.X 92,
.CX 92 4591,
.CX 92 4462,
.CCX 4591 4462 4463,
.CX 92 4463,
.CX 92 4462,
.CX 92 4591,
.X 92,
.X 93,
.CX 93 4592,
.CX 93 4463,
.CCX 4592 4463 4464,
.CX 93 4464,
.CX 93 4463,
.CX 93 4592,
.X 93,
.X 94,
.CX 94 4593,
.CX 94 4464,
.CCX 4593 4464 4465,
.CX 94 4465,
.CX 94 4464,
.CX 94 4593,
.X 94,
.X 95,
.CX 95 4594,
.CX 95 4465,
.CCX 4594 4465 4466,
.CX 95 4466,
.CX 95 4465,
.CX 95 4594,
.X 95,
.X 96,
.CX 96 4595,
.CX 96 4466,
.CCX 4595 4466 4467,
.CX 96 4467,
.CX 96 4466,
.CX 96 4595,
.X 96,
.X 97,
.CX 97 4596,
.CX 97 4467,
.CCX 4596 4467 4468,
.CX 97 4468,
.CX 97 4467,
.CX 97 4596,
.X 97
]
def block43:Program:=[
.X 98,
.CX 98 4597,
.CX 98 4468,
.CCX 4597 4468 4469,
.CX 98 4469,
.CX 98 4468,
.CX 98 4597,
.X 98,
.X 99,
.CX 99 4598,
.CX 99 4469,
.CCX 4598 4469 4470,
.CX 99 4470,
.CX 99 4469,
.CX 99 4598,
.X 99,
.X 100,
.CX 100 4599,
.CX 100 4470,
.CCX 4599 4470 4471,
.CX 100 4471,
.CX 100 4470,
.CX 100 4599,
.X 100,
.X 101,
.CX 101 4600,
.CX 101 4471,
.CCX 4600 4471 4472,
.CX 101 4472,
.CX 101 4471,
.CX 101 4600,
.X 101,
.X 102,
.CX 102 4601,
.CX 102 4472,
.CCX 4601 4472 4473,
.CX 102 4473,
.CX 102 4472,
.CX 102 4601,
.X 102,
.X 103,
.CX 103 4602,
.CX 103 4473,
.CCX 4602 4473 4474,
.CX 103 4474,
.CX 103 4473,
.CX 103 4602,
.X 103,
.X 104,
.CX 104 4603,
.CX 104 4474,
.CCX 4603 4474 4475,
.CX 104 4475,
.CX 104 4474,
.CX 104 4603,
.X 104,
.X 105,
.CX 105 4604,
.CX 105 4475,
.CCX 4604 4475 4476,
.CX 105 4476,
.CX 105 4475,
.CX 105 4604,
.X 105,
.X 106,
.CX 106 4605,
.CX 106 4476,
.CCX 4605 4476 4477,
.CX 106 4477,
.CX 106 4476,
.CX 106 4605,
.X 106,
.X 107,
.CX 107 4606,
.CX 107 4477,
.CCX 4606 4477 4478,
.CX 107 4478,
.CX 107 4477,
.CX 107 4606,
.X 107,
.X 108,
.CX 108 4607,
.CX 108 4478,
.CCX 4607 4478 4479,
.CX 108 4479,
.CX 108 4478,
.CX 108 4607,
.X 108,
.X 109,
.CX 109 4608,
.CX 109 4479,
.CCX 4608 4479 4480,
.CX 109 4480,
.CX 109 4479,
.CX 109 4608,
.X 109,
.X 110,
.CX 110 4609,
.CX 110 4480,
.CCX 4609 4480 4481,
.CX 110 4481,
.CX 110 4480,
.CX 110 4609,
.X 110,
.X 111,
.CX 111 4610,
.CX 111 4481,
.CCX 4610 4481 4482,
.CX 111 4482,
.CX 111 4481,
.CX 111 4610,
.X 111,
.X 112,
.CX 112 4611,
.CX 112 4482,
.CCX 4611 4482 4483,
.CX 112 4483,
.CX 112 4482,
.CX 112 4611,
.X 112,
.X 113,
.CX 113 4612,
.CX 113 4483,
.CCX 4612 4483 4484,
.CX 113 4484,
.CX 113 4483,
.CX 113 4612,
.X 113
]
def block44:Program:=[
.X 114,
.CX 114 4613,
.CX 114 4484,
.CCX 4613 4484 4485,
.CX 114 4485,
.CX 114 4484,
.CX 114 4613,
.X 114,
.X 115,
.CX 115 4614,
.CX 115 4485,
.CCX 4614 4485 4486,
.CX 115 4486,
.CX 115 4485,
.CX 115 4614,
.X 115,
.X 116,
.CX 116 4615,
.CX 116 4486,
.CCX 4615 4486 4487,
.CX 116 4487,
.CX 116 4486,
.CX 116 4615,
.X 116,
.X 117,
.CX 117 4616,
.CX 117 4487,
.CCX 4616 4487 4488,
.CX 117 4488,
.CX 117 4487,
.CX 117 4616,
.X 117,
.X 118,
.CX 118 4617,
.CX 118 4488,
.CCX 4617 4488 4489,
.CX 118 4489,
.CX 118 4488,
.CX 118 4617,
.X 118,
.X 119,
.CX 119 4618,
.CX 119 4489,
.CCX 4618 4489 4490,
.CX 119 4490,
.CX 119 4489,
.CX 119 4618,
.X 119,
.X 120,
.CX 120 4619,
.CX 120 4490,
.CCX 4619 4490 4491,
.CX 120 4491,
.CX 120 4490,
.CX 120 4619,
.X 120,
.X 121,
.CX 121 4620,
.CX 121 4491,
.CCX 4620 4491 4492,
.CX 121 4492,
.CX 121 4491,
.CX 121 4620,
.X 121,
.X 122,
.CX 122 4621,
.CX 122 4492,
.CCX 4621 4492 4493,
.CX 122 4493,
.CX 122 4492,
.CX 122 4621,
.X 122,
.X 123,
.CX 123 4622,
.CX 123 4493,
.CCX 4622 4493 4494,
.CX 123 4494,
.CX 123 4493,
.CX 123 4622,
.X 123,
.X 124,
.CX 124 4623,
.CX 124 4494,
.CCX 4623 4494 4495,
.CX 124 4495,
.CX 124 4494,
.CX 124 4623,
.X 124,
.X 125,
.CX 125 4624,
.CX 125 4495,
.CCX 4624 4495 4496,
.CX 125 4496,
.CX 125 4495,
.CX 125 4624,
.X 125,
.X 126,
.CX 126 4625,
.CX 126 4496,
.CCX 4625 4496 4497,
.CX 126 4497,
.CX 126 4496,
.CX 126 4625,
.X 126,
.X 127,
.CX 127 4626,
.CX 127 4497,
.CCX 4626 4497 4498,
.CX 127 4498,
.CX 127 4497,
.CX 127 4626,
.X 127,
.X 128,
.CX 128 4627,
.CX 128 4498,
.CCX 4627 4498 4499,
.CX 128 4499,
.CX 128 4498,
.CX 128 4627,
.X 128,
.X 129,
.CX 129 4628,
.CX 129 4499,
.CCX 4628 4499 4500,
.CX 129 4500,
.CX 129 4499,
.CX 129 4628,
.X 129
]
def block45:Program:=[
.X 130,
.CX 130 4629,
.CX 130 4500,
.CCX 4629 4500 4764,
.CX 130 4764,
.CX 130 4500,
.CX 130 4629,
.X 130,
.X 131,
.CX 131 4630,
.CX 131 4764,
.CCX 4630 4764 4765,
.CX 131 4765,
.CX 131 4764,
.CX 131 4630,
.X 131,
.X 132,
.CX 132 4631,
.CX 132 4765,
.CCX 4631 4765 4766,
.CX 132 4766,
.CX 132 4765,
.CX 132 4631,
.X 132,
.X 133,
.CX 133 4632,
.CX 133 4766,
.CCX 4632 4766 4767,
.CX 133 4767,
.CX 133 4766,
.CX 133 4632,
.X 133,
.X 134,
.CX 134 4633,
.CX 134 4767,
.CCX 4633 4767 4768,
.CX 134 4768,
.CX 134 4767,
.CX 134 4633,
.X 134,
.X 135,
.CX 135 4634,
.CX 135 4768,
.CCX 4634 4768 4769,
.CX 135 4769,
.CX 135 4768,
.CX 135 4634,
.X 135,
.X 136,
.CX 136 4635,
.CX 136 4769,
.CCX 4635 4769 4770,
.CX 136 4770,
.CX 136 4769,
.CX 136 4635,
.X 136,
.X 137,
.CX 137 4636,
.CX 137 4770,
.CCX 4636 4770 4771,
.CX 137 4771,
.CX 137 4770,
.CX 137 4636,
.X 137,
.X 138,
.CX 138 4637,
.CX 138 4771,
.CCX 4637 4771 4772,
.CX 138 4772,
.CX 138 4771,
.CX 138 4637,
.X 138,
.X 139,
.CX 139 4638,
.CX 139 4772,
.CCX 4638 4772 4773,
.CX 139 4773,
.CX 139 4772,
.CX 139 4638,
.X 139,
.X 140,
.CX 140 4639,
.CX 140 4773,
.CCX 4639 4773 4774,
.CX 140 4774,
.CX 140 4773,
.CX 140 4639,
.X 140,
.X 141,
.CX 141 4640,
.CX 141 4774,
.CCX 4640 4774 4775,
.CX 141 4775,
.CX 141 4774,
.CX 141 4640,
.X 141,
.X 142,
.CX 142 4641,
.CX 142 4775,
.CCX 4641 4775 4776,
.CX 142 4776,
.CX 142 4775,
.CX 142 4641,
.X 142,
.X 143,
.CX 143 4642,
.CX 143 4776,
.CCX 4642 4776 4777,
.CX 143 4777,
.CX 143 4776,
.CX 143 4642,
.X 143,
.X 144,
.CX 144 4643,
.CX 144 4777,
.CCX 4643 4777 4778,
.CX 144 4778,
.CX 144 4777,
.CX 144 4643,
.X 144,
.X 145,
.CX 145 4644,
.CX 145 4778,
.CCX 4644 4778 4779,
.CX 145 4779,
.CX 145 4778,
.CX 145 4644,
.X 145
]
def block46:Program:=[
.X 146,
.CX 146 4645,
.CX 146 4779,
.CCX 4645 4779 4780,
.CX 146 4780,
.CX 146 4779,
.CX 146 4645,
.X 146,
.X 147,
.CX 147 4646,
.CX 147 4780,
.CCX 4646 4780 4781,
.CX 147 4781,
.CX 147 4780,
.CX 147 4646,
.X 147,
.X 148,
.CX 148 4647,
.CX 148 4781,
.CCX 4647 4781 4782,
.CX 148 4782,
.CX 148 4781,
.CX 148 4647,
.X 148,
.X 149,
.CX 149 4648,
.CX 149 4782,
.CCX 4648 4782 4783,
.CX 149 4783,
.CX 149 4782,
.CX 149 4648,
.X 149,
.X 150,
.CX 150 4649,
.CX 150 4783,
.CCX 4649 4783 4784,
.CX 150 4784,
.CX 150 4783,
.CX 150 4649,
.X 150,
.X 151,
.CX 151 4650,
.CX 151 4784,
.CCX 4650 4784 4785,
.CX 151 4785,
.CX 151 4784,
.CX 151 4650,
.X 151,
.X 152,
.CX 152 4651,
.CX 152 4785,
.CCX 4651 4785 4786,
.CX 152 4786,
.CX 152 4785,
.CX 152 4651,
.X 152,
.X 153,
.CX 153 4652,
.CX 153 4786,
.CCX 4652 4786 4787,
.CX 153 4787,
.CX 153 4786,
.CX 153 4652,
.X 153,
.X 154,
.CX 154 4653,
.CX 154 4787,
.CCX 4653 4787 4788,
.CX 154 4788,
.CX 154 4787,
.CX 154 4653,
.X 154,
.X 155,
.CX 155 4654,
.CX 155 4788,
.CCX 4654 4788 4789,
.CX 155 4789,
.CX 155 4788,
.CX 155 4654,
.X 155,
.X 156,
.CX 156 4655,
.CX 156 4789,
.CCX 4655 4789 4790,
.CX 156 4790,
.CX 156 4789,
.CX 156 4655,
.X 156,
.X 157,
.CX 157 4656,
.CX 157 4790,
.CCX 4656 4790 4791,
.CX 157 4791,
.CX 157 4790,
.CX 157 4656,
.X 157,
.X 158,
.CX 158 4657,
.CX 158 4791,
.CCX 4657 4791 4792,
.CX 158 4792,
.CX 158 4791,
.CX 158 4657,
.X 158,
.X 159,
.CX 159 4658,
.CX 159 4792,
.CCX 4658 4792 4793,
.CX 159 4793,
.CX 159 4792,
.CX 159 4658,
.X 159,
.X 160,
.CX 160 4659,
.CX 160 4793,
.CCX 4659 4793 4794,
.CX 160 4794,
.CX 160 4793,
.CX 160 4659,
.X 160,
.X 161,
.CX 161 4660,
.CX 161 4794,
.CCX 4660 4794 4795,
.CX 161 4795,
.CX 161 4794,
.CX 161 4660,
.X 161
]
def block47:Program:=[
.X 162,
.CX 162 4661,
.CX 162 4795,
.CCX 4661 4795 4796,
.CX 162 4796,
.CX 162 4795,
.CX 162 4661,
.X 162,
.X 163,
.CX 163 4662,
.CX 163 4796,
.CCX 4662 4796 4797,
.CX 163 4797,
.CX 163 4796,
.CX 163 4662,
.X 163,
.X 164,
.CX 164 4663,
.CX 164 4797,
.CCX 4663 4797 4798,
.CX 164 4798,
.CX 164 4797,
.CX 164 4663,
.X 164,
.X 165,
.CCX 165 4798 4799,
.X 165,
.X 166,
.CCX 166 4799 4800,
.X 166,
.X 167,
.CCX 167 4800 4801,
.X 167,
.X 168,
.CCX 168 4801 4802,
.X 168,
.X 169,
.CCX 169 4802 4803,
.X 169,
.X 170,
.CCX 170 4803 4804,
.X 170,
.X 171,
.CCX 171 4804 4805,
.X 171,
.X 172,
.CCX 172 4805 4806,
.X 172,
.X 173,
.CCX 173 4806 4807,
.X 173,
.X 174,
.CCX 174 4807 4808,
.X 174,
.X 175,
.CCX 175 4808 4809,
.X 175,
.X 176,
.CCX 176 4809 4810,
.X 176,
.X 177,
.CCX 177 4810 4811,
.X 177,
.X 178,
.CCX 178 4811 4812,
.X 178,
.X 179,
.CCX 179 4812 4813,
.X 179,
.X 180,
.CCX 180 4813 4814,
.X 180,
.X 181,
.CCX 181 4814 4815,
.X 181,
.X 182,
.CCX 182 4815 4816,
.X 182,
.X 183,
.CCX 183 4816 4817,
.X 183,
.X 184,
.CCX 184 4817 4818,
.X 184,
.X 185,
.CCX 185 4818 4819,
.X 185,
.X 186,
.CCX 186 4819 4820,
.X 186,
.X 187,
.CCX 187 4820 4821,
.X 187,
.X 188,
.CCX 188 4821 4822,
.X 188,
.X 189,
.CCX 189 4822 4823,
.X 189,
.X 190,
.CCX 190 4823 4824,
.X 190,
.X 191,
.CCX 191 4824 4825,
.X 191,
.X 192,
.CCX 192 4825 4826,
.X 192,
.X 193,
.CCX 193 4826 4827,
.X 193,
.X 194,
.CCX 194 4827 4828,
.X 194,
.X 195,
.CCX 195 4828 4829,
.X 195,
.X 196,
.CCX 196 4829 4830,
.X 196,
.X 197,
.CCX 197 4830 4831,
.X 197,
.X 198,
.CCX 198 4831 4832,
.X 198,
.X 199,
.CCX 199 4832 4833
]
def block48:Program:=[
.X 199,
.X 200,
.CCX 200 4833 4834,
.X 200,
.X 201,
.CCX 201 4834 4835,
.X 201,
.X 202,
.CCX 202 4835 4836,
.X 202,
.X 203,
.CCX 203 4836 4837,
.X 203,
.X 204,
.CCX 204 4837 4838,
.X 204,
.X 205,
.CCX 205 4838 4839,
.X 205,
.X 206,
.CCX 206 4839 4840,
.X 206,
.X 207,
.CCX 207 4840 4841,
.X 207,
.X 208,
.CCX 208 4841 4842,
.X 208,
.X 209,
.CCX 209 4842 4843,
.X 209,
.X 210,
.CCX 210 4843 4844,
.X 210,
.X 211,
.CCX 211 4844 4845,
.X 211,
.X 212,
.CCX 212 4845 4846,
.X 212,
.X 213,
.CCX 213 4846 4847,
.X 213,
.X 214,
.CCX 214 4847 4848,
.X 214,
.X 215,
.CCX 215 4848 4849,
.X 215,
.X 216,
.CCX 216 4849 4850,
.X 216,
.X 217,
.CCX 217 4850 4851,
.X 217,
.X 218,
.CCX 218 4851 4852,
.X 218,
.X 219,
.CCX 219 4852 4853,
.X 219,
.X 220,
.CCX 220 4853 4854,
.X 220,
.X 221,
.CCX 221 4854 4855,
.X 221,
.X 222,
.CCX 222 4855 4856,
.X 222,
.X 223,
.CCX 223 4856 4857,
.X 223,
.X 224,
.CCX 224 4857 4858,
.X 224,
.X 225,
.CCX 225 4858 4859,
.X 225,
.X 226,
.CCX 226 4859 4860,
.X 226,
.X 227,
.CCX 227 4860 4861,
.X 227,
.X 228,
.CCX 228 4861 4862,
.X 228,
.X 229,
.CCX 229 4862 4863,
.X 229,
.X 230,
.CCX 230 4863 4864,
.X 230,
.X 231,
.CCX 231 4864 4865,
.X 231,
.X 232,
.CCX 232 4865 4866,
.X 232,
.X 233,
.CCX 233 4866 4867,
.X 233,
.X 234,
.CCX 234 4867 4868,
.X 234,
.X 235,
.CCX 235 4868 4869,
.X 235,
.X 236,
.CCX 236 4869 4870,
.X 236,
.X 237,
.CCX 237 4870 4871,
.X 237,
.X 238,
.CCX 238 4871 4872,
.X 238,
.X 239,
.CCX 239 4872 4873,
.X 239,
.X 240,
.CCX 240 4873 4874,
.X 240,
.X 241,
.CCX 241 4874 4875,
.X 241,
.X 242
]
def block49:Program:=[
.CCX 242 4875 4876,
.X 242,
.X 243,
.CCX 243 4876 4877,
.X 243,
.X 244,
.CCX 244 4877 4878,
.X 244,
.X 245,
.CCX 245 4878 4879,
.X 245,
.X 246,
.CCX 246 4879 4880,
.X 246,
.X 247,
.CCX 247 4880 4881,
.X 247,
.X 248,
.CCX 248 4881 4882,
.X 248,
.X 249,
.CCX 249 4882 4883,
.X 249,
.X 250,
.CCX 250 4883 4884,
.X 250,
.X 251,
.CCX 251 4884 4885,
.X 251,
.X 252,
.CCX 252 4885 4886,
.X 252,
.X 253,
.CCX 253 4886 4887,
.X 253,
.X 254,
.CCX 254 4887 4888,
.X 254,
.X 255,
.CCX 255 4888 4889,
.X 255,
.X 256,
.CCX 256 4889 4757,
.X 256,
.X 257,
.measureX 4762 [] [.CZ 257 4757],
.X 257,
.X 256,
.measureX 4757 [] [.CZ 256 4889],
.X 256,
.X 255,
.measureX 4889 [] [.CZ 255 4888],
.X 255,
.X 254,
.measureX 4888 [] [.CZ 254 4887],
.X 254,
.X 253,
.measureX 4887 [] [.CZ 253 4886],
.X 253,
.X 252,
.measureX 4886 [] [.CZ 252 4885],
.X 252,
.X 251,
.measureX 4885 [] [.CZ 251 4884],
.X 251,
.X 250,
.measureX 4884 [] [.CZ 250 4883],
.X 250,
.X 249,
.measureX 4883 [] [.CZ 249 4882],
.X 249,
.X 248,
.measureX 4882 [] [.CZ 248 4881],
.X 248,
.X 247,
.measureX 4881 [] [.CZ 247 4880],
.X 247,
.X 246,
.measureX 4880 [] [.CZ 246 4879],
.X 246,
.X 245,
.measureX 4879 [] [.CZ 245 4878],
.X 245,
.X 244,
.measureX 4878 [] [.CZ 244 4877],
.X 244,
.X 243,
.measureX 4877 [] [.CZ 243 4876],
.X 243,
.X 242,
.measureX 4876 [] [.CZ 242 4875],
.X 242,
.X 241,
.measureX 4875 [] [.CZ 241 4874],
.X 241,
.X 240,
.measureX 4874 [] [.CZ 240 4873],
.X 240,
.X 239,
.measureX 4873 [] [.CZ 239 4872],
.X 239,
.X 238,
.measureX 4872 [] [.CZ 238 4871],
.X 238,
.X 237,
.measureX 4871 [] [.CZ 237 4870],
.X 237,
.X 236,
.measureX 4870 [] [.CZ 236 4869],
.X 236,
.X 235,
.measureX 4869 [] [.CZ 235 4868],
.X 235,
.X 234,
.measureX 4868 [] [.CZ 234 4867],
.X 234,
.X 233,
.measureX 4867 [] [.CZ 233 4866],
.X 233,
.X 232,
.measureX 4866 [] [.CZ 232 4865],
.X 232,
.X 231,
.measureX 4865 [] [.CZ 231 4864],
.X 231,
.X 230,
.measureX 4864 [] [.CZ 230 4863],
.X 230
]
def block50:Program:=[
.X 229,
.measureX 4863 [] [.CZ 229 4862],
.X 229,
.X 228,
.measureX 4862 [] [.CZ 228 4861],
.X 228,
.X 227,
.measureX 4861 [] [.CZ 227 4860],
.X 227,
.X 226,
.measureX 4860 [] [.CZ 226 4859],
.X 226,
.X 225,
.measureX 4859 [] [.CZ 225 4858],
.X 225,
.X 224,
.measureX 4858 [] [.CZ 224 4857],
.X 224,
.X 223,
.measureX 4857 [] [.CZ 223 4856],
.X 223,
.X 222,
.measureX 4856 [] [.CZ 222 4855],
.X 222,
.X 221,
.measureX 4855 [] [.CZ 221 4854],
.X 221,
.X 220,
.measureX 4854 [] [.CZ 220 4853],
.X 220,
.X 219,
.measureX 4853 [] [.CZ 219 4852],
.X 219,
.X 218,
.measureX 4852 [] [.CZ 218 4851],
.X 218,
.X 217,
.measureX 4851 [] [.CZ 217 4850],
.X 217,
.X 216,
.measureX 4850 [] [.CZ 216 4849],
.X 216,
.X 215,
.measureX 4849 [] [.CZ 215 4848],
.X 215,
.X 214,
.measureX 4848 [] [.CZ 214 4847],
.X 214,
.X 213,
.measureX 4847 [] [.CZ 213 4846],
.X 213,
.X 212,
.measureX 4846 [] [.CZ 212 4845],
.X 212,
.X 211,
.measureX 4845 [] [.CZ 211 4844],
.X 211,
.X 210,
.measureX 4844 [] [.CZ 210 4843],
.X 210,
.X 209,
.measureX 4843 [] [.CZ 209 4842],
.X 209,
.X 208,
.measureX 4842 [] [.CZ 208 4841],
.X 208,
.X 207,
.measureX 4841 [] [.CZ 207 4840],
.X 207,
.X 206,
.measureX 4840 [] [.CZ 206 4839],
.X 206,
.X 205,
.measureX 4839 [] [.CZ 205 4838],
.X 205,
.X 204,
.measureX 4838 [] [.CZ 204 4837],
.X 204,
.X 203,
.measureX 4837 [] [.CZ 203 4836],
.X 203,
.X 202,
.measureX 4836 [] [.CZ 202 4835],
.X 202,
.X 201,
.measureX 4835 [] [.CZ 201 4834],
.X 201,
.X 200,
.measureX 4834 [] [.CZ 200 4833],
.X 200,
.X 199,
.measureX 4833 [] [.CZ 199 4832],
.X 199,
.X 198,
.measureX 4832 [] [.CZ 198 4831],
.X 198,
.X 197,
.measureX 4831 [] [.CZ 197 4830],
.X 197,
.X 196,
.measureX 4830 [] [.CZ 196 4829],
.X 196,
.X 195,
.measureX 4829 [] [.CZ 195 4828],
.X 195,
.X 194,
.measureX 4828 [] [.CZ 194 4827],
.X 194,
.X 193,
.measureX 4827 [] [.CZ 193 4826],
.X 193,
.X 192,
.measureX 4826 [] [.CZ 192 4825],
.X 192,
.X 191,
.measureX 4825 [] [.CZ 191 4824],
.X 191,
.X 190,
.measureX 4824 [] [.CZ 190 4823],
.X 190,
.X 189,
.measureX 4823 [] [.CZ 189 4822],
.X 189,
.X 188,
.measureX 4822 [] [.CZ 188 4821],
.X 188,
.X 187,
.measureX 4821 [] [.CZ 187 4820]
]
def block51:Program:=[
.X 187,
.X 186,
.measureX 4820 [] [.CZ 186 4819],
.X 186,
.X 185,
.measureX 4819 [] [.CZ 185 4818],
.X 185,
.X 184,
.measureX 4818 [] [.CZ 184 4817],
.X 184,
.X 183,
.measureX 4817 [] [.CZ 183 4816],
.X 183,
.X 182,
.measureX 4816 [] [.CZ 182 4815],
.X 182,
.X 181,
.measureX 4815 [] [.CZ 181 4814],
.X 181,
.X 180,
.measureX 4814 [] [.CZ 180 4813],
.X 180,
.X 179,
.measureX 4813 [] [.CZ 179 4812],
.X 179,
.X 178,
.measureX 4812 [] [.CZ 178 4811],
.X 178,
.X 177,
.measureX 4811 [] [.CZ 177 4810],
.X 177,
.X 176,
.measureX 4810 [] [.CZ 176 4809],
.X 176,
.X 175,
.measureX 4809 [] [.CZ 175 4808],
.X 175,
.X 174,
.measureX 4808 [] [.CZ 174 4807],
.X 174,
.X 173,
.measureX 4807 [] [.CZ 173 4806],
.X 173,
.X 172,
.measureX 4806 [] [.CZ 172 4805],
.X 172,
.X 171,
.measureX 4805 [] [.CZ 171 4804],
.X 171,
.X 170,
.measureX 4804 [] [.CZ 170 4803],
.X 170,
.X 169,
.measureX 4803 [] [.CZ 169 4802],
.X 169,
.X 168,
.measureX 4802 [] [.CZ 168 4801],
.X 168,
.X 167,
.measureX 4801 [] [.CZ 167 4800],
.X 167,
.X 166,
.measureX 4800 [] [.CZ 166 4799],
.X 166,
.X 165,
.measureX 4799 [] [.CZ 165 4798],
.X 165,
.X 164,
.measureX 4798 [] [.CZ 164 4663,.CZ 164 4797,.CZ 4663 4797],
.X 164,
.X 163,
.measureX 4797 [] [.CZ 163 4662,.CZ 163 4796,.CZ 4662 4796],
.X 163,
.X 162,
.measureX 4796 [] [.CZ 162 4661,.CZ 162 4795,.CZ 4661 4795],
.X 162,
.X 161,
.measureX 4795 [] [.CZ 161 4660,.CZ 161 4794,.CZ 4660 4794],
.X 161,
.X 160,
.measureX 4794 [] [.CZ 160 4659,.CZ 160 4793,.CZ 4659 4793],
.X 160,
.X 159,
.measureX 4793 [] [.CZ 159 4658,.CZ 159 4792,.CZ 4658 4792],
.X 159,
.X 158,
.measureX 4792 [] [.CZ 158 4657,.CZ 158 4791,.CZ 4657 4791],
.X 158,
.X 157,
.measureX 4791 [] [.CZ 157 4656,.CZ 157 4790,.CZ 4656 4790],
.X 157,
.X 156,
.measureX 4790 [] [.CZ 156 4655,.CZ 156 4789,.CZ 4655 4789],
.X 156,
.X 155,
.measureX 4789 [] [.CZ 155 4654,.CZ 155 4788,.CZ 4654 4788],
.X 155,
.X 154,
.measureX 4788 [] [.CZ 154 4653,.CZ 154 4787,.CZ 4653 4787],
.X 154,
.X 153,
.measureX 4787 [] [.CZ 153 4652,.CZ 153 4786,.CZ 4652 4786],
.X 153,
.X 152,
.measureX 4786 [] [.CZ 152 4651,.CZ 152 4785,.CZ 4651 4785],
.X 152,
.X 151,
.measureX 4785 [] [.CZ 151 4650,.CZ 151 4784,.CZ 4650 4784],
.X 151,
.X 150,
.measureX 4784 [] [.CZ 150 4649,.CZ 150 4783,.CZ 4649 4783],
.X 150,
.X 149,
.measureX 4783 [] [.CZ 149 4648,.CZ 149 4782,.CZ 4648 4782],
.X 149,
.X 148,
.measureX 4782 [] [.CZ 148 4647,.CZ 148 4781,.CZ 4647 4781],
.X 148,
.X 147,
.measureX 4781 [] [.CZ 147 4646,.CZ 147 4780,.CZ 4646 4780],
.X 147,
.X 146,
.measureX 4780 [] [.CZ 146 4645,.CZ 146 4779,.CZ 4645 4779],
.X 146,
.X 145,
.measureX 4779 [] [.CZ 145 4644,.CZ 145 4778,.CZ 4644 4778],
.X 145,
.X 144
]
def block52:Program:=[
.measureX 4778 [] [.CZ 144 4643,.CZ 144 4777,.CZ 4643 4777],
.X 144,
.X 143,
.measureX 4777 [] [.CZ 143 4642,.CZ 143 4776,.CZ 4642 4776],
.X 143,
.X 142,
.measureX 4776 [] [.CZ 142 4641,.CZ 142 4775,.CZ 4641 4775],
.X 142,
.X 141,
.measureX 4775 [] [.CZ 141 4640,.CZ 141 4774,.CZ 4640 4774],
.X 141,
.X 140,
.measureX 4774 [] [.CZ 140 4639,.CZ 140 4773,.CZ 4639 4773],
.X 140,
.X 139,
.measureX 4773 [] [.CZ 139 4638,.CZ 139 4772,.CZ 4638 4772],
.X 139,
.X 138,
.measureX 4772 [] [.CZ 138 4637,.CZ 138 4771,.CZ 4637 4771],
.X 138,
.X 137,
.measureX 4771 [] [.CZ 137 4636,.CZ 137 4770,.CZ 4636 4770],
.X 137,
.X 136,
.measureX 4770 [] [.CZ 136 4635,.CZ 136 4769,.CZ 4635 4769],
.X 136,
.X 135,
.measureX 4769 [] [.CZ 135 4634,.CZ 135 4768,.CZ 4634 4768],
.X 135,
.X 134,
.measureX 4768 [] [.CZ 134 4633,.CZ 134 4767,.CZ 4633 4767],
.X 134,
.X 133,
.measureX 4767 [] [.CZ 133 4632,.CZ 133 4766,.CZ 4632 4766],
.X 133,
.X 132,
.measureX 4766 [] [.CZ 132 4631,.CZ 132 4765,.CZ 4631 4765],
.X 132,
.X 131,
.measureX 4765 [] [.CZ 131 4630,.CZ 131 4764,.CZ 4630 4764],
.X 131,
.X 130,
.measureX 4764 [] [.CZ 130 4629,.CZ 130 4500,.CZ 4629 4500],
.X 130,
.X 129,
.measureX 4500 [] [.CZ 129 4628,.CZ 129 4499,.CZ 4628 4499],
.X 129,
.X 128,
.measureX 4499 [] [.CZ 128 4627,.CZ 128 4498,.CZ 4627 4498],
.X 128,
.X 127,
.measureX 4498 [] [.CZ 127 4626,.CZ 127 4497,.CZ 4626 4497],
.X 127,
.X 126,
.measureX 4497 [] [.CZ 126 4625,.CZ 126 4496,.CZ 4625 4496],
.X 126,
.X 125,
.measureX 4496 [] [.CZ 125 4624,.CZ 125 4495,.CZ 4624 4495],
.X 125,
.X 124,
.measureX 4495 [] [.CZ 124 4623,.CZ 124 4494,.CZ 4623 4494],
.X 124,
.X 123,
.measureX 4494 [] [.CZ 123 4622,.CZ 123 4493,.CZ 4622 4493],
.X 123,
.X 122,
.measureX 4493 [] [.CZ 122 4621,.CZ 122 4492,.CZ 4621 4492],
.X 122,
.X 121,
.measureX 4492 [] [.CZ 121 4620,.CZ 121 4491,.CZ 4620 4491],
.X 121,
.X 120,
.measureX 4491 [] [.CZ 120 4619,.CZ 120 4490,.CZ 4619 4490],
.X 120,
.X 119,
.measureX 4490 [] [.CZ 119 4618,.CZ 119 4489,.CZ 4618 4489],
.X 119,
.X 118,
.measureX 4489 [] [.CZ 118 4617,.CZ 118 4488,.CZ 4617 4488],
.X 118,
.X 117,
.measureX 4488 [] [.CZ 117 4616,.CZ 117 4487,.CZ 4616 4487],
.X 117,
.X 116,
.measureX 4487 [] [.CZ 116 4615,.CZ 116 4486,.CZ 4615 4486],
.X 116,
.X 115,
.measureX 4486 [] [.CZ 115 4614,.CZ 115 4485,.CZ 4614 4485],
.X 115,
.X 114,
.measureX 4485 [] [.CZ 114 4613,.CZ 114 4484,.CZ 4613 4484],
.X 114,
.X 113,
.measureX 4484 [] [.CZ 113 4612,.CZ 113 4483,.CZ 4612 4483],
.X 113,
.X 112,
.measureX 4483 [] [.CZ 112 4611,.CZ 112 4482,.CZ 4611 4482],
.X 112,
.X 111,
.measureX 4482 [] [.CZ 111 4610,.CZ 111 4481,.CZ 4610 4481],
.X 111,
.X 110,
.measureX 4481 [] [.CZ 110 4609,.CZ 110 4480,.CZ 4609 4480],
.X 110,
.X 109,
.measureX 4480 [] [.CZ 109 4608,.CZ 109 4479,.CZ 4608 4479],
.X 109,
.X 108,
.measureX 4479 [] [.CZ 108 4607,.CZ 108 4478,.CZ 4607 4478],
.X 108,
.X 107,
.measureX 4478 [] [.CZ 107 4606,.CZ 107 4477,.CZ 4606 4477],
.X 107,
.X 106,
.measureX 4477 [] [.CZ 106 4605,.CZ 106 4476,.CZ 4605 4476],
.X 106,
.X 105,
.measureX 4476 [] [.CZ 105 4604,.CZ 105 4475,.CZ 4604 4475],
.X 105,
.X 104,
.measureX 4475 [] [.CZ 104 4603,.CZ 104 4474,.CZ 4603 4474],
.X 104,
.X 103,
.measureX 4474 [] [.CZ 103 4602,.CZ 103 4473,.CZ 4602 4473],
.X 103,
.X 102,
.measureX 4473 [] [.CZ 102 4601,.CZ 102 4472,.CZ 4601 4472],
.X 102
]
def block53:Program:=[
.X 101,
.measureX 4472 [] [.CZ 101 4600,.CZ 101 4471,.CZ 4600 4471],
.X 101,
.X 100,
.measureX 4471 [] [.CZ 100 4599,.CZ 100 4470,.CZ 4599 4470],
.X 100,
.X 99,
.measureX 4470 [] [.CZ 99 4598,.CZ 99 4469,.CZ 4598 4469],
.X 99,
.X 98,
.measureX 4469 [] [.CZ 98 4597,.CZ 98 4468,.CZ 4597 4468],
.X 98,
.X 97,
.measureX 4468 [] [.CZ 97 4596,.CZ 97 4467,.CZ 4596 4467],
.X 97,
.X 96,
.measureX 4467 [] [.CZ 96 4595,.CZ 96 4466,.CZ 4595 4466],
.X 96,
.X 95,
.measureX 4466 [] [.CZ 95 4594,.CZ 95 4465,.CZ 4594 4465],
.X 95,
.X 94,
.measureX 4465 [] [.CZ 94 4593,.CZ 94 4464,.CZ 4593 4464],
.X 94,
.X 93,
.measureX 4464 [] [.CZ 93 4592,.CZ 93 4463,.CZ 4592 4463],
.X 93,
.X 92,
.measureX 4463 [] [.CZ 92 4591,.CZ 92 4462,.CZ 4591 4462],
.X 92,
.X 91,
.measureX 4462 [] [.CZ 91 4590,.CZ 91 4461,.CZ 4590 4461],
.X 91,
.X 90,
.measureX 4461 [] [.CZ 90 4589,.CZ 90 4460,.CZ 4589 4460],
.X 90,
.X 89,
.measureX 4460 [] [.CZ 89 4588,.CZ 89 4459,.CZ 4588 4459],
.X 89,
.X 88,
.measureX 4459 [] [.CZ 88 4587,.CZ 88 4458,.CZ 4587 4458],
.X 88,
.X 87,
.measureX 4458 [] [.CZ 87 4586,.CZ 87 4457,.CZ 4586 4457],
.X 87,
.X 86,
.measureX 4457 [] [.CZ 86 4585,.CZ 86 4456,.CZ 4585 4456],
.X 86,
.X 85,
.measureX 4456 [] [.CZ 85 4584,.CZ 85 4455,.CZ 4584 4455],
.X 85,
.X 84,
.measureX 4455 [] [.CZ 84 4583,.CZ 84 4454,.CZ 4583 4454],
.X 84,
.X 83,
.measureX 4454 [] [.CZ 83 4582,.CZ 83 4453,.CZ 4582 4453],
.X 83,
.X 82,
.measureX 4453 [] [.CZ 82 4581,.CZ 82 4452,.CZ 4581 4452],
.X 82,
.X 81,
.measureX 4452 [] [.CZ 81 4580,.CZ 81 4451,.CZ 4580 4451],
.X 81,
.X 80,
.measureX 4451 [] [.CZ 80 4579,.CZ 80 4450,.CZ 4579 4450],
.X 80,
.X 79,
.measureX 4450 [] [.CZ 79 4578,.CZ 79 4449,.CZ 4578 4449],
.X 79,
.X 78,
.measureX 4449 [] [.CZ 78 4577,.CZ 78 4448,.CZ 4577 4448],
.X 78,
.X 77,
.measureX 4448 [] [.CZ 77 4576,.CZ 77 4447,.CZ 4576 4447],
.X 77,
.X 76,
.measureX 4447 [] [.CZ 76 4575,.CZ 76 4446,.CZ 4575 4446],
.X 76,
.X 75,
.measureX 4446 [] [.CZ 75 4574,.CZ 75 4445,.CZ 4574 4445],
.X 75,
.X 74,
.measureX 4445 [] [.CZ 74 4573,.CZ 74 4444,.CZ 4573 4444],
.X 74,
.X 73,
.measureX 4444 [] [.CZ 73 4572,.CZ 73 4443,.CZ 4572 4443],
.X 73,
.X 72,
.measureX 4443 [] [.CZ 72 4571,.CZ 72 4442,.CZ 4571 4442],
.X 72,
.X 71,
.measureX 4442 [] [.CZ 71 4570,.CZ 71 4441,.CZ 4570 4441],
.X 71,
.X 70,
.measureX 4441 [] [.CZ 70 4569,.CZ 70 4440,.CZ 4569 4440],
.X 70,
.X 69,
.measureX 4440 [] [.CZ 69 4568,.CZ 69 4439,.CZ 4568 4439],
.X 69,
.X 68,
.measureX 4439 [] [.CZ 68 4567,.CZ 68 4438,.CZ 4567 4438],
.X 68,
.X 67,
.measureX 4438 [] [.CZ 67 4566,.CZ 67 4437,.CZ 4566 4437],
.X 67,
.X 66,
.measureX 4437 [] [.CZ 66 4565,.CZ 66 4436,.CZ 4565 4436],
.X 66,
.X 65,
.measureX 4436 [] [.CZ 65 4564,.CZ 65 4435,.CZ 4564 4435],
.X 65,
.X 64,
.measureX 4435 [] [.CZ 64 4563,.CZ 64 4434,.CZ 4563 4434],
.X 64,
.X 63,
.measureX 4434 [] [.CZ 63 4562,.CZ 63 4433,.CZ 4562 4433],
.X 63,
.X 62,
.measureX 4433 [] [.CZ 62 4561,.CZ 62 4432,.CZ 4561 4432],
.X 62,
.X 61,
.measureX 4432 [] [.CZ 61 4560,.CZ 61 4431,.CZ 4560 4431],
.X 61,
.X 60,
.measureX 4431 [] [.CZ 60 4559,.CZ 60 4430,.CZ 4559 4430],
.X 60,
.X 59,
.measureX 4430 [] [.CZ 59 4558,.CZ 59 4429,.CZ 4558 4429]
]
def block54:Program:=[
.X 59,
.X 58,
.measureX 4429 [] [.CZ 58 4557,.CZ 58 4428,.CZ 4557 4428],
.X 58,
.X 57,
.measureX 4428 [] [.CZ 57 4556,.CZ 57 4427,.CZ 4556 4427],
.X 57,
.X 56,
.measureX 4427 [] [.CZ 56 4555,.CZ 56 4426,.CZ 4555 4426],
.X 56,
.X 55,
.measureX 4426 [] [.CZ 55 4554,.CZ 55 4425,.CZ 4554 4425],
.X 55,
.X 54,
.measureX 4425 [] [.CZ 54 4553,.CZ 54 4424,.CZ 4553 4424],
.X 54,
.X 53,
.measureX 4424 [] [.CZ 53 4552,.CZ 53 4423,.CZ 4552 4423],
.X 53,
.X 52,
.measureX 4423 [] [.CZ 52 4551,.CZ 52 4422,.CZ 4551 4422],
.X 52,
.X 51,
.measureX 4422 [] [.CZ 51 4550,.CZ 51 4421,.CZ 4550 4421],
.X 51,
.X 50,
.measureX 4421 [] [.CZ 50 4549,.CZ 50 4420,.CZ 4549 4420],
.X 50,
.X 49,
.measureX 4420 [] [.CZ 49 4548,.CZ 49 4419,.CZ 4548 4419],
.X 49,
.X 48,
.measureX 4419 [] [.CZ 48 4547,.CZ 48 4418,.CZ 4547 4418],
.X 48,
.X 47,
.measureX 4418 [] [.CZ 47 4546,.CZ 47 4417,.CZ 4546 4417],
.X 47,
.X 46,
.measureX 4417 [] [.CZ 46 4545,.CZ 46 4416,.CZ 4545 4416],
.X 46,
.X 45,
.measureX 4416 [] [.CZ 45 4544,.CZ 45 4415,.CZ 4544 4415],
.X 45,
.X 44,
.measureX 4415 [] [.CZ 44 4543,.CZ 44 4414,.CZ 4543 4414],
.X 44,
.X 43,
.measureX 4414 [] [.CZ 43 4542,.CZ 43 4413,.CZ 4542 4413],
.X 43,
.X 42,
.measureX 4413 [] [.CZ 42 4541,.CZ 42 4412,.CZ 4541 4412],
.X 42,
.X 41,
.measureX 4412 [] [.CZ 41 4540,.CZ 41 4411,.CZ 4540 4411],
.X 41,
.X 40,
.measureX 4411 [] [.CZ 40 4539,.CZ 40 4410,.CZ 4539 4410],
.X 40,
.X 39,
.measureX 4410 [] [.CZ 39 4538,.CZ 39 4409,.CZ 4538 4409],
.X 39,
.X 38,
.measureX 4409 [] [.CZ 38 4537,.CZ 38 4408,.CZ 4537 4408],
.X 38,
.X 37,
.measureX 4408 [] [.CZ 37 4536,.CZ 37 4407,.CZ 4536 4407],
.X 37,
.X 36,
.measureX 4407 [] [.CZ 36 4535,.CZ 36 4406,.CZ 4535 4406],
.X 36,
.X 35,
.measureX 4406 [] [.CZ 35 4534,.CZ 35 4405,.CZ 4534 4405],
.X 35,
.X 34,
.measureX 4405 [] [.CZ 34 4533,.CZ 34 4404,.CZ 4533 4404],
.X 34,
.X 33,
.measureX 4404 [] [.CZ 33 4532,.CZ 33 4403,.CZ 4532 4403],
.X 33,
.X 32,
.measureX 4403 [] [.CZ 32 4531,.CZ 32 4402,.CZ 4531 4402],
.X 32,
.X 31,
.measureX 4402 [] [.CZ 31 4530,.CZ 31 4401,.CZ 4530 4401],
.X 31,
.X 30,
.measureX 4401 [] [.CZ 30 4529,.CZ 30 4400,.CZ 4529 4400],
.X 30,
.X 29,
.measureX 4400 [] [.CZ 29 4528,.CZ 29 4399,.CZ 4528 4399],
.X 29,
.X 28,
.measureX 4399 [] [.CZ 28 4527,.CZ 28 4398,.CZ 4527 4398],
.X 28,
.X 27,
.measureX 4398 [] [.CZ 27 4526,.CZ 27 4397,.CZ 4526 4397],
.X 27,
.X 26,
.measureX 4397 [] [.CZ 26 4525,.CZ 26 4396,.CZ 4525 4396],
.X 26,
.X 25,
.measureX 4396 [] [.CZ 25 4524,.CZ 25 4395,.CZ 4524 4395],
.X 25,
.X 24,
.measureX 4395 [] [.CZ 24 4523,.CZ 24 4394,.CZ 4523 4394],
.X 24,
.X 23,
.measureX 4394 [] [.CZ 23 4522,.CZ 23 4393,.CZ 4522 4393],
.X 23,
.X 22,
.measureX 4393 [] [.CZ 22 4521,.CZ 22 4392,.CZ 4521 4392],
.X 22,
.X 21,
.measureX 4392 [] [.CZ 21 4520,.CZ 21 4391,.CZ 4520 4391],
.X 21,
.X 20,
.measureX 4391 [] [.CZ 20 4519,.CZ 20 4390,.CZ 4519 4390],
.X 20,
.X 19,
.measureX 4390 [] [.CZ 19 4518,.CZ 19 4389,.CZ 4518 4389],
.X 19,
.X 18,
.measureX 4389 [] [.CZ 18 4517,.CZ 18 4388,.CZ 4517 4388],
.X 18,
.X 17,
.measureX 4388 [] [.CZ 17 4516,.CZ 17 4387,.CZ 4516 4387],
.X 17,
.X 16
]
def block55:Program:=[
.measureX 4387 [] [.CZ 16 4515,.CZ 16 4386,.CZ 4515 4386],
.X 16,
.X 15,
.measureX 4386 [] [.CZ 15 4514,.CZ 15 4385,.CZ 4514 4385],
.X 15,
.X 14,
.measureX 4385 [] [.CZ 14 4513,.CZ 14 4384,.CZ 4513 4384],
.X 14,
.X 13,
.measureX 4384 [] [.CZ 13 4512,.CZ 13 4383,.CZ 4512 4383],
.X 13,
.X 12,
.measureX 4383 [] [.CZ 12 4511,.CZ 12 4382,.CZ 4511 4382],
.X 12,
.X 11,
.measureX 4382 [] [.CZ 11 4510,.CZ 11 4381,.CZ 4510 4381],
.X 11,
.X 10,
.measureX 4381 [] [.CZ 10 4509,.CZ 10 4380,.CZ 4509 4380],
.X 10,
.X 9,
.measureX 4380 [] [.CZ 9 4508,.CZ 9 4379,.CZ 4508 4379],
.X 9,
.X 8,
.measureX 4379 [] [.CZ 8 4507,.CZ 8 4378,.CZ 4507 4378],
.X 8,
.X 7,
.measureX 4378 [] [.CZ 7 4506,.CZ 7 4377,.CZ 4506 4377],
.X 7,
.X 6,
.measureX 4377 [] [.CZ 6 4505,.CZ 6 4376,.CZ 4505 4376],
.X 6,
.X 5,
.measureX 4376 [] [.CZ 5 4375],
.X 5,
.X 4,
.measureX 4375 [] [.CZ 4 4374],
.X 4,
.X 3,
.measureX 4374 [] [.CZ 3 4373],
.X 3,
.X 2,
.measureX 4373 [] [.CZ 2 4760],
.X 2,
.CX 4113 4505,
.CX 4113 4506,
.CX 4113 4507,
.CX 4113 4508,
.CX 4113 4509,
.CX 4113 4510,
.CX 4113 4511,
.CX 4113 4512,
.CX 4113 4513,
.CX 4113 4514,
.CX 4113 4515,
.CX 4113 4516,
.CX 4113 4517,
.CX 4113 4518,
.CX 4113 4519,
.CX 4113 4520,
.CX 4113 4521,
.CX 4113 4522,
.CX 4113 4523,
.CX 4113 4524,
.CX 4113 4525,
.CX 4113 4526,
.CX 4113 4527,
.CX 4113 4528,
.CX 4113 4529,
.CX 4113 4530,
.CX 4113 4531,
.CX 4113 4532,
.CX 4113 4533,
.CX 4113 4534,
.CX 4113 4535,
.CX 4113 4536,
.CX 4113 4537,
.CX 4113 4538,
.CX 4113 4539,
.CX 4113 4540,
.CX 4113 4541,
.CX 4113 4542,
.CX 4113 4543,
.CX 4113 4544,
.CX 4113 4545,
.CX 4113 4546,
.CX 4113 4547,
.CX 4113 4548,
.CX 4113 4549,
.CX 4113 4550,
.CX 4113 4551,
.CX 4113 4552,
.CX 4113 4553,
.CX 4113 4554,
.CX 4113 4555,
.CX 4113 4556,
.CX 4113 4557,
.CX 4113 4558,
.CX 4113 4559,
.CX 4113 4560,
.CX 4113 4561,
.CX 4113 4562,
.CX 4113 4563,
.CX 4113 4564,
.CX 4113 4565,
.CX 4113 4566,
.CX 4113 4567,
.CX 4113 4568,
.CX 4113 4569,
.CX 4113 4570,
.CX 4113 4571,
.CX 4113 4572,
.CX 4113 4573,
.CX 4113 4574,
.CX 4113 4575,
.CX 4113 4576,
.CX 4113 4577,
.CX 4113 4578,
.CX 4113 4579,
.CX 4113 4580,
.CX 4113 4581,
.CX 4113 4582,
.CX 4113 4583,
.CX 4113 4584,
.CX 4113 4585,
.CX 4113 4586,
.CX 4113 4587,
.CX 4113 4588
]
def block56:Program:=[
.CX 4113 4589,
.CX 4113 4590,
.CX 4113 4591,
.CX 4113 4592,
.CX 4113 4593,
.CX 4113 4594,
.CX 4113 4595,
.CX 4113 4596,
.CX 4113 4597,
.CX 4113 4598,
.CX 4113 4599,
.CX 4113 4600,
.CX 4113 4601,
.CX 4113 4602,
.CX 4113 4603,
.CX 4113 4604,
.CX 4113 4605,
.CX 4113 4606,
.CX 4113 4607,
.CX 4113 4608,
.CX 4113 4609,
.CX 4113 4610,
.CX 4113 4611,
.CX 4113 4612,
.CX 4113 4613,
.CX 4113 4614,
.CX 4113 4615,
.CX 4113 4616,
.CX 4113 4617,
.CX 4113 4618,
.CX 4113 4619,
.CX 4113 4620,
.CX 4113 4621,
.CX 4113 4622,
.CX 4113 4623,
.CX 4113 4624,
.CX 4113 4625,
.CX 4113 4626,
.CX 4113 4627,
.CX 4113 4628,
.CX 4113 4629,
.CX 4113 4630,
.CX 4113 4631,
.CX 4113 4632,
.CX 4113 4633,
.CX 4113 4634,
.CX 4113 4635,
.CX 4113 4636,
.CX 4113 4637,
.CX 4113 4638,
.CX 4113 4639,
.CX 4113 4640,
.CX 4113 4641,
.CX 4113 4642,
.CX 4113 4643,
.CX 4113 4644,
.CX 4113 4645,
.CX 4113 4646,
.CX 4113 4647,
.CX 4113 4648,
.CX 4113 4649,
.CX 4113 4650,
.CX 4113 4651,
.CX 4113 4652,
.CX 4113 4653,
.CX 4113 4654,
.CX 4113 4655,
.CX 4113 4656,
.CX 4113 4657,
.CX 4113 4658,
.CX 4113 4659,
.CX 4113 4660,
.CX 4113 4661,
.CX 4113 4662,
.CX 4113 4663,
.X 4629,
.X 4630,
.X 4631,
.X 4632,
.X 4633,
.X 4634,
.X 4635,
.X 4636,
.X 4637,
.X 4638,
.X 4639,
.X 4640,
.X 4641,
.X 4642,
.X 4643,
.X 4644,
.X 4645,
.X 4646,
.X 4647,
.X 4648,
.X 4649,
.X 4650,
.X 4651,
.X 4652,
.X 4653,
.X 4654,
.X 4655,
.X 4656,
.X 4657,
.X 4658,
.X 4659,
.X 4660,
.X 4661,
.X 4662,
.X 4663,
.CX 4371 4629,
.CX 4371 4760,
.CCX 4629 4760 4373,
.CX 4371 4373,
.CX 4371 4760,
.CX 4371 4629,
.CX 4372 4630,
.CX 4372 4373,
.CCX 4630 4373 4374,
.CX 4372 4374,
.CX 4372 4373,
.CX 4372 4630,
.CX 4796 4631,
.CX 4796 4374,
.CCX 4631 4374 4375,
.CX 4796 4375,
.CX 4796 4374,
.CX 4796 4631
]
def block57:Program:=[
.CX 4797 4632,
.CX 4797 4375,
.CCX 4632 4375 4376,
.CX 4797 4376,
.CX 4797 4375,
.CX 4797 4632,
.CX 4798 4633,
.CX 4798 4376,
.CCX 4633 4376 4377,
.CX 4798 4377,
.CX 4798 4376,
.CX 4798 4633,
.CX 4799 4634,
.CX 4799 4377,
.CCX 4634 4377 4378,
.CX 4799 4378,
.CX 4799 4377,
.CX 4799 4634,
.CX 4800 4635,
.CX 4800 4378,
.CCX 4635 4378 4379,
.CX 4800 4379,
.CX 4800 4378,
.CX 4800 4635,
.CX 4801 4636,
.CX 4801 4379,
.CCX 4636 4379 4380,
.CX 4801 4380,
.CX 4801 4379,
.CX 4801 4636,
.CX 4802 4637,
.CX 4802 4380,
.CCX 4637 4380 4381,
.CX 4802 4381,
.CX 4802 4380,
.CX 4802 4637,
.CX 4803 4638,
.CX 4803 4381,
.CCX 4638 4381 4382,
.CX 4803 4382,
.CX 4803 4381,
.CX 4803 4638,
.CX 4804 4639,
.CX 4804 4382,
.CCX 4639 4382 4383,
.CX 4804 4383,
.CX 4804 4382,
.CX 4804 4639,
.CX 4805 4640,
.CX 4805 4383,
.CCX 4640 4383 4384,
.CX 4805 4384,
.CX 4805 4383,
.CX 4805 4640,
.CX 4806 4641,
.CX 4806 4384,
.CCX 4641 4384 4385,
.CX 4806 4385,
.CX 4806 4384,
.CX 4806 4641,
.CX 4807 4642,
.CX 4807 4385,
.CCX 4642 4385 4386,
.CX 4807 4386,
.CX 4807 4385,
.CX 4807 4642,
.CX 4808 4643,
.CX 4808 4386,
.CCX 4643 4386 4387,
.CX 4808 4387,
.CX 4808 4386,
.CX 4808 4643,
.CX 4809 4644,
.CX 4809 4387,
.CCX 4644 4387 4388,
.CX 4809 4388,
.CX 4809 4387,
.CX 4809 4644,
.CX 4810 4645,
.CX 4810 4388,
.CCX 4645 4388 4389,
.CX 4810 4389,
.CX 4810 4388,
.CX 4810 4645,
.CX 4811 4646,
.CX 4811 4389,
.CCX 4646 4389 4390,
.CX 4811 4390,
.CX 4811 4389,
.CX 4811 4646,
.CX 4812 4647,
.CX 4812 4390,
.CCX 4647 4390 4391,
.CX 4812 4391,
.CX 4812 4390,
.CX 4812 4647,
.CX 4813 4648,
.CX 4813 4391,
.CCX 4648 4391 4392,
.CX 4813 4392,
.CX 4813 4391,
.CX 4813 4648,
.CX 4814 4649,
.CX 4814 4392,
.CCX 4649 4392 4393,
.CX 4814 4393,
.CX 4814 4392,
.CX 4814 4649,
.CX 4815 4650,
.CX 4815 4393,
.CCX 4650 4393 4394,
.CX 4815 4394,
.CX 4815 4393,
.CX 4815 4650,
.CX 4816 4651,
.CX 4816 4394,
.CCX 4651 4394 4395,
.CX 4816 4395,
.CX 4816 4394,
.CX 4816 4651,
.CX 4817 4652,
.CX 4817 4395,
.CCX 4652 4395 4396,
.CX 4817 4396,
.CX 4817 4395,
.CX 4817 4652
]
def block58:Program:=[
.CX 4818 4653,
.CX 4818 4396,
.CCX 4653 4396 4397,
.CX 4818 4397,
.CX 4818 4396,
.CX 4818 4653,
.CX 4819 4654,
.CX 4819 4397,
.CCX 4654 4397 4398,
.CX 4819 4398,
.CX 4819 4397,
.CX 4819 4654,
.CX 4820 4655,
.CX 4820 4398,
.CCX 4655 4398 4399,
.CX 4820 4399,
.CX 4820 4398,
.CX 4820 4655,
.CX 4821 4656,
.CX 4821 4399,
.CCX 4656 4399 4400,
.CX 4821 4400,
.CX 4821 4399,
.CX 4821 4656,
.CX 4822 4657,
.CX 4822 4400,
.CCX 4657 4400 4401,
.CX 4822 4401,
.CX 4822 4400,
.CX 4822 4657,
.CX 4823 4658,
.CX 4823 4401,
.CCX 4658 4401 4402,
.CX 4823 4402,
.CX 4823 4401,
.CX 4823 4658,
.CX 4824 4659,
.CX 4824 4402,
.CCX 4659 4402 4403,
.CX 4824 4403,
.CX 4824 4402,
.CX 4824 4659,
.CX 4825 4660,
.CX 4825 4403,
.CCX 4660 4403 4404,
.CX 4825 4404,
.CX 4825 4403,
.CX 4825 4660,
.CX 4826 4661,
.CX 4826 4404,
.CCX 4661 4404 4405,
.CX 4826 4405,
.CX 4826 4404,
.CX 4826 4661,
.CX 4827 4662,
.CX 4827 4405,
.CCX 4662 4405 4406,
.CX 4827 4406,
.CX 4827 4405,
.CX 4827 4662,
.CX 4828 4663,
.CX 4406 4663,
.measureX 4406 [] [.CZ 4827 4662,.CZ 4827 4405,.CZ 4662 4405],
.CX 4827 4662,
.CX 4405 4662,
.measureX 4405 [] [.CZ 4826 4661,.CZ 4826 4404,.CZ 4661 4404],
.CX 4826 4661,
.CX 4404 4661,
.measureX 4404 [] [.CZ 4825 4660,.CZ 4825 4403,.CZ 4660 4403],
.CX 4825 4660,
.CX 4403 4660,
.measureX 4403 [] [.CZ 4824 4659,.CZ 4824 4402,.CZ 4659 4402],
.CX 4824 4659,
.CX 4402 4659,
.measureX 4402 [] [.CZ 4823 4658,.CZ 4823 4401,.CZ 4658 4401],
.CX 4823 4658,
.CX 4401 4658,
.measureX 4401 [] [.CZ 4822 4657,.CZ 4822 4400,.CZ 4657 4400],
.CX 4822 4657,
.CX 4400 4657,
.measureX 4400 [] [.CZ 4821 4656,.CZ 4821 4399,.CZ 4656 4399],
.CX 4821 4656,
.CX 4399 4656,
.measureX 4399 [] [.CZ 4820 4655,.CZ 4820 4398,.CZ 4655 4398],
.CX 4820 4655,
.CX 4398 4655,
.measureX 4398 [] [.CZ 4819 4654,.CZ 4819 4397,.CZ 4654 4397],
.CX 4819 4654,
.CX 4397 4654,
.measureX 4397 [] [.CZ 4818 4653,.CZ 4818 4396,.CZ 4653 4396],
.CX 4818 4653,
.CX 4396 4653,
.measureX 4396 [] [.CZ 4817 4652,.CZ 4817 4395,.CZ 4652 4395],
.CX 4817 4652,
.CX 4395 4652,
.measureX 4395 [] [.CZ 4816 4651,.CZ 4816 4394,.CZ 4651 4394],
.CX 4816 4651,
.CX 4394 4651,
.measureX 4394 [] [.CZ 4815 4650,.CZ 4815 4393,.CZ 4650 4393],
.CX 4815 4650,
.CX 4393 4650,
.measureX 4393 [] [.CZ 4814 4649,.CZ 4814 4392,.CZ 4649 4392],
.CX 4814 4649,
.CX 4392 4649,
.measureX 4392 [] [.CZ 4813 4648,.CZ 4813 4391,.CZ 4648 4391],
.CX 4813 4648,
.CX 4391 4648,
.measureX 4391 [] [.CZ 4812 4647,.CZ 4812 4390,.CZ 4647 4390],
.CX 4812 4647,
.CX 4390 4647,
.measureX 4390 [] [.CZ 4811 4646,.CZ 4811 4389,.CZ 4646 4389],
.CX 4811 4646,
.CX 4389 4646,
.measureX 4389 [] [.CZ 4810 4645,.CZ 4810 4388,.CZ 4645 4388],
.CX 4810 4645,
.CX 4388 4645,
.measureX 4388 [] [.CZ 4809 4644,.CZ 4809 4387,.CZ 4644 4387],
.CX 4809 4644,
.CX 4387 4644,
.measureX 4387 [] [.CZ 4808 4643,.CZ 4808 4386,.CZ 4643 4386],
.CX 4808 4643,
.CX 4386 4643,
.measureX 4386 [] [.CZ 4807 4642,.CZ 4807 4385,.CZ 4642 4385],
.CX 4807 4642,
.CX 4385 4642,
.measureX 4385 [] [.CZ 4806 4641,.CZ 4806 4384,.CZ 4641 4384],
.CX 4806 4641,
.CX 4384 4641
]
def block59:Program:=[
.measureX 4384 [] [.CZ 4805 4640,.CZ 4805 4383,.CZ 4640 4383],
.CX 4805 4640,
.CX 4383 4640,
.measureX 4383 [] [.CZ 4804 4639,.CZ 4804 4382,.CZ 4639 4382],
.CX 4804 4639,
.CX 4382 4639,
.measureX 4382 [] [.CZ 4803 4638,.CZ 4803 4381,.CZ 4638 4381],
.CX 4803 4638,
.CX 4381 4638,
.measureX 4381 [] [.CZ 4802 4637,.CZ 4802 4380,.CZ 4637 4380],
.CX 4802 4637,
.CX 4380 4637,
.measureX 4380 [] [.CZ 4801 4636,.CZ 4801 4379,.CZ 4636 4379],
.CX 4801 4636,
.CX 4379 4636,
.measureX 4379 [] [.CZ 4800 4635,.CZ 4800 4378,.CZ 4635 4378],
.CX 4800 4635,
.CX 4378 4635,
.measureX 4378 [] [.CZ 4799 4634,.CZ 4799 4377,.CZ 4634 4377],
.CX 4799 4634,
.CX 4377 4634,
.measureX 4377 [] [.CZ 4798 4633,.CZ 4798 4376,.CZ 4633 4376],
.CX 4798 4633,
.CX 4376 4633,
.measureX 4376 [] [.CZ 4797 4632,.CZ 4797 4375,.CZ 4632 4375],
.CX 4797 4632,
.CX 4375 4632,
.measureX 4375 [] [.CZ 4796 4631,.CZ 4796 4374,.CZ 4631 4374],
.CX 4796 4631,
.CX 4374 4631,
.measureX 4374 [] [.CZ 4372 4630,.CZ 4372 4373,.CZ 4630 4373],
.CX 4372 4630,
.CX 4373 4630,
.measureX 4373 [] [.CZ 4371 4629,.CZ 4371 4760,.CZ 4629 4760],
.CX 4371 4629,
.CX 4760 4629,
.X 4629,
.X 4630,
.X 4631,
.X 4632,
.X 4633,
.X 4634,
.X 4635,
.X 4636,
.X 4637,
.X 4638,
.X 4639,
.X 4640,
.X 4641,
.X 4642,
.X 4643,
.X 4644,
.X 4645,
.X 4646,
.X 4647,
.X 4648,
.X 4649,
.X 4650,
.X 4651,
.X 4652,
.X 4653,
.X 4654,
.X 4655,
.X 4656,
.X 4657,
.X 4658,
.X 4659,
.X 4660,
.X 4661,
.X 4662,
.X 4663
]
def join1_3:Program:=block1++block2
def join0_3:Program:=block0++join1_3
def join3_5:Program:=block3++block4
def join5_7:Program:=block5++block6
def join3_7:Program:=join3_5++join5_7
def join0_7:Program:=join0_3++join3_7
def join7_9:Program:=block7++block8
def join9_11:Program:=block9++block10
def join7_11:Program:=join7_9++join9_11
def join11_13:Program:=block11++block12
def join13_15:Program:=block13++block14
def join11_15:Program:=join11_13++join13_15
def join7_15:Program:=join7_11++join11_15
def join0_15:Program:=join0_7++join7_15
def join16_18:Program:=block16++block17
def join15_18:Program:=block15++join16_18
def join18_20:Program:=block18++block19
def join20_22:Program:=block20++block21
def join18_22:Program:=join18_20++join20_22
def join15_22:Program:=join15_18++join18_22
def join22_24:Program:=block22++block23
def join24_26:Program:=block24++block25
def join22_26:Program:=join22_24++join24_26
def join26_28:Program:=block26++block27
def join28_30:Program:=block28++block29
def join26_30:Program:=join26_28++join28_30
def join22_30:Program:=join22_26++join26_30
def join15_30:Program:=join15_22++join22_30
def join0_30:Program:=join0_15++join15_30
def join31_33:Program:=block31++block32
def join30_33:Program:=block30++join31_33
def join33_35:Program:=block33++block34
def join35_37:Program:=block35++block36
def join33_37:Program:=join33_35++join35_37
def join30_37:Program:=join30_33++join33_37
def join37_39:Program:=block37++block38
def join39_41:Program:=block39++block40
def join37_41:Program:=join37_39++join39_41
def join41_43:Program:=block41++block42
def join43_45:Program:=block43++block44
def join41_45:Program:=join41_43++join43_45
def join37_45:Program:=join37_41++join41_45
def join30_45:Program:=join30_37++join37_45
def join46_48:Program:=block46++block47
def join45_48:Program:=block45++join46_48
def join48_50:Program:=block48++block49
def join50_52:Program:=block50++block51
def join48_52:Program:=join48_50++join50_52
def join45_52:Program:=join45_48++join48_52
def join52_54:Program:=block52++block53
def join54_56:Program:=block54++block55
def join52_56:Program:=join52_54++join54_56
def join56_58:Program:=block56++block57
def join58_60:Program:=block58++block59
def join56_60:Program:=join56_58++join58_60
def join52_60:Program:=join52_56++join56_60
def join45_60:Program:=join45_52++join52_60
def join30_60:Program:=join30_45++join45_60
def join0_60:Program:=join0_30++join30_60
def literal:Program:=join0_60

end ECDSAAdd.Entrant.KnownCMidStaged
end

section
namespace ECDSAAdd.Entrant.C163Low4Middle
open Arithmetic Arithmetic.CuccaroStreamedSquareWideLayout
set_option autoImplicit false

set_option maxRecDepth 100000
set_option maxHeartbeats 100000000
attribute [local irreducible] specialChecked

theorem special_free : q∉wires specialChecked.out ∧ r∉wires specialChecked.out := by
 have off:=(special_cert.support [q,r] middle specialChecked.out).2
 exact ⟨off q (by simp),off r (by simp)⟩

-- assemble.py: dropped ECDSAAdd.Entrant.C163Low4Middle.special_run
/-- replay relief (odd-word): both ZeroSet compiles on `owCompile`. -/
theorem bank_fast : (ZeroSetDevelop.owCompile (ZeroSetDevelop.owMask [q,r]) literal).elim false
    (fun o => (ZeroSetDevelop.owCompile (ZeroSetDevelop.owMask hs) o).elim false
      (fun o2 => ParkAProgramBool.programEq ECDSAAdd.Entrant.KnownCMidStaged.literal o2)) = true := by
 decide +kernel

theorem bank_match : (ZeroSetDevelop.compileS? hs specialChecked.out).elim false
    (fun c => ParkAProgramBool.programEq ECDSAAdd.Entrant.KnownCMidStaged.literal c.out) = true := by
 have h := bank_fast
 rw [specialChecked_fast, Option.elim_some] at h
 -- syntactic match for the kernel (a `simpa` here made it evaluate the compile: +48 s)
 exact ZeroSetDevelop.owElim_of_fast hs specialChecked.out
  (fun o2 => ParkAProgramBool.programEq ECDSAAdd.Entrant.KnownCMidStaged.literal o2) h

theorem compiled_bank : (ZeroSetDevelop.compileS? hs specialChecked.out).isSome=true :=
 ECDSAAdd.Entrant.D1Opt.isSome_of_elim bank_match

def bankChecked : ZeroSetDevelop.CheckedS hs specialChecked.out :=
 (ZeroSetDevelop.compileS? hs specialChecked.out).get compiled_bank
attribute [local irreducible] bankChecked

theorem bank_cert : ZeroSetDevelop.SRewrites hs specialChecked.out bankChecked.out := bankChecked.proof

end ECDSAAdd.Entrant.C163Low4Middle

end

-- C163Low4 component Low4PlainPrelude
section
namespace ECDSAAdd.Entrant.C163Low4Fold
open Arithmetic Arithmetic.CuccaroStreamedSquareWideLayout C163Fold
set_option autoImplicit false

set_option maxRecDepth 100000
set_option maxHeartbeats 50000000
abbrev accReg:=C163Fold.accReg
abbrev accZ_mem:=C163Fold.accZ_mem
abbrev accZ:=C163Fold.accZ
abbrev accBank:=C163Fold.accBank
abbrev hiReg:=C163Fold.hiReg
abbrev wBuild:=C163Fold.wBuild
abbrev wUnbuild:=C163Fold.wUnbuild
abbrev acc_lengths:=C163Fold.acc_lengths

abbrev hiReg_product:=C163Fold.hiReg_product
abbrev accReg_work:=C163Fold.accReg_work
abbrev accReg_in:=C163Fold.accReg_in
abbrev accReg_away:=C163Fold.accReg_away
abbrev other_away:=C163Fold.other_away
abbrev cFlipK:=C163Low4Facts.Klow
def aMiddle (L:CuccaroStreamedSquareWideLayout) (g:Wire):Program:=
 maskedConstant g (accReg L) cFlipK++(qprogTq L.measuredCore SquareReduction.p++maskedConstant g (accReg L) cFlipK)
theorem payload_mod16 (L:CuccaroStreamedSquareWideLayout) (base:BasisState):payload L base%16=0:=by
 simp [payload,Nat.add_mod,Nat.mul_mod]
theorem flip_run (L:CuccaroStreamedSquareWideLayout) (hw:L.Widths) (hn:L.wires.Nodup)
 (g:Wire) (hg:g∉accReg L) (s:State) (m:List Bool) (hz:regValue (accReg L) s.basis%16=0):
 (run (maskedConstant g (accReg L) cFlipK) m s).phase=s.phase ∧
 (∀q,q∉accReg L → (run (maskedConstant g (accReg L) cFlipK) m s).basis q=s.basis q) ∧
 regValue (accReg L) (run (maskedConstant g (accReg L) cFlipK) m s).basis=
 (if s.basis g then cFlipK-regValue (accReg L) s.basis else regValue (accReg L) s.basis):=
 C163Low4Facts.flip_run _ (acc_lengths L hw).1 (OwnDiagAll12Square.accReg_nodup L hn) g hg s m hz
end ECDSAAdd.Entrant.C163Low4Fold

end

-- C163Low4 component Low4Plain
section
namespace ECDSAAdd.Entrant.C163Low4Fold
open Arithmetic Arithmetic.CuccaroStreamedSquareWideLayout InverseCarryDevelop
 ControlLoan1589BFFold ThirdSavedCarryDevelop ZeroReadDevelop C163Fold
set_option autoImplicit false

set_option maxRecDepth 100000
set_option maxHeartbeats 50000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
attribute [local irreducible] ECDSAAdd.wires
theorem a_middle_good (L : CuccaroStreamedSquareWideLayout) (hw:L.Widths) (hn:L.wires.Nodup)
    (g : Wire) (hg:g∉L.wires) (base : BasisState) (hc:L.PairClean base) (O : Nat) (hO:O<SquareReduction.p)
    (s : State) (m : List Bool) (hf:SquareFrame L.core.out base O s.basis) :
    let u:=middleState (wBuild L) (aMiddle L g) s m
    regValue (accReg L) u.basis=payload L s.basis ∧
    regValue (hiReg L) u.basis=regValue (hiReg L) s.basis ∧
    (∀w∈accZ L,u.basis w=false) ∧ (∀w∈accBank L,u.basis w=false) ∧ u.basis L.core.cin=false ∧ (∀q,q∉accReg L → q∉L.core.out → u.basis q=s.basis q) := by
  have lens := acc_lengths L hw
  have clean := L.squareFrame_clean hn base s.basis O hf hc
  let b0 := s.basis
  have prodOut := L.product_out_disjoint hn
  have auxAway (q : Wire) (hq : q∈L.foldPad++L.core.work++[L.core.productHigh,L.core.outHigh,
      L.core.workHigh,L.core.cin,L.core.normFlag,L.core.modFlag]) : q∉L.core.out :=
    (L.pairAuxAway hn q hq).2
  have gAcc : g∉accReg L := fun h => hg (accReg_in L g h)
  have gOut : g∉L.core.out := fun h => hg (by simp [CuccaroStreamedSquareWideLayout.wires,CuccaroStreamedSquareLayout.wires,h])
  have workZero : ∀q∈L.core.work,b0 q=false := (regValue_zero _ _).mp clean.work
  have padZero : ∀q∈L.foldPad,b0 q=false := (regValue_zero _ _).mp clean.pad
  have hz : ∀q∈accZ L,b0 q=false := by
    intro q hq
    rcases accZ_mem L q hq with h|h
    · exact padZero q h
    · exact workZero q (List.mem_of_mem_drop h)
  have hb : ∀q∈accBank L,b0 q=false := fun q hq => padZero q (List.mem_of_mem_take hq)
  have prodNotOut (q : Wire) (hq : q∈L.core.product) : q∉L.core.out :=
    fun ho => List.disjoint_left.mp prodOut hq ho
  have agree0 : ∀q∈L.core.product,b0 q=base q := fun q hq => hf.2 q (prodNotOut q hq)
  let A := payload L base
  have hA : A<2^163 := payload_lt L hw base
  have hAmod:A%16=0:=payload_mod16 L base
  have hAK : A≤cFlipK := by
    unfold cFlipK C163Low4Facts.Klow
    norm_num at hA hAmod ⊢
    omega
  let A' := if base g then cFlipK-A else A
  have hA' : A'<2^163 := by
    simp only [A']; split
    · unfold cFlipK C163Low4Facts.Klow; omega
    · exact hA
  have hAmod':A'%16=0:=by
    dsimp only [A']
    split
    · exact C163Low4Facts.sub_mod16 A hAmod
    · exact hAmod
  have accZero : regValue (accReg L) b0=0 :=
    (regValue_zero _ _).mpr (fun q hq => workZero q (accReg_work L q hq))
  have hhi : regValue (hiReg L) b0=regValue (hiReg L) base :=
    regValue_congr _ _ _ (fun q hq => agree0 q (hiReg_product L q hq))
  have hA0 : payload L b0=payload L base := payload_congr L b0 base agree0
  have hbuild : Triple (SquareFrame (accReg L) b0 0) (wBuild L) (SquareFrame (accReg L) b0 A) := by
    have h:=buildFull_triple L hw hn b0 hz hb clean.cin
    rw [hA0] at h
    exact h
  let mb := measurementCount (wBuild L)
  let m1 := m.drop mb
  let mc := measurementCount (maskedConstant g (accReg L) cFlipK)
  let m2 := m1.drop mc
  let mk := measurementCount (qprogTq L.measuredCore SquareReduction.p)
  let m3 := m2.drop mk
  let u := run (wBuild L) (m.take mb) s
  have eu := hbuild s (m.take mb) ⟨accZero,fun _ _ => rfl⟩
  change u.phase=s.phase ∧ SquareFrame (accReg L) b0 A u.basis at eu
  have gU : u.basis g=base g := (eu.2.2 g gAcc).trans (hf.2 g gOut)
  let u1 := run (maskedConstant g (accReg L) cFlipK) (m1.take mc) u
  have fl := flip_run L hw hn g gAcc u (m1.take mc) (by rw [eu.2.1];exact hAmod)
  change u1.phase=u.phase ∧ (∀q,q∉accReg L → u1.basis q=u.basis q) ∧
    regValue (accReg L) u1.basis=(if u.basis g then cFlipK-regValue (accReg L) u.basis
      else regValue (accReg L) u.basis) at fl
  rw [gU,eu.2.1] at fl
  have accU1 : regValue (accReg L) u1.basis=A' := fl.2.2
  have keepU (q : Wire) (hq : q∈L.foldPad++[L.core.productHigh,L.core.outHigh,L.core.workHigh,L.core.cin,
      L.core.normFlag,L.core.modFlag]++L.core.out++L.core.product++L.core.work.drop 163) : u1.basis q=b0 q :=
    (fl.2.1 q (accReg_away L hn q hq)).trans (eu.2.2 q (accReg_away L hn q hq))
  have workU : regValue L.core.work u1.basis=A' := by
    have sp := regValue_append (L.core.work.take 163) (L.core.work.drop 163) u1.basis
    rw [List.take_append_drop] at sp
    have hi : regValue (L.core.work.drop 163) u1.basis=0 :=
      (regValue_zero _ _).mpr (fun q hq => (keepU q (by simp [hq])).trans (workZero q (List.mem_of_mem_drop hq)))
    rw [sp,hi]
    simpa [accReg,acc] using accU1
  have outU : regValue L.core.out u1.basis=O :=
    (regValue_congr _ _ _ (fun q hq => keepU q (by simp [hq]))).trans hf.1
  have coreNd : L.measuredCore.wires.Nodup :=
    (List.nodup_cons.mp (by simpa using L.measuredFold_interfaces hn [] (by simp))).2
  have hp : SquareReduction.p+SquareReduction.c=2^256 := by
    norm_num [SquareReduction.p,SquareReduction.B,SquareReduction.c]
  have hAp : A'<SquareReduction.p := lt_of_lt_of_le hA' (by norm_num [SquareReduction.p,SquareReduction.B,SquareReduction.c])
  have carryU : ∀q∈L.measuredCore.carry,u1.basis q=false := by
    intro q hq
    simp only [measuredCore,foldCarry,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with hq|rfl|rfl
    · exact (keepU q (by simp [hq])).trans (padZero q hq)
    · exact (keepU _ (by simp)).trans clean.productHigh
    · exact (keepU _ (by simp)).trans clean.workHigh
  have ek := QCore.qprog_correctTq L.measuredCore 256 SquareReduction.c SquareReduction.p (L.measuredCore_widths hw)
    coreNd (by decide) hp (by norm_num [SquareReduction.c]) A' O hAp hO u1 (m2.take mk)
    workU outU ((keepU _ (by simp [measuredCore])).trans clean.outHigh)
    ((keepU _ (by simp [measuredCore])).trans clean.modFlag)
    carryU ((keepU _ (by simp [measuredCore])).trans clean.cin)
  let v := run (qprogTq L.measuredCore SquareReduction.p) (m2.take mk) u1
  change v.phase=u1.phase ∧ regValue L.core.out v.basis=(A'+(SquareReduction.p-1-O))%SquareReduction.p ∧
    ∀q,q∉L.core.out → v.basis q=u1.basis q at ek
  have accOut (q : Wire) (hq : q∈accReg L) : q∉L.core.out := auxAway q (by simp [accReg_work L q hq])
  have gV : v.basis g=base g := (ek.2.2 g gOut).trans ((fl.2.1 g gAcc).trans gU)
  have accV : regValue (accReg L) v.basis=A' :=
    (regValue_congr _ _ _ (fun q hq => ek.2.2 q (accOut q hq))).trans accU1
  let v1 := run (maskedConstant g (accReg L) cFlipK) (m3.take mc) v
  have fl2 := flip_run L hw hn g gAcc v (m3.take mc) (by rw [accV];exact hAmod')
  change v1.phase=v.phase ∧ (∀q,q∉accReg L → v1.basis q=v.basis q) ∧
    regValue (accReg L) v1.basis=(if v.basis g then cFlipK-regValue (accReg L) v.basis
      else regValue (accReg L) v.basis) at fl2
  rw [gV,accV] at fl2
  have back : (if base g then cFlipK-A' else A')=A := by
    simp only [A']
    cases base g
    · simp
    · simp only [if_true]; omega
  rw [back] at fl2
  let base2 : BasisState := fun q => if q∈L.core.out then v1.basis q else b0 q
  have b2off (q : Wire) (hq : q∉L.core.out) : base2 q=b0 q := by simp [base2,hq]
  have frame2 : SquareFrame (accReg L) base2 A v1.basis := by
    refine ⟨fl2.2.2,?_⟩
    intro q hq
    by_cases ho : q∈L.core.out
    · simp [base2,ho]
    · rw [b2off q ho,fl2.2.1 q hq,ek.2.2 q ho,fl.2.1 q hq]; exact eu.2.2 q hq
  have hz2 : ∀q∈accZ L,base2 q=false := by
    intro q hq
    have hp:q∈L.foldPad:=List.mem_of_mem_drop (List.mem_of_mem_take hq)
    have ho:q∉L.core.out:=auxAway q (by simp [hp])
    rw [b2off q ho]
    exact hz q hq
  have hb2 : ∀q∈accBank L,base2 q=false := by
    intro q hq
    have ho : q∉L.core.out := auxAway q (by simp [List.mem_of_mem_take hq])
    rw [b2off q ho]; exact hb q hq
  have hi2 : base2 L.core.cin=false := by
    rw [b2off _ (auxAway _ (by simp))]; exact clean.cin
  have hhi2 : regValue (hiReg L) base2=regValue (hiReg L) base :=
    regValue_congr _ _ _ (fun q hq => (b2off q (prodNotOut q (hiReg_product L q hq))).trans
      (agree0 q (hiReg_product L q hq)))
  have offAcc (q : Wire) (hq:q∈hiReg L ∨ q∈L.foldPad ∨ q∈L.core.work.drop 163 ∨
      q∈[L.core.productHigh,L.core.outHigh,L.core.workHigh,L.core.cin,L.core.normFlag,L.core.modFlag]) : q∉accReg L := by
    apply (other_away L hn q ?_).2
    tauto
  have source:regValue (hiReg L) v1.basis=regValue (hiReg L) base :=
    (regValue_congr _ _ _ (fun q hq=>frame2.2 q (offAcc q (Or.inl hq)))).trans hhi2
  have zv:∀q∈accZ L,v1.basis q=false := by
    intro q hq
    have na:q∉accReg L := by
      rcases accZ_mem L q hq with h|h
      · exact offAcc q (Or.inr (Or.inl h))
      · apply offAcc q
        have hd:(L.core.work.drop 163).drop 33=L.core.work.drop 196 := by simp [List.drop_drop]
        rw [←hd] at h
        exact Or.inr (Or.inr (Or.inl (List.mem_of_mem_drop h)))
    exact (frame2.2 q na).trans (hz2 q hq)
  have bv:∀q∈accBank L,v1.basis q=false := by
    intro q hq
    exact (frame2.2 q (offAcc q (Or.inr (Or.inl (List.mem_of_mem_take hq))))).trans (hb2 q hq)
  have iv:v1.basis L.core.cin=false :=
    (frame2.2 _ (offAcc _ (by simp))).trans hi2
  have midEq:middleState (wBuild L) (aMiddle L g) s m=v1 := by
    simp only [middleState,aMiddle,run_append,measurementCount_append,
      (maskedConstant_counts _ _ _).2,Nat.zero_add,Nat.add_zero,List.take_zero,List.drop_zero,List.drop_drop]
    dsimp only [v1,v,u1,u,m3,m2,m1,mc,mb,mk]
    simp only [(maskedConstant_counts _ _ _).2,List.take_zero,List.drop_zero,Nat.add_zero,List.take_take,Nat.min_self,List.drop_take,Nat.sub_self]
  rw [midEq]
  exact ⟨frame2.1.trans hA0.symm,source.trans hhi.symm,zv,bv,iv,fun q ha ho=>(frame2.2 q ha).trans (b2off q ho)⟩

theorem plain_frame (L : CuccaroStreamedSquareWideLayout) (hw:L.Widths) (hn:L.wires.Nodup)
 (g:Wire) (hg:g∉L.wires) (base:BasisState) (hc:L.PairClean base) (O:Nat) (hO:O<SquareReduction.p) :
 Triple (SquareFrame L.core.out base O) ((wBuild L++aMiddle L g)++wUnbuild L)
  (SquareFrame L.core.out base
   (((if base g then cFlipK-payload L base else payload L base)+
     (SquareReduction.p-1-O))%SquareReduction.p)) := by
  intro s m hf
  have lens := acc_lengths L hw
  have clean := L.squareFrame_clean hn base s.basis O hf hc
  let b0 := s.basis
  have prodOut := L.product_out_disjoint hn
  have auxAway (q : Wire) (hq : q∈L.foldPad++L.core.work++[L.core.productHigh,L.core.outHigh,
      L.core.workHigh,L.core.cin,L.core.normFlag,L.core.modFlag]) : q∉L.core.out :=
    (L.pairAuxAway hn q hq).2
  have gAcc : g∉accReg L := fun h => hg (accReg_in L g h)
  have gOut : g∉L.core.out := fun h => hg (by simp [CuccaroStreamedSquareWideLayout.wires,CuccaroStreamedSquareLayout.wires,h])
  have workZero : ∀q∈L.core.work,b0 q=false := (regValue_zero _ _).mp clean.work
  have padZero : ∀q∈L.foldPad,b0 q=false := (regValue_zero _ _).mp clean.pad
  have hz : ∀q∈accZ L,b0 q=false := by
    intro q hq
    rcases accZ_mem L q hq with h|h
    · exact padZero q h
    · exact workZero q (List.mem_of_mem_drop h)
  have hb : ∀q∈accBank L,b0 q=false := fun q hq => padZero q (List.mem_of_mem_take hq)
  have prodNotOut (q : Wire) (hq : q∈L.core.product) : q∉L.core.out :=
    fun ho => List.disjoint_left.mp prodOut hq ho
  have agree0 : ∀q∈L.core.product,b0 q=base q := fun q hq => hf.2 q (prodNotOut q hq)
  let A := payload L base
  have hA : A<2^163 := payload_lt L hw base
  have hAmod:A%16=0:=payload_mod16 L base
  have hAK : A≤cFlipK := by
    unfold cFlipK C163Low4Facts.Klow
    norm_num at hA hAmod ⊢
    omega
  let A' := if base g then cFlipK-A else A
  have hA' : A'<2^163 := by
    simp only [A']; split
    · unfold cFlipK C163Low4Facts.Klow; omega
    · exact hA
  have hAmod':A'%16=0:=by
    dsimp only [A']
    split
    · exact C163Low4Facts.sub_mod16 A hAmod
    · exact hAmod
  have accZero : regValue (accReg L) b0=0 :=
    (regValue_zero _ _).mpr (fun q hq => workZero q (accReg_work L q hq))
  have hhi : regValue (hiReg L) b0=regValue (hiReg L) base :=
    regValue_congr _ _ _ (fun q hq => agree0 q (hiReg_product L q hq))
  have hA0 : payload L b0=payload L base := payload_congr L b0 base agree0
  have hbuild : Triple (SquareFrame (accReg L) b0 0) (wBuild L) (SquareFrame (accReg L) b0 A) := by
    have h:=buildFull_triple L hw hn b0 hz hb clean.cin
    rw [hA0] at h
    exact h
  let mb := measurementCount (wBuild L)
  let m1 := m.drop mb
  let mc := measurementCount (maskedConstant g (accReg L) cFlipK)
  let m2 := m1.drop mc
  let mk := measurementCount (qprogTq L.measuredCore SquareReduction.p)
  let m3 := m2.drop mk
  let u := run (wBuild L) (m.take mb) s
  have eu := hbuild s (m.take mb) ⟨accZero,fun _ _ => rfl⟩
  change u.phase=s.phase ∧ SquareFrame (accReg L) b0 A u.basis at eu
  have gU : u.basis g=base g := (eu.2.2 g gAcc).trans (hf.2 g gOut)
  let u1 := run (maskedConstant g (accReg L) cFlipK) (m1.take mc) u
  have fl := flip_run L hw hn g gAcc u (m1.take mc) (by rw [eu.2.1];exact hAmod)
  change u1.phase=u.phase ∧ (∀q,q∉accReg L → u1.basis q=u.basis q) ∧
    regValue (accReg L) u1.basis=(if u.basis g then cFlipK-regValue (accReg L) u.basis
      else regValue (accReg L) u.basis) at fl
  rw [gU,eu.2.1] at fl
  have accU1 : regValue (accReg L) u1.basis=A' := fl.2.2
  have keepU (q : Wire) (hq : q∈L.foldPad++[L.core.productHigh,L.core.outHigh,L.core.workHigh,L.core.cin,
      L.core.normFlag,L.core.modFlag]++L.core.out++L.core.product++L.core.work.drop 163) : u1.basis q=b0 q :=
    (fl.2.1 q (accReg_away L hn q hq)).trans (eu.2.2 q (accReg_away L hn q hq))
  have workU : regValue L.core.work u1.basis=A' := by
    have sp := regValue_append (L.core.work.take 163) (L.core.work.drop 163) u1.basis
    rw [List.take_append_drop] at sp
    have hi : regValue (L.core.work.drop 163) u1.basis=0 :=
      (regValue_zero _ _).mpr (fun q hq => (keepU q (by simp [hq])).trans (workZero q (List.mem_of_mem_drop hq)))
    rw [sp,hi]
    simpa [accReg,acc] using accU1
  have outU : regValue L.core.out u1.basis=O :=
    (regValue_congr _ _ _ (fun q hq => keepU q (by simp [hq]))).trans hf.1
  have coreNd : L.measuredCore.wires.Nodup :=
    (List.nodup_cons.mp (by simpa using L.measuredFold_interfaces hn [] (by simp))).2
  have hp : SquareReduction.p+SquareReduction.c=2^256 := by
    norm_num [SquareReduction.p,SquareReduction.B,SquareReduction.c]
  have hAp : A'<SquareReduction.p := lt_of_lt_of_le hA' (by norm_num [SquareReduction.p,SquareReduction.B,SquareReduction.c])
  have carryU : ∀q∈L.measuredCore.carry,u1.basis q=false := by
    intro q hq
    simp only [measuredCore,foldCarry,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with hq|rfl|rfl
    · exact (keepU q (by simp [hq])).trans (padZero q hq)
    · exact (keepU _ (by simp)).trans clean.productHigh
    · exact (keepU _ (by simp)).trans clean.workHigh
  have ek := QCore.qprog_correctTq L.measuredCore 256 SquareReduction.c SquareReduction.p (L.measuredCore_widths hw)
    coreNd (by decide) hp (by norm_num [SquareReduction.c]) A' O hAp hO u1 (m2.take mk)
    workU outU ((keepU _ (by simp [measuredCore])).trans clean.outHigh)
    ((keepU _ (by simp [measuredCore])).trans clean.modFlag)
    carryU ((keepU _ (by simp [measuredCore])).trans clean.cin)
  let v := run (qprogTq L.measuredCore SquareReduction.p) (m2.take mk) u1
  change v.phase=u1.phase ∧ regValue L.core.out v.basis=(A'+(SquareReduction.p-1-O))%SquareReduction.p ∧
    ∀q,q∉L.core.out → v.basis q=u1.basis q at ek
  have accOut (q : Wire) (hq : q∈accReg L) : q∉L.core.out := auxAway q (by simp [accReg_work L q hq])
  have gV : v.basis g=base g := (ek.2.2 g gOut).trans ((fl.2.1 g gAcc).trans gU)
  have accV : regValue (accReg L) v.basis=A' :=
    (regValue_congr _ _ _ (fun q hq => ek.2.2 q (accOut q hq))).trans accU1
  let v1 := run (maskedConstant g (accReg L) cFlipK) (m3.take mc) v
  have fl2 := flip_run L hw hn g gAcc v (m3.take mc) (by rw [accV];exact hAmod')
  change v1.phase=v.phase ∧ (∀q,q∉accReg L → v1.basis q=v.basis q) ∧
    regValue (accReg L) v1.basis=(if v.basis g then cFlipK-regValue (accReg L) v.basis
      else regValue (accReg L) v.basis) at fl2
  rw [gV,accV] at fl2
  have back : (if base g then cFlipK-A' else A')=A := by
    simp only [A']
    cases base g
    · simp
    · simp only [if_true]; omega
  rw [back] at fl2
  let base2 : BasisState := fun q => if q∈L.core.out then v1.basis q else b0 q
  have b2off (q : Wire) (hq : q∉L.core.out) : base2 q=b0 q := by simp [base2,hq]
  have frame2 : SquareFrame (accReg L) base2 A v1.basis := by
    refine ⟨fl2.2.2,?_⟩
    intro q hq
    by_cases ho : q∈L.core.out
    · simp [base2,ho]
    · rw [b2off q ho,fl2.2.1 q hq,ek.2.2 q ho,fl.2.1 q hq]; exact eu.2.2 q hq
  have hz2 : ∀q∈accZ L,base2 q=false := by
    intro q hq
    have hp:q∈L.foldPad:=List.mem_of_mem_drop (List.mem_of_mem_take hq)
    have ho:q∉L.core.out:=auxAway q (by simp [hp])
    rw [b2off q ho]
    exact hz q hq
  have hb2 : ∀q∈accBank L,base2 q=false := by
    intro q hq
    have ho : q∉L.core.out := auxAway q (by simp [List.mem_of_mem_take hq])
    rw [b2off q ho]; exact hb q hq
  have hi2 : base2 L.core.cin=false := by
    rw [b2off _ (auxAway _ (by simp))]; exact clean.cin
  have hhi2 : regValue (hiReg L) base2=regValue (hiReg L) base :=
    regValue_congr _ _ _ (fun q hq => (b2off q (prodNotOut q (hiReg_product L q hq))).trans
      (agree0 q (hiReg_product L q hq)))
  have offAcc (q : Wire) (hq:q∈hiReg L ∨ q∈L.foldPad ∨ q∈L.core.work.drop 163 ∨
      q∈[L.core.productHigh,L.core.outHigh,L.core.workHigh,L.core.cin,L.core.normFlag,L.core.modFlag]) : q∉accReg L := by
    apply (other_away L hn q ?_).2
    tauto
  have source:regValue (hiReg L) v1.basis=regValue (hiReg L) base :=
    (regValue_congr _ _ _ (fun q hq=>frame2.2 q (offAcc q (Or.inl hq)))).trans hhi2
  have zv:∀q∈accZ L,v1.basis q=false := by
    intro q hq
    have na:q∉accReg L := by
      rcases accZ_mem L q hq with h|h
      · exact offAcc q (Or.inr (Or.inl h))
      · apply offAcc q
        have hd:(L.core.work.drop 163).drop 33=L.core.work.drop 196 := by simp [List.drop_drop]
        rw [←hd] at h
        exact Or.inr (Or.inr (Or.inl (List.mem_of_mem_drop h)))
    exact (frame2.2 q na).trans (hz2 q hq)
  have bv:∀q∈accBank L,v1.basis q=false := by
    intro q hq
    exact (frame2.2 q (offAcc q (Or.inr (Or.inl (List.mem_of_mem_take hq))))).trans (hb2 q hq)
  have iv:v1.basis L.core.cin=false :=
    (frame2.2 _ (offAcc _ (by simp))).trans hi2
  have midEq:middleState (wBuild L) (aMiddle L g) s m=v1 := by
    simp only [middleState,aMiddle,run_append,measurementCount_append,
      (maskedConstant_counts _ _ _).2,Nat.zero_add,Nat.add_zero,List.take_zero,List.drop_zero,List.drop_drop]
    dsimp only [v1,v,u1,u,m3,m2,m1,mc,mb,mk]
    simp only [(maskedConstant_counts _ _ _).2,List.take_zero,List.drop_zero,Nat.add_zero,List.take_take,Nat.min_self,List.drop_take,Nat.sub_self]
  let post := m.drop (measurementCount (wBuild L)+measurementCount (aMiddle L g))
  have hPayload2:payload L base2=payload L base:=
    payload_congr L base2 base (fun q hq=>(b2off q (prodNotOut q hq)).trans (agree0 q hq))
  have pre2 : SquareFrame (accReg L) base2 (payload L base2) v1.basis := by
    simpa only [hPayload2] using frame2
  have inv := clearFull_triple L hw hn base2 hz2 hb2 hi2 v1 post pre2
  have valuev1 : regValue L.core.out v1.basis=(A'+(SquareReduction.p-1-O))%SquareReduction.p :=
    (regValue_congr _ _ _ (fun q hq => fl2.2.1 q (fun ha => accOut q ha hq))).trans ek.2.1
  have firstTwo : run (wBuild L++aMiddle L g) m s=middleState (wBuild L) (aMiddle L g) s m := by
    simp only [middleState,run_take]
    exact run_cat _ _ _ _
  have loop : run ((wBuild L++aMiddle L g)++wUnbuild L) m s=
    run (wUnbuild L) post (middleState (wBuild L) (aMiddle L g) s m) := by
    rw [run_cat (wBuild L++aMiddle L g) (wUnbuild L) m s,measurementCount_append,firstTwo]
  rw [loop,midEq]
  refine ⟨inv.1.trans (fl2.1.trans (ek.1.trans (fl.1.trans eu.1))),?_,?_⟩
  · have agreeOut : ∀q∈L.core.out,(run (wUnbuild L) post v1).basis q=v1.basis q := by
      intro q hq
      exact (inv.2.2 q (fun ha => accOut q ha hq)).trans (by simp [base2,hq])
    exact (regValue_congr _ _ _ agreeOut).trans valuev1
  · intro q hq
    by_cases ha:q∈accReg L
    · have outZero := (regValue_zero _ _).mp inv.2.1 q ha
      have oldZero := (regValue_zero _ _).mp hc.work q (accReg_work L q ha)
      exact outZero.trans oldZero.symm
    · exact (inv.2.2 q ha).trans ((b2off q hq).trans (hf.2 q hq))


end ECDSAAdd.Entrant.C163Low4Fold

end

-- C163Low4 component Low4Good
section
namespace ECDSAAdd.Entrant.C163Low4Fold
open Arithmetic Arithmetic.CuccaroStreamedSquareWideLayout InverseCarryDevelop ZeroSetDevelop ZeroReadDevelop C163Fold
set_option autoImplicit false

set_option maxRecDepth 100000
set_option maxHeartbeats 50000000
set_option linter.unusedSimpArgs false
attribute [local irreducible] ECDSAAdd.wires

theorem middle_eq_run (F M:Program) (s:State) (m:List Bool) :
 middleState F M s m=run (F++M) m s := by
 simp only [middleState,run_take]
 exact (run_cat F M m s).symm

theorem middle_split (F I M O:Program) (s:State) (m:List Bool) :
 middleState F (I++(M++O)) s m=
 run O (m.drop (measurementCount (F++I)+measurementCount M)) (middleState (F++I) M s m) := by
 rw [middle_eq_run]
 have shape:F++(I++(M++O))=((F++I)++M)++O:=by simp only [List.append_assoc]
 rw [shape,run_cat,measurementCount_append,←middle_eq_run]

def fullMiddle (L:CuccaroStreamedSquareWideLayout) (g:Wire) : Program :=
 topIn L++(aMiddle L g++topOut L)

theorem middle_good (L:CuccaroStreamedSquareWideLayout) (hw:L.Widths) (hn:L.wires.Nodup)
 (g:Wire) (hg:g∉L.wires) (base:BasisState) (hc:L.PairClean base) (O:Nat) (hO:O<SquareReduction.p)
 (s:State) (m:List Bool) (hf:SquareFrame L.core.out base O s.basis) :
 WReady (acc L) (pad L) (bank L) L.core.cin (src L) (regValue (src L) s.basis)
  (middleState (build L) (fullMiddle L g) s m) := by
 let u:=middleState (buildFull L) (aMiddle L g) s m
 have good:=a_middle_good L hw hn g hg base hc O hO s m hf
 have product (q:Wire) (hq:q∈L.core.product) : u.basis q=s.basis q :=
  good.2.2.2.2.2 q (accReg_away L hn q (by simp [hq]))
   (fun ho=>List.disjoint_left.mp (L.product_out_disjoint hn) hq ho)
 have payloadU:payload L u.basis=payload L s.basis:=payload_congr L u.basis s.basis product
 have pre:SquareFrame (acc L) u.basis (payload L u.basis) u.basis :=
  ⟨good.1.trans payloadU.symm,fun _ _=>rfl⟩
 let tape:=m.drop (measurementCount (buildFull L)+measurementCount (aMiddle L g))
 let v:=run (topOut L) tape u
 have result:=topOut_triple L hw hn u.basis good.2.2.1 good.2.2.2.1 good.2.2.2.2.1 u tape pre
 have state:middleState (build L) (fullMiddle L g) s m=v := by
  exact middle_split (build L) (topIn L) (aMiddle L g) (topOut L) s m
 have off (q:Wire) (hq:q∈src L++pad L++bank L ∨ q=L.core.cin) : q∉acc L := by
  have hnd:=List.nodup_iff_count_le_one.mp
   (domain_nodup L hn (src L) (List.drop_sublist 128 L.core.product)) q
  intro bad
  have a:=List.count_pos_iff.mpr bad
  rcases hq with hq|rfl
  · have b:=List.count_pos_iff.mpr hq
    simp only [domain,List.count_cons,List.count_append] at hnd b
    split at hnd <;> omega
  · simp only [domain,List.count_cons,List.count_append,beq_self_eq_true,if_true] at hnd
    omega
 rw [state]
 refine ⟨?_,?_,?_,?_,?_⟩
 · exact result.2.1.trans (congrArg (fun H:Nat=>4294968272*H) good.2.1)
 · exact (regValue_congr _ _ _ (fun q hq=>result.2.2 q (off q (Or.inl (by simp [hq]))))).trans good.2.1
 · intro q hq
   exact (result.2.2 q (off q (Or.inl (by simp [hq])))).trans (good.2.2.1 q hq)
 · intro q hq
   exact (result.2.2 q (off q (Or.inl (by simp [hq])))).trans (good.2.2.2.1 q hq)
 · exact (result.2.2 _ (off _ (Or.inr rfl))).trans good.2.2.2.2.1

theorem middle_ghosts_zero (L:CuccaroStreamedSquareWideLayout) (hw:L.Widths) (hn:L.wires.Nodup)
 (g:Wire) (hg:g∉L.wires) (base:BasisState) (hc:L.PairClean base) (O:Nat) (hO:O<SquareReduction.p)
 (s:State) (m:List Bool) (hf:SquareFrame L.core.out base O s.basis) :
 ∀q∈C163Low4Ghost.ghosts L,
  (middleState (build L) (fullMiddle L g) s m).basis q=false:=by

 let u:=middleState (buildFull L) (aMiddle L g) s m
 have good:=a_middle_good L hw hn g hg base hc O hO s m hf
 have product (q:Wire) (hq:q∈L.core.product) : u.basis q=s.basis q :=
  good.2.2.2.2.2 q (accReg_away L hn q (by simp [hq]))
   (fun ho=>List.disjoint_left.mp (L.product_out_disjoint hn) hq ho)
 have payloadU:payload L u.basis=payload L s.basis:=payload_congr L u.basis s.basis product
 have pre:SquareFrame (acc L) u.basis (payload L u.basis) u.basis :=
  ⟨good.1.trans payloadU.symm,fun _ _=>rfl⟩
 let tape:=m.drop (measurementCount (buildFull L)+measurementCount (aMiddle L g))
 let v:=run (topOut L) tape u
 have result:=topOut_triple L hw hn u.basis good.2.2.1 good.2.2.2.1 good.2.2.2.2.1 u tape pre
 have state:middleState (build L) (fullMiddle L g) s m=v := by
  exact middle_split (build L) (topIn L) (aMiddle L g) (topOut L) s m
 rw [state]
 intro q hq
 have na:q∉acc L:=fun bad=>C163Low4Ghost.ghosts_work_free L hn q hq (C163Fold.acc_work L q bad)
 have no:=C163Low4Ghost.ghosts_out_free L hn q hq
 have clean:=L.squareFrame_clean hn base s.basis O hf hc
 have zero:=C163Low4Ghost.ghosts_clean L s.basis clean q hq
 exact (result.2.2 q na).trans ((good.2.2.2.2.2 q na no).trans zero)

theorem ghost_middle_good (L:CuccaroStreamedSquareWideLayout) (hw:L.Widths) (hn:L.wires.Nodup)
 (g:Wire) (hg:g∉L.wires) (base:BasisState) (hc:L.PairClean base) (O:Nat) (hO:O<SquareReduction.p)
 (s:State) (m:List Bool) (hf:SquareFrame L.core.out base O s.basis) :
 WReady (C163Low4Ghost.ghostAcc L) (pad L) (bank L) L.core.cin (src L) (regValue (src L) s.basis)
  (middleState (build L) (fullMiddle L g) s m):=by
 let u:=middleState (build L) (fullMiddle L g) s m
 have h:=middle_good L hw hn g hg base hc O hO s m hf
 have gz:=middle_ghosts_zero L hw hn g hg base hc O hO s m hf
 have val:regValue (C163Low4Ghost.reg L) u.basis=16*(268435517*regValue (src L) s.basis):=by
  change regValue (acc L) u.basis=_
  rw [h.1]
  omega
 have eq:=C163Low4Ghost.ghostAcc_value L hw u.basis (268435517*regValue (src L) s.basis) val gz
 exact ⟨eq.trans h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2⟩


end ECDSAAdd.Entrant.C163Low4Fold

end

-- C163Low4 component Low4Ready
section
namespace ECDSAAdd.Entrant.C163Low4Middle
open Arithmetic Arithmetic.CuccaroStreamedSquareWideLayout InverseCarryDevelop ThirdSavedCarryDevelop ZeroSetDevelop
set_option autoImplicit false

set_option maxRecDepth 100000
set_option maxHeartbeats 50000000
set_option linter.unusedSimpArgs false
attribute [local irreducible] ECDSAAdd.wires ECDSAAdd.run specialChecked bankChecked List.toFinset
abbrev ga:=C163Low4Ghost.ghostAcc L
abbrev domain:=L.core.cin::(src++ga++pad++bank)
abbrev hw:=C163Middle.hw
abbrev hn:=C163Middle.hn

theorem lengths:ga.length=163 ∧ pad.length=33 ∧ bank.length=160 ∧ src.length=130:=
 ⟨C163Low4Ghost.ghostAcc_length L hw,(C163Fold.lengths L hw).2⟩

theorem fits:∀f∈earlyHTerms src,Acc.Fits ga pad bank L.core.cin 163 f:=by
 intro f hf
 have nd:domain.Nodup:=C163Low4Domains.small_domain_nodup L hn
 have len:=lengths
 simp only [earlyHTerms,List.mem_cons,List.not_mem_nil,or_false] at hf
 rcases hf with rfl|rfl|rfl|rfl
 all_goals exact {len:=by simp [Acc.earlyTerm,len.2.2.2],zpad:=by simp [Acc.earlyTerm,len.2.1,len.2.2.2],bankLen:=by simp [Acc.earlyTerm,len.2.2.1],nd:=by simpa only [Acc.earlyTerm] using nd}

theorem geometry:g∉L.wires ∧ hs.length=96 ∧ hs.Nodup ∧
 (∀u∈hs,u∉domain) ∧ (∀u∈hs,u≠q ∧ u≠r ∧ u≠p) ∧
 q∉domain ∧ r∉domain ∧ p∉domain ∧ r≠q ∧ p≠q ∧ p≠r:=by decide

theorem subset_transport(P PP Q QQ:Program)(hp:P=PP)(hq:Q=QQ)(h:wires P⊆wires Q):wires PP⊆wires QQ:=by
 cases hp
 cases hq
 exact h

theorem trim_support(P:Program):wires (C163Low4Facts.trimMasks P)⊆wires P:=
 Skip4.wires_mono_of_mem _ _ (fun _ h=>(List.mem_filter.mp h).1)

theorem middle_subset:wires middle⊆wires C163Middle.middle:=by
 have filtered:wires C163Low4Facts.pLow⊆wires ParkAData.p0:=
  trim_support ParkAData.p0
 have core:wires (C163Low4Facts.middleLow L g)⊆wires (InverseCarryDevelop.aMiddle L g):=
  subset_transport _ _ _ _ C163Low4Facts.input_eq ParkAStagedProof.input_eq filtered
 simp only [middle,C163Middle.middle,wires_append]
 exact Finset.union_subset_union (Finset.Subset.refl _) (Finset.union_subset_union core (Finset.Subset.refl _))

theorem original_p_free:p∉wires middle:=fun h=>C163Middle.original_p_free (middle_subset h)
theorem special_p_free:p∉wires specialChecked.out:=
 fun h=>original_p_free ((special_cert.support [q,r] middle specialChecked.out).1 h)

theorem off_base(u:Wire)(fresh:u∉domain):
 u∉wires (C163NarrowAcc.build8 ga pad bank L.core.cin src) ∧
 u∉wires (C163SourceAdd.unbuild ga pad bank L.core.cin src):=
 C163Carry.wloop_original_off ga pad bank L.core.cin src u lengths.1 lengths.2.2.2 fits fresh

theorem fixed_middle:middle=C163Low4Fold.fullMiddle L g:=by
 have core(K:CuccaroStreamedSquareWideLayout)(c:Wire):
  C163Low4Facts.middleLow K c=C163Low4Fold.aMiddle K c:=rfl
 exact congrArg (fun P:Program=>C163Middle.topIn++(P++C163Middle.topOut)) (core L g)

theorem special_middle_state(s:State)(m:List Bool)(hq:s.basis q=false)(hr:s.basis r=false):
 middleState (C163Fold.build L) specialChecked.out s m=middleState (C163Fold.build L) middle s m:=by
 rcases C163Middle.geometry with ⟨_,_,_,_,_,fq,fr,_,_,_,_⟩
 have qf:=(C163Middle.off_base q fq).1
 have rf:=(C163Middle.off_base r fr).1
 exact SRewrites.middle_eq [q,r] middle specialChecked.out special_cert (C163Fold.build L) s m
  (fun u hu => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with h | h <;> (rw [h]; assumption))
  (fun u hu => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with h | h <;> (rw [h]; assumption))

theorem build_eq:C163NarrowAcc.build8 ga pad bank L.core.cin src=C163Fold.build L:=
 C163Low4Structural.build_eq L pad bank src L.core.cin

theorem good(base:BasisState)(hc:L.PairClean base)(O:Nat)(hO:O<SquareReduction.p)
 (s:State)(m:List Bool)(hf:SquareFrame L.core.out base O s.basis):
 WReady ga pad bank L.core.cin src (regValue src s.basis)
  (middleState (C163NarrowAcc.build8 ga pad bank L.core.cin src) specialChecked.out s m):=by
 have clean:=L.squareFrame_clean hn base s.basis O hf hc
 have qz:s.basis q=false:=(regValue_zero _ _).mp clean.work q (by decide)
 have rz:s.basis r=false:=(regValue_zero _ _).mp clean.work r (by decide)
 rw [build_eq,special_middle_state s m qz rz,fixed_middle]
 exact C163Low4Fold.ghost_middle_good L hw hn g geometry.1 base hc O hO s m hf

end ECDSAAdd.Entrant.C163Low4Middle

end

-- C163Low4 component Low4Loop
section
namespace ECDSAAdd.Entrant.C163Low4Middle
open Arithmetic Arithmetic.CuccaroStreamedSquareWideLayout InverseCarryDevelop
 ThirdSavedCarryDevelop ZeroSetDevelop ZeroReadDevelop
set_option autoImplicit false

set_option maxRecDepth 100000
set_option maxHeartbeats 50000000
set_option linter.unusedSimpArgs false
attribute [local irreducible] specialChecked bankChecked ECDSAAdd.run ECDSAAdd.wires
def loop : Program :=
 C163Carry.buildMany 96 ga pad bank L.core.cin src hs q r p++bankChecked.out++
 C163Carry.unbuildMany 96 ga pad bank L.core.cin src hs q r p

theorem eq_plain (base:BasisState) (hc:L.PairClean base) (hp:base p=false) (hd:base d=false)
 (O:Nat) (hO:O<SquareReduction.p) (s:State) (m:List Bool) (hf:SquareFrame L.core.out base O s.basis) :
 run loop m s=run (C163NarrowAcc.build8 ga pad bank L.core.cin src++specialChecked.out++C163SourceAdd.unbuild ga pad bank L.core.cin src) m s := by
 rcases geometry with ⟨hg,hlen,hnd,hfresh,hne,fq,fr,fp,rq,pq,pr⟩
 have len:=lengths
 have fit:=fits
 have clean:=L.squareFrame_clean hn base s.basis O hf hc
 have hz:∀u∈pad,s.basis u=false:=fun u hu=>
  (regValue_zero _ _).mp clean.pad u (List.mem_of_mem_drop (List.mem_of_mem_take hu))
 have hb:∀u∈bank,s.basis u=false:=fun u hu=>
  (regValue_zero _ _).mp clean.pad u (List.mem_of_mem_take hu)
 have ha:regValue ga s.basis=0:=C163Low4Ghost.ghostAcc_zero L s.basis clean
 have qz:s.basis q=false:=(regValue_zero _ _).mp clean.work q (by decide)
 have rz:s.basis r=false:=(regValue_zero _ _).mp clean.work r (by decide)
 have pz:s.basis p=false:=(hf.2 p (by decide)).trans hp
 have dz:s.basis d=false:=(hf.2 d (by decide)).trans hd
 have zeroU:∀u∈hs,s.basis u=false:=by
  intro u hu
  rcases List.mem_append.mp hu with hu|hu
  · rcases List.mem_append.mp hu with hu|hu
    · exact (regValue_zero _ _).mp clean.work u (List.mem_of_mem_drop hu)
    · have e:u=d:=by simpa only [List.mem_singleton] using hu
      subst u
      exact dz
  · exact (regValue_zero _ _).mp clean.work u (List.mem_of_mem_take hu)
 have offq:=off_base q fq
 have offr:=off_base r fr
 have offp:=off_base p fp
 have zlen:5≤pad.length:=by have pl:pad.length=33:=len.2.1;omega
 have blen:134≤bank.length:=by have bl:bank.length=160:=len.2.2.1;omega
 have bc:=C163Carry.buildCached_support ga pad bank L.core.cin src q len.1 len.2.2.2 zlen blen
 have uc:=C163Carry.unbuildConsumed_support ga pad bank L.core.cin src q len.1 len.2.2.2 blen
 have bd:=C163Carry.buildDual_support ga pad bank L.core.cin src q r len.1 len.2.2.2 zlen blen
 have ud:=C163Carry.unbuildDual_support ga pad bank L.core.cin src q r len.1 len.2.2.2 blen
 have offpd:p∉wires (C163Carry.buildDual ga pad bank L.core.cin src q r) ∧
  p∉wires (C163Carry.unbuildDual ga pad bank L.core.cin src q r):=by
  constructor
  · intro h
    exact (Finset.mem_insert.mp (bd h)).elim pr (fun h=>(Finset.mem_insert.mp (bc h)).elim pq offp.1)
  · intro h
    exact (Finset.mem_insert.mp (ud h)).elim pr (fun h=>(Finset.mem_insert.mp (uc h)).elim pq offp.2)
 have offU (u:Wire) (hu:u∈hs):=C163Carry.fresh_off_triple ga pad bank L.core.cin src q r p u
  len.1 len.2.2.2 fit (hfresh u hu) (hne u hu).1 (hne u hu).2.1 (hne u hu).2.2
 have ready:=good base hc O hO s m hf
 have many:=C163Carry.compiled_wloop_many_eq_set 96 ga pad bank L.core.cin src hs q r p specialChecked.out bankChecked.out
  len.1 len.2.2.2 fit s m hz hb clean.cin ha qz rz pz fq fr rq fp pq pr
  offq.1 special_free.1 offq.2 offr.1 special_free.2 offr.2 offpd.1 special_p_free offpd.2
  (by decide) hnd hlen zeroU hfresh hne (fun u hu=>(offU u hu).1) (fun u hu=>(offU u hu).2) bank_cert ready
 have plain:=C163Carry.triple_plain_eq ga pad bank L.core.cin src q r p specialChecked.out
  len.1 len.2.2.2 fit s m hz hb clean.cin ha qz rz pz fq fr rq fp pq pr
  offq.1 special_free.1 offq.2 offr.1 special_free.2 offr.2 offpd.1 special_p_free offpd.2 ready
 exact many.trans plain

theorem reference_eq (base:BasisState) (hc:L.PairClean base) (hp:base p=false) (hd:base d=false)
 (O:Nat) (hO:O<SquareReduction.p) (s:State) (m:List Bool) (hf:SquareFrame L.core.out base O s.basis) :
 run loop m s=run ((C163Fold.buildFull L++C163Low4Fold.aMiddle L g)++C163Fold.clearFull L) m s := by
 rcases C163Middle.geometry with ⟨_,_,_,_,_,fq,fr,_,_,_,_⟩
 have clean:=L.squareFrame_clean hn base s.basis O hf hc
 have qz:s.basis q=false:=(regValue_zero _ _).mp clean.work q (by decide)
 have rz:s.basis r=false:=(regValue_zero _ _).mp clean.work r (by decide)
 have changed:=special_cert.surround_eq [q,r] middle specialChecked.out (C163Fold.build L) (C163Fold.clear L) s m
  (by intro u hu;simp only [List.mem_cons,List.not_mem_nil,or_false] at hu;rcases hu with rfl|rfl;exact qz;exact rz)
  (by intro u hu;simp only [List.mem_cons,List.not_mem_nil,or_false] at hu;rcases hu with rfl|rfl;exact (C163Middle.off_base q fq).1;exact (C163Middle.off_base r fr).1)
 have shape:C163Fold.build L++middle++C163Fold.clear L=
  ((C163Fold.buildFull L++C163Low4Fold.aMiddle L g)++C163Fold.clearFull L):=by
  have e:=congrArg (fun P:Program=>C163Fold.build L++P++C163Fold.clear L) fixed_middle
  exact e.trans (by simp only [C163Low4Fold.fullMiddle,C163Fold.buildFull,C163Fold.clearFull,List.append_assoc])
 have simple:=eq_plain base hc hp hd O hO s m hf
 have clearEq:C163SourceAdd.unbuild ga pad bank L.core.cin src=C163Fold.clear L:=
  C163Low4Structural.unbuild_eq L pad bank src L.core.cin
 have sameProgram:C163NarrowAcc.build8 ga pad bank L.core.cin src++specialChecked.out++C163SourceAdd.unbuild ga pad bank L.core.cin src=
  C163Fold.build L++specialChecked.out++C163Fold.clear L:=
  congrArg₂ (fun F G:Program=>F++specialChecked.out++G) build_eq clearEq
 exact simple.trans ((congrArg (fun P:Program=>run P m s) sameProgram).trans
  (changed.trans (congrArg (fun P:Program=>run P m s) shape)))

theorem frame (base:BasisState) (hc:L.PairClean base) (hp:base p=false) (hd:base d=false)
 (O:Nat) (hO:O<SquareReduction.p) :
 Triple (SquareFrame L.core.out base O) loop
  (SquareFrame L.core.out base
   (((if base g then C163Low4Facts.Klow-C163Fold.payload L base else C163Fold.payload L base)+
    (SquareReduction.p-1-O))%SquareReduction.p)) := by
 intro s m hf
 rw [reference_eq base hc hp hd O hO s m hf]
 exact C163Low4Fold.plain_frame L hw hn g geometry.1 base hc O hO s m hf

end ECDSAAdd.Entrant.C163Low4Middle

end

-- C163Low4 component Low4BodyGeneric
section
namespace ECDSAAdd.Entrant.C163Low4Body
open Arithmetic Arithmetic.CuccaroStreamedSquareWideLayout OwnDiagAll12Square
 InverseCarryDevelop ThirdSavedCarryDevelop
set_option autoImplicit false

set_option maxRecDepth 100000
set_option maxHeartbeats 50000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
attribute [local irreducible] ECDSAAdd.run ECDSAAdd.wires

def resCFK(k:Nat)(g:Bool)(P O:Nat):Nat:=
 ofCast false (measuredOrientationCast false O+(-(P:ZMod SquareReduction.p)*2^128)+
  ((if g then k else 0:Nat):ZMod SquareReduction.p))
def bodyProgram(L:CuccaroStreamedSquareWideLayout)(F:Program):Program:=mixFoldsQTq L false [.inl (negRot L)]++F

theorem body_output (L : CuccaroStreamedSquareWideLayout) (hw : L.Widths)
    (control : Wire) (hn : (control::L.wires).Nodup)
    (loan:Wire) (newFold:Program) (mask:Nat)
    (cap:∀(base:BasisState)(M:Nat),regValue L.core.product base=M^2 → Acc.accVal base 0 (accCItem L).spec≤mask)
    (foldFrame:∀(base:BasisState),AccView L base (accCItem L) → L.PairClean base →
      ∀(M:Nat),regValue L.core.product base=M^2 → base loan=false →
      ∀(O:Nat),O<SquareReduction.p →
      Triple (SquareFrame L.core.out base O) newFold
        (SquareFrame L.core.out base
         (((if base control then mask-Acc.accVal base 0 (accCItem L).spec else Acc.accVal base 0 (accCItem L).spec)+
           (SquareReduction.p-1-O))%SquareReduction.p))) (M O : Nat) (hO : O<SquareReduction.p)
    (t : State) (m : List Bool) (pv : regValue L.core.product t.basis=M^2)
    (hM : t.basis control=false → M=0)
    (clean : L.PairClean t.basis) (outO : regValue L.core.out t.basis=O) (hd:t.basis loan=false) :
    (run (bodyProgram L newFold) m t).phase=t.phase ∧
    regValue L.core.out (run (bodyProgram L newFold) m t).basis=resCFK mask (t.basis control) (M^2) O ∧
    ∀q,q∉L.core.out → (run (bodyProgram L newFold) m t).basis q=t.basis q := by
  have nd := (List.nodup_cons.mp hn).2
  have gW : control∉L.wires := (List.nodup_cons.mp hn).1
  have views := accC_views L hw t.basis M pv
  rw [accCMix_eq] at views
  have v1 : ∀i∈[(.inl (negRot L) : MixItem)],MixView L t.basis i := fun i hi => views i (by simp at hi ⊢; exact Or.inl hi)
  have va : AccView L t.basis (accCItem L) := views (.inr (accCItem L)) (by simp)
  let mm := measurementCount (mixFoldsQTq L false [.inl (negRot L)])
  let r1 := run (mixFoldsQTq L false [.inl (negRot L)]) (m.take mm) t
  have e1 := mixFoldsQ_frameTq L hw nd t.basis clean false O hO [.inl (negRot L)] v1 t (m.take mm) ⟨outO,fun _ _ => rfl⟩
  let O1 := mixValue t.basis false O [.inl (negRot L)]
  have hO1 : O1<SquareReduction.p := mixValue_lt _ _ _ _ hO
  have e2 := foldFrame t.basis va clean M pv hd O1 hO1 r1 (m.drop mm) e1.2
  rw [bodyProgram,run_append]
  refine ⟨e2.1.trans e1.1,?_,fun q hq => e2.2.2 q hq⟩
  rw [e2.2.1]
  have nR : (negRot L).negative=true := rfl
  have nC : (accCItem L).negative=true := rfl
  have cast1 := mixValue_cast t.basis false O [.inl (negRot L)] hO
  have sum := (accC_mixSum L hw t.basis).trans (L.measuredC_sum hw t.basis (M^2) pv)
  rw [accCMix_eq] at sum
  simp only [mixFinal,mixNeg,nR,nC,mixSignedSum,mixSignedPayload,mixPayload,↓reduceIte,add_zero] at cast1 sum
  simp only [measuredOrientationCast,↓reduceIte,Bool.false_eq_true] at cast1
  have hA : Acc.accVal t.basis 0 (accCItem L).spec<2^163 := Acc.accVal_lt _ 163 _ 0 (by norm_num) va.specValid
  set A := Acc.accVal t.basis 0 (accCItem L).spec with hAdef
  set O1 := mixValue t.basis false O [.inl (negRot L)] with hO1def
  have hO1 : O1<SquareReduction.p := mixValue_lt _ _ _ _ hO
  have hp1 : ((SquareReduction.p : Nat) : ZMod SquareReduction.p)=0 := ZMod.natCast_self _
  have e3 : ((SquareReduction.p-1-O1 : Nat) : ZMod SquareReduction.p)=-1-(O1 : ZMod SquareReduction.p) := by
    rw [Nat.cast_sub (by omega),Nat.cast_sub (by omega),Nat.cast_one,hp1]; ring
  have target : ((((if t.basis control then mask-A else A)+(SquareReduction.p-1-O1)) : Nat) : ZMod SquareReduction.p)=
      measuredOrientationCast false O+(-((M^2 : Nat) : ZMod SquareReduction.p)*2^128)+
        ((if t.basis control then mask else 0 : Nat) : ZMod SquareReduction.p) := by
    simp only [measuredOrientationCast,Bool.false_eq_true,↓reduceIte]
    cases hg : t.basis control
    · have m0 := hM hg
      have a0 : A=0 := by
        have pz : regValue L.core.product t.basis=0 := by rw [pv,m0]; rfl
        exact accC_zero L t.basis pz
      simp only [Bool.false_eq_true,↓reduceIte]
      rw [Nat.cast_add,e3,a0,Nat.cast_zero]
      rw [a0,Nat.cast_zero] at sum
      linear_combination cast1+sum
    · have hAK : A≤mask := cap t.basis M pv
      simp only [↓reduceIte]
      rw [Nat.cast_add,Nat.cast_sub hAK,e3]
      linear_combination cast1+sum
  unfold resCFK ofCast
  simp only [Bool.false_eq_true,↓reduceIte]
  rw [←target,ZMod.val_natCast]


end ECDSAAdd.Entrant.C163Low4Body

end

-- C163Low4 component Low4Body
section
namespace ECDSAAdd.Entrant.C163Low4Middle
open Arithmetic Arithmetic.CuccaroStreamedSquareWideLayout OwnDiagAll12Square ThirdSavedCarryDevelop
set_option autoImplicit false

set_option maxRecDepth 100000
set_option maxHeartbeats 50000000
set_option linter.unusedVariables false
attribute [local irreducible] ECDSAAdd.run ECDSAAdd.wires

def body:Program:=C163Low4Body.bodyProgram L loop

theorem cap(base:BasisState)(M:Nat)(pv:regValue L.core.product base=M^2):
 Acc.accVal base 0 (accCItem L).spec≤C163Low4Facts.Klow:=by
 rw [←C163Fold.payload_spec L base]
 change C163Fold.payload L base≤2^163-16
 have h:=C163Fold.payload_lt L hw base
 have z:=C163Low4Fold.payload_mod16 L base
 norm_num at h z ⊢
 omega

theorem fold_frame(base:BasisState)(hv:AccView L base (accCItem L))(hc:L.PairClean base)
 (M:Nat)(pv:regValue L.core.product base=M^2)(hd:base d=false)(O:Nat)(hO:O<SquareReduction.p):
 Triple (SquareFrame L.core.out base O) loop
  (SquareFrame L.core.out base
   (((if base g then C163Low4Facts.Klow-Acc.accVal base 0 (accCItem L).spec else Acc.accVal base 0 (accCItem L).spec)+
    (SquareReduction.p-1-O))%SquareReduction.p)):=by
 intro s m hf
 have f:=frame base hc (spare_zero L hw base M pv) hd O hO s m hf
 have e:=congrArg (fun A:Nat=>((if base g then C163Low4Facts.Klow-A else A)+(SquareReduction.p-1-O))%SquareReduction.p)
  (C163Fold.payload_spec L base)
 exact ⟨f.1,Eq.mp (congrArg (fun n:Nat=>SquareFrame L.core.out base n (run loop m s).basis) e) f.2⟩

theorem body_frame(base:BasisState)(M:Nat)(pv:regValue L.core.product base=M^2)
 (clean:L.PairClean base)(disabled:base g=false→M=0)(hd:base d=false)(O:Nat)(hO:O<SquareReduction.p):
 Triple (SquareFrame L.core.out base O) body
  (SquareFrame L.core.out base (C163Low4Body.resCFK C163Low4Facts.Klow (base g) (M^2) O)):=by
 intro s m hf
 have away(q:Wire)(hq:q∈L.core.product):q∉L.core.out:=
  fun ho=>List.disjoint_left.mp (L.product_out_disjoint hn) hq ho
 have prod:regValue L.core.product s.basis=M^2:=
  (regValue_congr _ _ _ (fun q hq=>hf.2 q (away q hq))).trans pv
 have cs:=L.squareFrame_clean hn base s.basis O hf clean
 have gs:s.basis g=base g:=hf.2 g (by decide)
 have ds:s.basis d=false:=(hf.2 d (by decide)).trans hd
 have dm:s.basis g=false→M=0:=by rw [gs];exact disabled
 have out:=C163Low4Body.body_output L hw g (List.nodup_cons.mpr ⟨geometry.1,hn⟩)
  d loop C163Low4Facts.Klow cap fold_frame M O hO s m prod dm cs hf.1 ds
 rw [gs] at out
 exact ⟨out.1,out.2.1,fun q hq=>(out.2.2 q hq).trans (hf.2 q hq)⟩

end ECDSAAdd.Entrant.C163Low4Middle

end

-- C163Low4 component Low4Counts
section
namespace ECDSAAdd.Entrant.C163Low4Middle
open Arithmetic Arithmetic.CuccaroStreamedSquareWideLayout InverseCarryDevelop
 ThirdSavedCarryDevelop ZeroSetDevelop ZeroReadDevelop
set_option autoImplicit false
set_option linter.unusedSimpArgs false

set_option maxRecDepth 100000
set_option maxHeartbeats 50000000
attribute [local irreducible] ECDSAAdd.toffoliCount ECDSAAdd.measurementCount Challenge.gateSlots specialChecked bankChecked

theorem middle_counts : toffoliCount middle=834 ∧ measurementCount middle=835 := by
 have len:=lengths
 have fit:=C163Fold.top_fits L hw hn
 have ti:=Acc.op_counts acc pad bank L.core.cin 163 false (posTop L) len.1 fit.toFitsLen
 have tu:=Acc.op_counts acc pad bank L.core.cin 163 true (posTop L) len.1 fit.toFitsLen
 have mask:=maskedConstant_counts g (C163Low4Facts.acc163 L) C163Low4Facts.Klow
 have mid:=QCore.qprog_countsTq L.measuredCore 256 SquareReduction.p (L.measuredCore_widths hw) (by decide)
 change toffoliCount (Acc.op acc pad bank L.core.cin 163 false (posTop L))=34 ∧
  measurementCount (Acc.op acc pad bank L.core.cin 163 false (posTop L))=34 at ti
 change toffoliCount (Acc.op acc pad bank L.core.cin 163 true (posTop L))=34 ∧
  measurementCount (Acc.op acc pad bank L.core.cin 163 true (posTop L))=34 at tu
 simp only [middle,C163Middle.topIn,C163Middle.topOut,C163Low4Facts.middleLow,toffoliCount_append,measurementCount_append,ti.1,ti.2,tu.1,tu.2,mask.1,mask.2,mid.1,mid.2]
 constructor <;> trivial

theorem loop_counts : toffoliCount loop≤1365 ∧ measurementCount loop=1623 := by
 have len:=lengths
 have fit:=fits
 have zp:5≤pad.length:=by have pl:pad.length=33:=len.2.1;omega
 have bp:134≤bank.length:=by have bl:bank.length=160:=len.2.2.1;omega
 have b:=C163KnownTail.build8_counts ga pad bank L.core.cin src len.1 (by have sl:src.length=130:=len.2.2.2;omega) (fun f h=>(fit f h).toFitsLen)
 rw [C163KnownTail.build8_eq] at b
 have u:=C163SourceAdd.unbuild_resources ga pad bank L.core.cin src len.1 len.2.2.2 (fun f h=>(fit f h).toFitsLen)
 have bc:=C163Carry.buildCached_counts ga pad bank L.core.cin src q len.1 len.2.2.2 zp bp
 have uc:=C163Carry.unbuildConsumed_counts ga pad bank L.core.cin src q len.1 len.2.2.2 bp
 have bd:=C163Carry.buildDual_counts ga pad bank L.core.cin src q r len.1 len.2.2.2 zp bp
 have ud:=C163Carry.unbuildDual_counts ga pad bank L.core.cin src q r len.1 len.2.2.2 bp
 have bt:=C163Carry.buildTriple_counts ga pad bank L.core.cin src q r p len.1 len.2.2.2 zp bp
 have ut:=C163Carry.unbuildTriple_counts ga pad bank L.core.cin src q r p len.1 len.2.2.2 bp
 have smt:=special_cert.toffoli [q,r] middle specialChecked.out
 have smm:=special_cert.measurements [q,r] middle specialChecked.out
 have cm:=C163Carry.compiled_counts_set 96 ga pad bank L.core.cin src hs q r p specialChecked.out bankChecked.out
  len.1 len.2.2.2 zp bp (by decide) geometry.2.1 bank_cert
 have mid:=middle_counts
 simp only [toffoliCount_append,measurementCount_append] at cm
 simp only [loop,toffoliCount_append,measurementCount_append]
 constructor <;> omega


end ECDSAAdd.Entrant.C163Low4Middle

end

-- C163Low4 component Low4Slots
section
namespace ECDSAAdd.Entrant.C163Low4Middle
open Arithmetic Arithmetic.CuccaroStreamedSquareWideLayout InverseCarryDevelop
 ThirdSavedCarryDevelop ZeroSetDevelop ZeroReadDevelop
set_option autoImplicit false

set_option maxRecDepth 100000
set_option maxHeartbeats 50000000
set_option linter.unusedSimpArgs false
attribute [local irreducible] ECDSAAdd.toffoliCount ECDSAAdd.measurementCount Challenge.gateSlots specialChecked bankChecked

theorem middle_slots : Challenge.gateSlots middle≤42000 := by
 have len:=lengths
 have fit:=C163Fold.top_fits L hw hn
 have ti:=Acc.op_gateSlots acc pad bank L.core.cin 163 false (posTop L)
 have tu:=Acc.op_gateSlots acc pad bank L.core.cin 163 true (posTop L)
 have lens:=Acc.fits_lengths acc pad bank L.core.cin 163 (posTop L) len.1 fit.toFitsLen
 have mask:=Baselines.maskedConstant_gateSlots_le g (C163Low4Facts.acc163 L) C163Low4Facts.Klow
 have mid:=QCore.qprog_gateSlotsTq L.measuredCore 256 SquareReduction.p (L.measuredCore_widths hw)
 have al:(C163Low4Facts.acc163 L).length=163:=by decide
 simp only [middle,C163Middle.topIn,C163Middle.topOut,C163Low4Facts.middleLow,Challenge.gateSlots_append]
 have shift:(posTop L).shift=128:=rfl
 rw [shift] at lens
 dsimp only [L,acc,pad,bank] at ti tu lens
 omega
























end ECDSAAdd.Entrant.C163Low4Middle

end

-- C163Low4 component Low4Physical
section
namespace ECDSAAdd.Entrant.C163Low4Middle
open Arithmetic Arithmetic.CuccaroStreamedSquareWideLayout InverseCarryDevelop
 ThirdSavedCarryDevelop ZeroSetDevelop ZeroReadDevelop
set_option autoImplicit false
set_option linter.unusedSimpArgs false

set_option maxRecDepth 100000
set_option maxHeartbeats 50000000
attribute [local irreducible] ECDSAAdd.wires ECDSAAdd.run specialChecked bankChecked

theorem loop_physical : GatePhysical loop := by
 rcases geometry with ⟨hg,hlen,hnd,hfresh,hne,fq,fr,fp,rq,pq,pr⟩
 have len:=lengths
 have fits:=fits
 have offq:=off_base q fq
 have offr:=off_base r fr
 have offp:=off_base p fp
 have zlen:5≤pad.length:=by have pl:pad.length=33:=len.2.1;omega
 have blen:134≤bank.length:=by have bl:bank.length=160:=len.2.2.1;omega
 have bc:=C163Carry.buildCached_support ga pad bank L.core.cin src q len.1 len.2.2.2 zlen blen
 have uc:=C163Carry.unbuildConsumed_support ga pad bank L.core.cin src q len.1 len.2.2.2 blen
 have bd:=C163Carry.buildDual_support ga pad bank L.core.cin src q r len.1 len.2.2.2 zlen blen
 have ud:=C163Carry.unbuildDual_support ga pad bank L.core.cin src q r len.1 len.2.2.2 blen
 have offpd:p∉wires (C163Carry.buildDual ga pad bank L.core.cin src q r) ∧
  p∉wires (C163Carry.unbuildDual ga pad bank L.core.cin src q r):=by
  constructor
  · intro h
    exact (Finset.mem_insert.mp (bd h)).elim pr (fun h=>(Finset.mem_insert.mp (bc h)).elim pq offp.1)
  · intro h
    exact (Finset.mem_insert.mp (ud h)).elim pr (fun h=>(Finset.mem_insert.mp (uc h)).elim pq offp.2)
 have pp:=C163Carry.physical ga pad bank L.core.cin src q r p len.1 len.2.2.2 fits rq
  offq.1 offq.2 offr.1 offr.2 offpd.1 offpd.2
 have coreNd : L.measuredCore.wires.Nodup :=
  (List.nodup_cons.mp (by simpa using L.measuredFold_interfaces hn [] (by simp))).2
 have mc:=maskedConstant_physical g acc C163Low4Facts.Klow (by decide)
 have cm:GatePhysical (C163Low4Facts.middleLow L g):=by
  simp only [C163Low4Facts.middleLow,gatePhysical_append]
  exact ⟨mc,QCore.qprog_physicalTq L.measuredCore SquareReduction.p coreNd,mc⟩
 have tf:=C163Fold.top_fits L hw hn
 have top:GatePhysical C163Middle.topIn ∧ GatePhysical C163Middle.topOut:=
  ⟨Acc.op_physical acc pad bank L.core.cin 163 false (posTop L) tf,
   Acc.op_physical acc pad bank L.core.cin 163 true (posTop L) tf⟩
 have raw:GatePhysical middle:=by
  simp only [middle,gatePhysical_append]
  exact ⟨top.1,cm,top.2⟩
 have sp:=special_cert.physical [q,r] middle specialChecked.out raw
 have tri:GatePhysical (C163Carry.buildTriple ga pad bank L.core.cin src q r p++specialChecked.out++C163Carry.unbuildTriple ga pad bank L.core.cin src q r p):=by
  simp only [gatePhysical_append]
  exact ⟨⟨pp.1,sp⟩,pp.2⟩
 have fresh:∀u∈hs,u∉bank:=by
  intro u hu hb
  exact hfresh u hu (by simp [C163Fold.domain,hb])
 exact C163Carry.compiled_physical_set 96 ga pad bank L.core.cin src hs q r p specialChecked.out bankChecked.out
  len.1 len.2.2.2 zlen blen (by decide) fresh bank_cert tri

end ECDSAAdd.Entrant.C163Low4Middle

end

-- C163Low4 component Low4BodyResources
section
namespace ECDSAAdd.Entrant.C163Low4Middle
open Arithmetic Arithmetic.CuccaroStreamedSquareWideLayout OwnDiagAll12Square
 InverseCarryDevelop ThirdSavedCarryDevelop
set_option autoImplicit false

set_option maxRecDepth 100000
set_option maxHeartbeats 50000000
set_option linter.unusedSimpArgs false
attribute [local irreducible] ECDSAAdd.toffoliCount ECDSAAdd.measurementCount Challenge.gateSlots

theorem prefix_eq (K:CuccaroStreamedSquareWideLayout):
 mixFoldsQTq K false [.inl (negRot K)]=measuredFoldQTq K (negRot K):=by
 simp only [mixFoldsQTq,mixNeg,negRot,Bool.false_eq_true,if_false,mixProgQTq,if_true,List.append_nil]

theorem body_counts : toffoliCount body≤2131 ∧ measurementCount body=2390 := by
 have lc:=loop_counts
 have pre:=mixFoldsQ_countsTq L hw false [.inl (negRot L)] (bodyC_static L hw).1
 change toffoliCount (mixFoldsQTq L false [.inl (negRot L)])=766 ∧
  measurementCount (mixFoldsQTq L false [.inl (negRot L)])=767 at pre
 simp only [body,C163Low4Body.bodyProgram,toffoliCount_append,measurementCount_append]
 constructor <;> omega

theorem body_physical : GatePhysical body:=by
 have old:=bodyCK_physicalTq L hw hn g geometry.1
 simp only [bodyCKTq,gatePhysical_append] at old
 simp only [body,C163Low4Body.bodyProgram,gatePhysical_append]
 exact ⟨old.1,loop_physical⟩













end ECDSAAdd.Entrant.C163Low4Middle

end

-- C163Low4 component Low4Support
section
namespace ECDSAAdd.Entrant.C163Low4Middle
open Arithmetic Arithmetic.CuccaroStreamedSquareWideLayout InverseCarryDevelop ThirdSavedCarryDevelop ZeroSetDevelop
set_option autoImplicit false

set_option maxRecDepth 100000
set_option maxHeartbeats 50000000
set_option linter.unusedSimpArgs false
attribute [local irreducible] ECDSAAdd.wires ECDSAAdd.run specialChecked bankChecked List.toFinset



































end ECDSAAdd.Entrant.C163Low4Middle

end

-- C163Low4 component Low4Fine
section
namespace ECDSAAdd.Entrant.C163Low4Fine
open Arithmetic Arithmetic.CuccaroStreamedSquareWideLayout OwnDiagAll12Square C163Low4Middle
set_option autoImplicit false

set_option maxRecDepth 100000
set_option maxHeartbeats 50000000
attribute [local irreducible] ECDSAAdd.wires List.toFinset














end ECDSAAdd.Entrant.C163Low4Fine

end

-- Remaining carry proof declarations; same public circuit and theorem names.
section
section
section
section
set_option maxRecDepth 30000
set_option maxHeartbeats 0
namespace ECDSAAdd.Entrant.Six505
open Arithmetic MappedCompressed Secp256k1 History5 OB5 Rolling1588.Integer
set_option maxRecDepth 30000
set_option maxHeartbeats 10000000
attribute [local irreducible] run wires toffoliCount measurementCount Challenge.gateSlots
  Rolling1588.forward Rolling1588.Integer.forward Rolling1588.Integer.regularForward
  Rolling1588TickGap.forward Five506.tick506 Five506.cand

theorem cv21 : cv 21 = true := cv_of_checked (by decide +kernel)
theorem cv22 : cv 22 = true := cv_of_checked (by decide +kernel)
theorem cv23 : cv 23 = true := cv_of_checked (by decide +kernel)
theorem cv24 : cv 24 = true := cv_of_checked (by decide +kernel)
theorem cv25 : cv 25 = true := cv_of_checked (by decide +kernel)
theorem cv26 : cv 26 = true := cv_of_checked (by decide +kernel)
theorem cv27 : cv 27 = true := cv_of_checked (by decide +kernel)
theorem cv28 : cv 28 = true := cv_of_checked (by decide +kernel)
theorem cv29 : cv 29 = true := cv_of_checked (by decide +kernel)
theorem cv30 : cv 30 = true := cv_of_checked (by decide +kernel)
theorem cv31 : cv 31 = true := cv_of_checked (by decide +kernel)
theorem cv32 : cv 32 = true := cv_of_checked (by decide +kernel)
theorem cv33 : cv 33 = true := cv_of_checked (by decide +kernel)
theorem cv34 : cv 34 = true := cv_of_checked (by decide +kernel)
theorem cv35 : cv 35 = true := cv_of_checked (by decide +kernel)
theorem cv36 : cv 36 = true := cv_of_checked (by decide +kernel)
theorem cv37 : cv 37 = true := cv_of_checked (by decide +kernel)
theorem cv38 : cv 38 = true := cv_of_checked (by decide +kernel)
theorem cv39 : cv 39 = true := cv_of_checked (by decide +kernel)
theorem cv40 : cv 40 = true := cv_of_checked (by decide +kernel)
theorem cv41 : cv 41 = true := cv_of_checked (by decide +kernel)
theorem cv42 : cv 42 = true := cv_of_checked (by decide +kernel)
theorem cv43 : cv 43 = true := cv_of_checked (by decide +kernel)
theorem cv44 : cv 44 = true := cv_of_checked (by decide +kernel)
theorem cv45 : cv 45 = true := cv_of_checked (by decide +kernel)
theorem cv46 : cv 46 = true := cv_of_checked (by decide +kernel)
theorem cv47 : cv 47 = true := cv_of_checked (by decide +kernel)
theorem cv48 : cv 48 = true := cv_of_checked (by decide +kernel)
theorem cv49 : cv 49 = true := cv_of_checked (by decide +kernel)
theorem cv50 : cv 50 = true := cv_of_checked (by decide +kernel)
theorem cv51 : cv 51 = true := cv_of_checked (by decide +kernel)
theorem cv52 : cv 52 = true := cv_of_checked (by decide +kernel)
theorem cv53 : cv 53 = true := cv_of_checked (by decide +kernel)
theorem cv54 : cv 54 = true := cv_of_checked (by decide +kernel)
theorem cv55 : cv 55 = true := cv_of_checked (by decide +kernel)
theorem cv56 : cv 56 = true := cv_of_checked (by decide +kernel)
theorem cv57 : cv 57 = true := cv_of_checked (by decide +kernel)
theorem cv58 : cv 58 = true := cv_of_checked (by decide +kernel)
theorem cv59 : cv 59 = true := cv_of_checked (by decide +kernel)
theorem cv60 : cv 60 = true := cv_of_checked (by decide +kernel)
theorem cv61 : cv 61 = true := cv_of_checked (by decide +kernel)
theorem cv62 : cv 62 = true := cv_of_checked (by decide +kernel)
theorem cv63 : cv 63 = true := cv_of_checked (by decide +kernel)
theorem cv64 : cv 64 = true := cv_of_checked (by decide +kernel)

theorem rows_complete : ∀ v, v < 65 → ∀ u, u < 65 → ∀ g s : Bool,
    (u+v ≤ 64 ∧ v%2=1 ∧ u.gcd v = 1 ∧ goodRow (g,s,u,v) = true) → (g,s,u,v) ∈ rows := by
  intro v hv u hu g s h
  have c1 : cv v = true := by
    interval_cases v <;> simp only [cv0, cv1, cv2, cv3, cv4, cv5, cv6, cv7, cv8, cv9, cv10, cv11, cv12, cv13, cv14, cv15, cv16, cv17, cv18, cv19, cv20, cv21, cv22, cv23, cv24, cv25, cv26, cv27, cv28, cv29, cv30, cv31, cv32, cv33, cv34, cv35, cv36, cv37, cv38, cv39, cv40, cv41, cv42, cv43, cv44, cv45, cv46, cv47, cv48, cv49, cv50, cv51, cv52, cv53, cv54, cv55, cv56, cv57, cv58, cv59, cv60, cv61, cv62, cv63, cv64]
  simp only [cv, List.all_eq_true, List.mem_range] at c1
  have c2 := c1 u hu g (by cases g <;> simp) s (by cases s <;> simp)
  obtain ⟨h1, h2, h3, h4⟩ := h
  apply rowFast_sound
  simpa [h1, h2, h3, h4] using c2

theorem five_in : ∀ q ∈ Five506.sites, q ∈ sites := by decide +kernel
theorem pack_wires (isA : Bool) : wires (packAfter base isA 505) ⊆
    ([516, 517, 518, 519, 520, 1544, 1545, 1546, 1547, 1548] : List Wire).toFinset := by
  cases isA <;> decide +kernel
theorem pack_list_off : ∀ q ∈ Five506.sites,
    q ∉ ([516, 517, 518, 519, 520, 1544, 1545, 1546, 1547, 1548] : List Wire) := by decide +kernel
theorem pack_off (isA : Bool) : ∀ q ∈ Five506.sites, q ∉ wires (packAfter base isA 505) :=
  fun q hq hw => pack_list_off q hq (List.mem_toFinset.mp (pack_wires isA hw))

theorem prefix_avoids (isA : Bool) : ∀ n, n ≤ 505 → ∀ q ∈ sites, q ∉ wires (encodePrefix base isA n) := by
  intro n hn q hq hw
  rw [prefix_support_eq] at hw
  induction n with
  | zero => simp [History5.encodePrefix, wires] at hw
  | succ n ih =>
    simp only [History5.encodePrefix, wires_append, Finset.mem_union] at hw
    rcases hw with hw | hw
    · exact ih (by omega) hw
    · cases due : History5.packDue n
      · simp [History5.packAfter, due, wires] at hw
      · simp only [History5.packAfter, due, if_true] at hw
        obtain ⟨j, rfl⟩ := History5.history_gate_mem base (n-5) _ (Or.inl rfl) _ hw
        have b := History5.packDue_true n due
        simp only [sites, List.mem_cons, List.not_mem_nil, or_false] at hq
        fin_cases j <;> simp [History5.historyMap, History5.historyId, base] at hq <;> omega

theorem at_stage6 (isA : Bool) (x : Nat) (hx0 : 0<x) (hx : x<p) (a : State)
    (hs : Stage base isA x p 505 a.basis) (m n : List Bool) :
    run cand6 m a = run ref n a := by
  obtain ⟨hp0,hpo,hp,cop⟩ := StackOB5.prime_facts x hx0 hx
  have gap : p+2^32 ≤ 2^256 := by norm_num [p]
  have hs0 := hs
  obtain ⟨raw,hraw,hbits⟩ := hs
  obtain ⟨G,S,u,v,hsum,hv0,hvo,hg,reads⟩ := raw505 x hx0 hx raw hraw
  have bits : ∀ q ∈ sites, a.basis q = pre505 G S u v q := by
    intro q hq
    rw [hbits, ←reads q hq]
    exact run_preserves_outside _ _ _ q (prefix_avoids isA 505 (le_refl _) q hq)
  have mem : (G,S,u,v) ∈ rows := by
    have next := (step_spec base isA base_pool_nodup StackOB5.historyAbove x p 505
      hp0 hx0 hpo hp gap hx cop (by omega) a [] hs0).2
    rw [explicit505] at next
    obtain ⟨G',S',u',v',memr,b6⟩ := Five506.stage_row isA x hx0 hx _ next
    have b5 : ∀ q ∈ Five506.sites, (run tick505 [] a).basis q = Five506.pre506 G' S' u' v' q := by
      intro q hq
      rw [←b6 q hq, run_append, List.take_nil, List.drop_nil]
      exact (run_preserves_outside _ _ _ q (pack_off isA q hq)).symm
    have s5 : ∀ q ∈ Five506.sites, (run tick505 [] a).basis q =
        (run tick505 [] ⟨false, pre505 G S u v⟩).basis q := fun q hq =>
      site_run tick505 sites tick_support a ⟨false, pre505 G S u v⟩ bits [] q (five_in q hq)
    have good : goodRow (G,S,u,v) = true := by
      unfold goodRow
      have e1 : tbN_t8 (runN_t8 tick505 [] (false, enc (G,S,u,v))).2 =
          (run tick505 [] ⟨false, pre505 G S u v⟩).basis := by
        rw [tb_enc_t8 (pre505 G S u v) sites (pre_supp G S u v), run_sim_t8]
        rfl
      rw [e1, Five506.encN_congr _ (Five506.pre506 G' S' u' v') _
        (fun q hq => (s5 q hq).symm.trans (b5 q hq))]
      exact legal_codes_spec (G',S',u',v') memr
    exact rows_complete v (by omega) u (by omega) G S ⟨hsum, hvo, hg, good⟩
  exact on_site (G,S,u,v) mem a bits m n

end ECDSAAdd.Entrant.Six505

namespace ECDSAAdd.Entrant.Six505
open Arithmetic MappedCompressed Secp256k1 History5 OB5 Rolling1588.Integer
set_option maxRecDepth 30000
set_option maxHeartbeats 10000000
attribute [local irreducible] wires toffoliCount measurementCount Challenge.gateSlots
  Rolling1588.forward Rolling1588.Integer.forward
  Rolling1588TickGap.forward Five506.tick506 Five506.cand

theorem shared_nodup : (skywalkSharedWires base).Nodup := by
  apply List.Nodup.map_on
  · intro a _ b _ eq; exact base_injective eq
  · exact List.nodup_range'

theorem tick_ranges505 : TickRanges.tick base 505 = tick505 := by
  rw [← explicit505]
  unfold TickRanges.tick TickGap.tick
  simp only [show ¬(225 ≤ (505:Nat) ∧ (505:Nat) ≤ 254) from by decide,
    show ¬(255 ≤ (505:Nat) ∧ (505:Nat) ≤ 286) from by decide, if_false]

theorem packFirst505 (isA : Bool) : packFirst base isA 505 = packAfter base isA 505 := by
  simp only [packFirst, show ¬(505:Nat) = 5 from by decide, if_false]

def merged6 : Program := renameProgram (sig 510) cand6
def tickP : Program := renameProgram (sig 505) tick505
def packP (isA : Bool) : Program := renameProgram (sig 505) (packAfter base isA 505)

def stackForward6 (isA : Bool) : Program :=
  Rolling1588TickGap.forward isA 1 504 ++
    (merged6 ++ (packP isA ++ ForwardSixPlacement.after isA))

theorem rename_append (f : Wire → Wire) (a b : Program) :
    renameProgram f (a ++ b) = renameProgram f a ++ renameProgram f b := by
  simp [renameProgram, List.map_append]

theorem shape6 (isA : Bool) : Five506.stackForward5 isA =
    Rolling1588TickGap.forward isA 1 504 ++
      (tickP ++ (packP isA ++ (Five506.merged5 ++ ForwardSixPlacement.after isA))) := by
  rw [Five506.stackForward5, show (505:Nat) = 504+1 from rfl, Five506.forward_snoc]
  simp only [show (1:Nat)+504 = 505 from rfl, tick_ranges505, packFirst505, rename_append,
    tickP, packP, List.append_assoc]

theorem forward_split (isA : Bool) : Rolling1588TickGap.forward isA 1 505 =
    Rolling1588TickGap.forward isA 1 504 ++ (tickP ++ packP isA) := by
  rw [show (505:Nat) = 504+1 from rfl, Five506.forward_snoc]
  simp only [show (1:Nat)+504 = 505 from rfl, tick_ranges505, packFirst505, rename_append, tickP, packP]

theorem packP_eq (isA : Bool) : packP isA = renameProgram (sig 510) (packAfter base isA 505) := by
  cases isA <;> decide +kernel

theorem pack_count (isA : Bool) : measurementCount (packAfter base isA 505) = 4 := by
  cases isA <;> decide +kernel

theorem pack_cand_disjoint (isA : Bool) : Disjoint (wires Five506.cand) (wires (packAfter base isA 505)) := by
  rw [Finset.disjoint_left]
  intro q hq hw
  have h1 := Five506.cand_sub (Five506.csupport hq)
  exact pack_off isA q (List.mem_toFinset.mp h1) hw

theorem align5 (isA : Bool) (x : Nat) (v : State) (i : Nat) (hi : i ≤ 506)
    (h : Stage base isA x p i v.basis) : pullState (sig 505) v = pullState (sig 510) v := by
  have z6 := stage_zero_gen isA x i 506 hi (by omega) v.basis h
  have z7 := stage_zero_gen isA x i 507 (by omega) (by omega) v.basis h
  have z8 := stage_zero_gen isA x i 508 (by omega) (by omega) v.basis h
  have z9 := stage_zero_gen isA x i 509 (by omega) (by omega) v.basis h
  have z10 := stage_zero_gen isA x i 510 (by omega) (by omega) v.basis h
  exact (OB5.pull_step 506 (by omega) v z6.1 z6.2).trans
    ((OB5.pull_step 507 (by omega) v z7.1 z7.2).trans
      ((OB5.pull_step 508 (by omega) v z8.1 z8.2).trans
        ((OB5.pull_step 509 (by omega) v z9.1 z9.2).trans (OB5.pull_step 510 (by omega) v z10.1 z10.2))))

theorem run_split (P Q : Program) (a b : List Bool) (h : a.length = measurementCount P) (s : State) :
    run (P ++ Q) (a ++ b) s = run Q b (run P a s) := by
  rw [run_append, ← h, List.take_left', List.drop_left'] <;> rfl

theorem pack_indep (isA : Bool) (x : Nat) (hx0 : 0<x) (hx : x<p) (a : State)
    (stage : Stage base isA x p 505 a.basis) (q1 r2 q2 : List Bool) (hq : q1.length = 7) :
    run (packAfter base isA 505) r2 (run tick505 q1 a) =
      run (packAfter base isA 505) q2 (run tick505 q1 a) := by
  obtain ⟨hp0,hpo,hp,cop⟩ := StackOB5.prime_facts x hx0 hx
  have gap : p+2^32 ≤ 2^256 := by norm_num [p]
  have e1 := step_eq base isA base_pool_nodup x p 505 hp0 hx0 hpo hp gap hx cop (by omega) a (q1 ++ r2) [] stage
  have e2 := step_eq base isA base_pool_nodup x p 505 hp0 hx0 hpo hp gap hx cop (by omega) a (q1 ++ q2) [] stage
  rw [explicit505, run_split _ _ _ _ (hq.trans tick_counts.2.symm)] at e1 e2
  exact e1.trans e2.symm

theorem core (isA : Bool) (x : Nat) (hx0 : 0<x) (hx : x<p) (a : State)
    (stage : Stage base isA x p 505 a.basis) (q1 q2 r r1 r2 : List Bool) (hq : q1.length = 7) :
    run (packP isA) r2 (run merged6 r1 (pullState (sig 505) a)) =
      run Five506.merged5 r (run (packP isA) q2 (run tickP q1 (pullState (sig 505) a))) := by
  obtain ⟨hp0,hpo,hp,cop⟩ := StackOB5.prime_facts x hx0 hx
  have gap : p+2^32 ≤ 2^256 := by norm_num [p]
  let P := packAfter base isA 505
  let t := run tick505 q1 a
  have hb : Stage base isA x p 506 (run P q2 t).basis := by
    have next := (step_spec base isA base_pool_nodup StackOB5.historyAbove x p 505
      hp0 hx0 hpo hp gap hx cop (by omega) a (q1 ++ q2) stage).2
    rw [explicit505, run_split _ _ _ _ (hq.trans tick_counts.2.symm)] at next
    exact next
  have rhs : run Five506.merged5 r (run (packP isA) q2 (run tickP q1 (pullState (sig 505) a))) =
      pullState (sig 510) (run Five506.cand r (run P q2 t)) := by
    rw [tickP, OB5.run_rename 505 (by omega), packP, OB5.run_rename 505 (by omega),
      align5 isA x _ 506 (le_refl _) hb, Five506.merged5, OB5.run_rename 510 (by omega)]
  have lhs : run (packP isA) r2 (run merged6 r1 (pullState (sig 505) a)) =
      pullState (sig 510) (run P r2 (run cand6 r1 a)) := by
    rw [align5 isA x a 505 (by omega) stage, merged6, OB5.run_rename 510 (by omega), packP_eq,
      OB5.run_rename 510 (by omega)]
  rw [lhs, rhs, at_stage6 isA x hx0 hx a stage r1 (q1 ++ r), ref,
    run_split _ _ _ _ (hq.trans tick_counts.2.symm),
    ← run_disjoint_commute Five506.cand P (pack_cand_disjoint isA) r r2 t]
  exact congrArg (fun y => pullState (sig 510) (run Five506.cand r y))
    (pack_indep isA x hx0 hx a stage q1 r2 q2 hq)

theorem regular_indep (isA : Bool) (x : Nat) (hx0 : 0<x) (hx : x<p) :
    ∀ n i, i+n ≤ 512 → ∀ (s : State) (m m' : List Bool), Stage base isA x p i s.basis →
      run (regularForward base isA i n) m s = run (regularForward base isA i n) m' s := by
  obtain ⟨hp0,hpo,hp,cop⟩ := StackOB5.prime_facts x hx0 hx
  have gap : p+2^32 ≤ 2^256 := by norm_num [p]
  intro n
  induction n with
  | zero =>
    intro i _ s m m' _
    simp [regularForward, run]
  | succ n ih =>
    intro i hi s m m' hs
    simp only [regularForward]
    rw [run_append (W.repairedTick base i ++ packAfter base isA i),
      run_append (W.repairedTick base i ++ packAfter base isA i)]
    generalize measurementCount (W.repairedTick base i ++ packAfter base isA i) = c
    have e1 := step_eq base isA base_pool_nodup x p i hp0 hx0 hpo hp gap hx cop (by omega) s (m.take c) [] hs
    have e2 := step_eq base isA base_pool_nodup x p i hp0 hx0 hpo hp gap hx cop (by omega) s (m'.take c) [] hs
    rw [e1, ← e2]
    exact ih (i+1) (by omega) _ _ _ ((step_spec base isA base_pool_nodup StackOB5.historyAbove x p i
      hp0 hx0 hpo hp gap hx cop (by omega) s (m'.take c) hs).2)

theorem merged6_count : measurementCount merged6 = 27 := by
  rw [merged6, (renameProgram_counts _ _).2]; exact cand_counts.2
theorem tickP_count : measurementCount tickP = 7 := by
  rw [tickP, (renameProgram_counts _ _).2]; exact tick_counts.2
theorem packP_count (isA : Bool) : measurementCount (packP isA) = 4 := by
  rw [packP, (renameProgram_counts _ _).2]; exact pack_count isA
theorem merged5_count : measurementCount Five506.merged5 = 20 := by
  rw [Five506.merged5, (renameProgram_counts _ _).2]; exact Five506.cand_counts.2.1

theorem stackForward6_run_eq (isA : Bool) (x : Nat) (hx0 : 0<x) (hx : x<p)
    (s : State) (m : List Bool)
    (first : W.CompactSkywalkStage base (SkywalkRails.encode false false (x:Int) (p:Int)) 1 s.basis) :
    run (stackForward6 isA) m s = run (Rolling1588TickGap.stackForward0 isA) m s := by
  obtain ⟨hp0,hpo,hp,cop⟩ := StackOB5.prime_facts x hx0 hx
  have gap : p+2^32 ≤ 2^256 := by norm_num [p]
  have indep : ∀ m1 m2, run (Rolling1588TickGap.stackForward0 isA) m1 s =
      run (Rolling1588TickGap.stackForward0 isA) m2 s := by
    intro m1 m2
    rw [Rolling1588TickGap.stackForward0_run_eq isA x hx0 hx s m1 first,
      Rolling1588TickGap.stackForward0_run_eq isA x hx0 hx s m2 first,
      Rolling1588.stackForward_boundary isA shared_nodup StackOB5.historyAbove x hx0 hx s m1 first,
      Rolling1588.stackForward_boundary isA shared_nodup StackOB5.historyAbove x hx0 hx s m2 first]
  generalize hK : measurementCount (Rolling1588TickGap.forward isA 1 504) = K
  have hm0 : (List.replicate (K+31) false ++ m.drop (K+31)).drop K =
      List.replicate 31 false ++ m.drop (K+31) := by
    rw [← List.replicate_append_replicate, List.append_assoc, List.drop_left' (by simp)]
  rw [indep m (List.replicate (K+31) false ++ m.drop (K+31)),
    ← Five506.stackForward5_run_eq isA x hx0 hx s _ first, shape6, stackForward6]
  simp only [run_append (Rolling1588TickGap.forward isA 1 504), run_append merged6,
    run_append (packP isA), run_append tickP, run_append Five506.merged5,
    merged6_count, tickP_count, packP_count, merged5_count, hK, hm0]
  have init := stage_one base isA x p s first
  have st := ((regularForward_spec base isA base_pool_nodup StackOB5.historyAbove x p
    1 504 hp0 hx0 hpo hp gap hx cop (by omega)) s [] init).2
  have start : pullState (sig (1-1)) s = s := by
    apply State.extensionality
    · rfl
    · funext q
      change s.basis (sig 0 q) = s.basis q
      rw [sig_zero]
  have hc : ∀ ml, run (Rolling1588TickGap.forward isA 1 504) ml s =
      pullState (sig 505) (run (regularForward base isA 1 504) [] s) := by
    intro ml
    have pre := Rolling1588TickGap.forward_gen isA x hx0 hx 504 1 (le_refl _) (by omega) s ml init
    rw [start] at pre
    rw [pre, regular_indep isA x hx0 hx 504 1 (by omega) s ml [] init]
    have z5 := stage_zero_gen isA x 505 505 (le_refl _) (by omega) _ st
    exact OB5.pull_step 505 (by omega) _ z5.1 z5.2
  rw [hc, hc]
  have hq : ((List.replicate 31 false ++ m.drop (K+31)).take 7).length = 7 := by simp
  rw [← core isA x hx0 hx _ st _ _ _ ((m.drop K).take 27) (((m.drop K).drop 27).take 4) hq]
  have tail1 : (((List.replicate 31 false ++ m.drop (K+31)).drop 7).drop 4).drop 20 = m.drop (K+31) := by
    simp only [List.drop_drop]
    exact List.drop_left' (by simp)
  have tail2 : ((m.drop K).drop 27).drop 4 = m.drop (K+31) := by
    simp only [List.drop_drop]
  rw [tail1, tail2]

theorem counts6 :
    toffoliCount merged6 + 1 = toffoliCount tickP + toffoliCount Five506.merged5 ∧
      measurementCount merged6 = measurementCount tickP + measurementCount Five506.merged5 := by
  have a := cand_counts
  have b := tick_counts
  have c := Five506.cand_counts
  simp only [merged6, tickP, Five506.merged5, (renameProgram_counts _ _).1, (renameProgram_counts _ _).2]
  omega

theorem slots6 : Challenge.gateSlots merged6 ≤
    Challenge.gateSlots tickP + Challenge.gateSlots Five506.merged5 := by decide +kernel

theorem site_split : ∀ w ∈ used, w ∈ Five506.candSites ∨ sig 510 w ∈ wires tickP := by decide +kernel

theorem support6 (isA : Bool) :
    wires (stackForward6 isA) ⊆ wires (Rolling1588TickGap.stackForward0 isA) := by
  rw [Five506.shape, stackForward6]
  intro q hq
  have head : ∀ r, r ∈ wires (Rolling1588TickGap.forward isA 1 505) →
      r ∈ wires (Rolling1588TickGap.forward isA 1 505 ++
        (Five506.prior5 ++ ForwardSixPlacement.after isA)) := by
    intro r h
    rw [wires_append]
    exact Finset.mem_union_left _ h
  simp only [wires_append, Finset.mem_union] at hq
  rcases hq with h | h | h | h
  · apply head
    rw [forward_split, wires_append]
    exact Finset.mem_union_left _ h
  · rw [merged6, renameProgram_support] at h
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp h
    rcases site_split w (List.mem_toFinset.mp (cused hw)) with g | g
    · exact Five506.site_used isA w g
    · apply head
      rw [forward_split]
      simp only [wires_append, Finset.mem_union]
      exact Or.inr (Or.inl g)
  · apply head
    rw [forward_split]
    simp only [wires_append, Finset.mem_union]
    exact Or.inr (Or.inr h)
  · rw [wires_append, wires_append]
    exact Finset.mem_union_right _ (Finset.mem_union_right _ h)

end ECDSAAdd.Entrant.Six505

end -- Six505

end
end

end

section

section


set_option maxRecDepth 100000

set_option maxHeartbeats 100000000

namespace ECDSAAdd.Entrant.AWideSteps

open ECDSAAdd ZeroReadDevelop

                                                                                                                                                    

                                                                                                                                            

                                                                                                                                                    

                                                                                                                                            

                                                                                                                                                    

                                                                                                                                            

                                                                                                                                                    

                                                                                                                                            

                                                                                                                                                    

                                                                                                                                            

                                                                                                                                                    

                                                                                                                                            

                                                                                                                                                    

                                                                                                                                            

                                                                                                                                                    

                                                                                                                                            

                                                                                                                                                    

                                                                                                                                            

                                                                                                                                                     

                                                                                                                                             

                                                                                                                                                       

                                                                                                                                                

                                                                                                                                                       

                                                                                                                                                

                                                                                                                                                       

                                                                                                                                                

                                                                                                                                                       

                                                                                                                                                

                                                                                                                                                       

                                                                                                                                                

                                                                                                                                                       

                                                                                                                                                

                                                                                                                                                       

                                                                                                                                                

                                                                                                                                                       

                                                                                                                                                

                                                                                                                                                       

                                                                                                                                                

                                                                                                                                                       

                                                                                                                                                

                                                                                                                                                       

                                                                                                                                                

                                                                                                                                                       

                                                                                                                                                

                                                                                                                                                       

                                                                                                                                                

                                                                                                                                                       

                                                                                                                                                

                                                                                                                                                       

                                                                                                                                                

                                                                                                                                                       

                                                                                                                                                

                                                                                                                                                       

                                                                                                                                                

                                                                                                                                                       

                                                                                                                                                

                                                                                                                                                       

                                                                                                                                                

                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                 

end ECDSAAdd.Entrant.AWideSteps

end

section

set_option maxRecDepth 100000
set_option maxHeartbeats 500000000
namespace ECDSAAdd.Entrant.AWideStaged
open Arithmetic Arithmetic.CuccaroStreamedSquareWideLayout InverseCarryDevelop ZeroReadDevelop AWideTemp

                                                  
                                      

                                                                                                                                                                                                                                     

                                                                   
                          

                                                                                 
                                         
                           

                                                                  
                                                                                             

                                                                                         
                                                                      
                 
                                                  
                             
end ECDSAAdd.Entrant.AWideStaged

end

section

set_option maxHeartbeats 6000000
namespace ECDSAAdd.Entrant.AWideTemp
open Arithmetic Arithmetic.CuccaroStreamedSquareWideLayout ThirdSavedCarryDevelop InverseCarryDevelop ControlLoan1589BFFold ZeroReadDevelop
                                                                                  
                                                                                                     
                                                                       
                     
           
                  
                                                          
                           
                                                                                                 

                         
                                                                                                         
                                                                                                     
                                                                                                                                                                          

                                                              
                                                                        
                                                                       
                                                         
      

                                                                                                 
                                                           
        
                                                                      
                                                            
                                                            

                                                                                      
                                                                                           
                                                                                       
                                                                                           
                                      

                              
end ECDSAAdd.Entrant.AWideTemp

end

section


open ECDSAAdd ECDSAAdd.Entrant ZeroReadDevelop



set_option maxRecDepth 100000

set_option maxHeartbeats 100000000

namespace ECDSAAdd.Entrant.RepadASteps

                                                                                                                                                      

                                                                                                                                              

                                                                                                                                                      

                                                                                                                                              

                                                                                                                                                      

                                                                                                                                              

                                                                                                                                                      

                                                                                                                                              

                                                                                                                                                      

                                                                                                                                              

                                                                                                                                                      

                                                                                                                                              

                                                                                                                                                      

                                                                                                                                              

                                                                                                                                                      

                                                                                                                                              

                                                                                                                                                      

                                                                                                                                              

                                                                                                                                                       

                                                                                                                                               

                                                                                                                                                         

                                                                                                                                                  

                                                                                                                                                         

                                                                                                                                                  

                                                                                                                                                         

                                                                                                                                                  

                                                                                                                                                         

                                                                                                                                                  

                                                                                                                                                         

                                                                                                                                                  

                                                                                                                                                         

                                                                                                                                                  

                                                                                                                                                         

                                                                                                                                                  

                                                                                                                                                         

                                                                                                                                                  

                                                                                                                                                         

                                                                                                                                                  

                                                                                                                                                         

                                                                                                                                                  

                                                                                                                                                         

                                                                                                                                                  

                                                                                                                                                         

                                                                                                                                                  

                                                                                                                                                         

                                                                                                                                                  

                                                                                                                                                         

                                                                                                                                                  

                                                                                                                                                         

                                                                                                                                                  

                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                   

                   

end ECDSAAdd.Entrant.RepadASteps

end

section
open ECDSAAdd ECDSAAdd.Arithmetic ECDSAAdd.Entrant
namespace ECDSAAdd.Entrant.RepadAReady
open Arithmetic.CuccaroStreamedSquareWideLayout InverseCarryDevelop ZeroReadDevelop
open ECDSAAdd.Entrant.AltASelectedDevelop

set_option maxRecDepth 100000
set_option maxHeartbeats 500000000

                                                  
                                      
                                                                                                                                                     
                               
                                                                                                                                                                                                                             

                                                                   
                          

                                                                                 
                                          

                                                              
                                                                                             

                                                                                         
                                                                   
                                                              
                 
                                                    
                             
end ECDSAAdd.Entrant.RepadAReady

namespace ECDSAAdd.Entrant.AltASelectedDevelop
open Arithmetic Arithmetic.CuccaroStreamedSquareWideLayout ThirdSavedCarryDevelop InverseCarryDevelop ControlLoan1589BFFold ZeroReadDevelop
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

                                                                                  
                                                                                                     
                                                                       
                     
           
                   
                                                          
                             
                                                                                                                 

                         
                                                                                                         
                                                                                                     
                                                                                                                                                                          

                                                              
                                                                        
                                                                       
                                                          
      

                                                                                                 
                                                           
        
                                                                      
                                                            
                                                            

                                                                                      
                                                                                           
                                                                                       
                                                                                           
                                      

                              
end ECDSAAdd.Entrant.AltASelectedDevelop

end

end

-- Checked finite support witnesses with direct Boolean membership.
namespace ECDSAAdd.Entrant.A161SupportCover
open Arithmetic FourthASavedCarryDevelop A161FixedFold

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 100000000
attribute [local irreducible] ECDSAAdd.wires

def correctionTouches (q:Wire) : Correction→Bool
 | .Z a => q==a
 | .CZ a b => q==a || q==b

def instructionTouches (q:Wire) : Instr→Bool
 | .X a => q==a
 | .CX a b => q==a || q==b
 | .CCX a b d => q==a || q==b || q==d
 | .measureX a cs ds => q==a || cs.any (correctionTouches q) || ds.any (correctionTouches q)

theorem corrections_spec (cs:List Correction) (q:Wire) :
 cs.any (correctionTouches q)=true ↔ q∈correctionWires cs := by
 induction cs with
 | nil => simp [correctionWires]
 | cons i cs ih => cases i <;> simp only [correctionTouches,correctionWires,List.any_cons,ih,Bool.or_eq_true,beq_iff_eq,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton,or_assoc]

theorem instruction_spec (i:Instr) (q:Wire) : instructionTouches q i=true ↔ q∈i.wires := by
 cases i <;> simp only [instructionTouches,Instr.wires,corrections_spec,Bool.or_eq_true,beq_iff_eq,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton,or_assoc]

def touched (P:Program) (q:Wire) : Bool := P.any (instructionTouches q)

theorem touched_spec (P:Program) (q:Wire) : touched P q=true ↔ q∈wires P := by
 induction P with
 | nil => simp [touched,wires]
 | cons i P ih => simpa only [touched,List.any_cons,Bool.or_eq_true,wires,Finset.mem_union,instruction_spec] using (or_congr Iff.rfl ih)

theorem append_left (A B:Program) : wires A⊆wires (A++B) := by
 rw [wires_append]
 exact Finset.subset_union_left

theorem append_right (A B:Program) : wires B⊆wires (A++B) := by
 rw [wires_append]
 exact Finset.subset_union_right

theorem append_union (A B P:Program) (ha:wires A⊆wires P) (hb:wires B⊆wires P) :
 wires (A++B)⊆wires P := by
 rw [wires_append]
 exact Finset.union_subset ha hb

theorem shared35_support : wires ParkAData.shared35⊆wires ParkAData.p0 := by
 change wires ParkAData.shared35⊆wires ((((((ParkAData.shared0++(ParkAData.shared1++ParkAData.shared2))++((ParkAData.shared3++ParkAData.shared4)++(ParkAData.shared5++ParkAData.shared6)))++(((ParkAData.shared7++ParkAData.shared8)++(ParkAData.shared9++ParkAData.shared10))++((ParkAData.shared11++ParkAData.shared12)++(ParkAData.shared13++ParkAData.shared14))))++(((ParkAData.shared15++(ParkAData.shared16++ParkAData.shared17))++((ParkAData.shared18++ParkAData.shared19)++(ParkAData.shared20++ParkAData.shared21)))++(((ParkAData.shared22++ParkAData.shared23)++(ParkAData.shared24++ParkAData.shared25))++((ParkAData.shared26++ParkAData.shared27)++(ParkAData.shared28++ParkAData.shared29)))))++((((ParkAData.shared30++(ParkAData.shared31++ParkAData.shared32))++((ParkAData.shared33++ParkAData.shared34)++(ParkAData.shared35++ParkAData.shared36)))++(((ParkAData.shared37++ParkAData.shared38)++(ParkAData.shared39++ParkAData.shared40))++((ParkAData.shared41++ParkAData.shared42)++(ParkAData.shared43++ParkAData.shared44))))++((((ParkAData.shared45++ParkAData.shared46)++(ParkAData.shared47++ParkAData.shared48))++((ParkAData.shared49++ParkAData.shared50)++(ParkAData.shared51++ParkAData.shared52)))++(((ParkAData.shared53++ParkAData.shared54)++(ParkAData.shared55++ParkAData.shared56))++((ParkAData.shared57++ParkAData.shared58)++(ParkAData.shared59++ParkAData.shared60))))))++(((((ParkAData.shared61++(ParkAData.shared62++ParkAData.shared63))++((ParkAData.shared64++ParkAData.shared65)++(ParkAData.shared66++ParkAData.shared67)))++(((ParkAData.shared68++ParkAData.shared69)++(ParkAData.shared70++ParkAData.shared71))++((ParkAData.shared72++ParkAData.shared73)++(ParkAData.shared74++ParkAData.shared75))))++(((ParkAData.shared76++(ParkAData.shared77++ParkAData.shared78))++((ParkAData.shared79++ParkAData.shared80)++(ParkAData.shared81++ParkAData.shared82)))++(((ParkAData.shared83++ParkAData.shared84)++(ParkAData.shared85++ParkAData.shared86))++((ParkAData.shared87++ParkAData.shared88)++(ParkAData.shared89++ParkAData.shared90)))))++((((ParkAData.shared91++(ParkAData.shared92++ParkAData.shared93))++((ParkAData.shared94++ParkAData.shared95)++(ParkAData.shared96++ParkAData.shared97)))++(((ParkAData.shared98++ParkAData.shared99)++(ParkAData.shared100++ParkAData.shared101))++((ParkAData.shared102++ParkAData.shared103)++(ParkAData.shared104++ParkAData.shared105))))++((((ParkAData.shared106++ParkAData.shared107)++(ParkAData.shared108++ParkAData.shared109))++((ParkAData.shared110++ParkAData.shared111)++(ParkAData.shared112++ParkAData.shared113)))++(((ParkAData.shared114++ParkAData.shared115)++(ParkAData.shared116++ParkAData.shared117))++((ParkAData.shared118++ParkAData.shared1)++(ParkAData.shared2++ParkAData.shared119)))))))
 exact ((((((((show wires ParkAData.shared35⊆wires ParkAData.shared35 from fun _ h=>h)).trans (append_left ParkAData.shared35 ParkAData.shared36)).trans (append_right (ParkAData.shared33++ParkAData.shared34) (ParkAData.shared35++ParkAData.shared36))).trans (append_right (ParkAData.shared30++(ParkAData.shared31++ParkAData.shared32)) ((ParkAData.shared33++ParkAData.shared34)++(ParkAData.shared35++ParkAData.shared36)))).trans (append_left ((ParkAData.shared30++(ParkAData.shared31++ParkAData.shared32))++((ParkAData.shared33++ParkAData.shared34)++(ParkAData.shared35++ParkAData.shared36))) (((ParkAData.shared37++ParkAData.shared38)++(ParkAData.shared39++ParkAData.shared40))++((ParkAData.shared41++ParkAData.shared42)++(ParkAData.shared43++ParkAData.shared44))))).trans (append_left (((ParkAData.shared30++(ParkAData.shared31++ParkAData.shared32))++((ParkAData.shared33++ParkAData.shared34)++(ParkAData.shared35++ParkAData.shared36)))++(((ParkAData.shared37++ParkAData.shared38)++(ParkAData.shared39++ParkAData.shared40))++((ParkAData.shared41++ParkAData.shared42)++(ParkAData.shared43++ParkAData.shared44)))) ((((ParkAData.shared45++ParkAData.shared46)++(ParkAData.shared47++ParkAData.shared48))++((ParkAData.shared49++ParkAData.shared50)++(ParkAData.shared51++ParkAData.shared52)))++(((ParkAData.shared53++ParkAData.shared54)++(ParkAData.shared55++ParkAData.shared56))++((ParkAData.shared57++ParkAData.shared58)++(ParkAData.shared59++ParkAData.shared60)))))).trans (append_right ((((ParkAData.shared0++(ParkAData.shared1++ParkAData.shared2))++((ParkAData.shared3++ParkAData.shared4)++(ParkAData.shared5++ParkAData.shared6)))++(((ParkAData.shared7++ParkAData.shared8)++(ParkAData.shared9++ParkAData.shared10))++((ParkAData.shared11++ParkAData.shared12)++(ParkAData.shared13++ParkAData.shared14))))++(((ParkAData.shared15++(ParkAData.shared16++ParkAData.shared17))++((ParkAData.shared18++ParkAData.shared19)++(ParkAData.shared20++ParkAData.shared21)))++(((ParkAData.shared22++ParkAData.shared23)++(ParkAData.shared24++ParkAData.shared25))++((ParkAData.shared26++ParkAData.shared27)++(ParkAData.shared28++ParkAData.shared29))))) ((((ParkAData.shared30++(ParkAData.shared31++ParkAData.shared32))++((ParkAData.shared33++ParkAData.shared34)++(ParkAData.shared35++ParkAData.shared36)))++(((ParkAData.shared37++ParkAData.shared38)++(ParkAData.shared39++ParkAData.shared40))++((ParkAData.shared41++ParkAData.shared42)++(ParkAData.shared43++ParkAData.shared44))))++((((ParkAData.shared45++ParkAData.shared46)++(ParkAData.shared47++ParkAData.shared48))++((ParkAData.shared49++ParkAData.shared50)++(ParkAData.shared51++ParkAData.shared52)))++(((ParkAData.shared53++ParkAData.shared54)++(ParkAData.shared55++ParkAData.shared56))++((ParkAData.shared57++ParkAData.shared58)++(ParkAData.shared59++ParkAData.shared60))))))).trans (append_left (((((ParkAData.shared0++(ParkAData.shared1++ParkAData.shared2))++((ParkAData.shared3++ParkAData.shared4)++(ParkAData.shared5++ParkAData.shared6)))++(((ParkAData.shared7++ParkAData.shared8)++(ParkAData.shared9++ParkAData.shared10))++((ParkAData.shared11++ParkAData.shared12)++(ParkAData.shared13++ParkAData.shared14))))++(((ParkAData.shared15++(ParkAData.shared16++ParkAData.shared17))++((ParkAData.shared18++ParkAData.shared19)++(ParkAData.shared20++ParkAData.shared21)))++(((ParkAData.shared22++ParkAData.shared23)++(ParkAData.shared24++ParkAData.shared25))++((ParkAData.shared26++ParkAData.shared27)++(ParkAData.shared28++ParkAData.shared29)))))++((((ParkAData.shared30++(ParkAData.shared31++ParkAData.shared32))++((ParkAData.shared33++ParkAData.shared34)++(ParkAData.shared35++ParkAData.shared36)))++(((ParkAData.shared37++ParkAData.shared38)++(ParkAData.shared39++ParkAData.shared40))++((ParkAData.shared41++ParkAData.shared42)++(ParkAData.shared43++ParkAData.shared44))))++((((ParkAData.shared45++ParkAData.shared46)++(ParkAData.shared47++ParkAData.shared48))++((ParkAData.shared49++ParkAData.shared50)++(ParkAData.shared51++ParkAData.shared52)))++(((ParkAData.shared53++ParkAData.shared54)++(ParkAData.shared55++ParkAData.shared56))++((ParkAData.shared57++ParkAData.shared58)++(ParkAData.shared59++ParkAData.shared60)))))) (((((ParkAData.shared61++(ParkAData.shared62++ParkAData.shared63))++((ParkAData.shared64++ParkAData.shared65)++(ParkAData.shared66++ParkAData.shared67)))++(((ParkAData.shared68++ParkAData.shared69)++(ParkAData.shared70++ParkAData.shared71))++((ParkAData.shared72++ParkAData.shared73)++(ParkAData.shared74++ParkAData.shared75))))++(((ParkAData.shared76++(ParkAData.shared77++ParkAData.shared78))++((ParkAData.shared79++ParkAData.shared80)++(ParkAData.shared81++ParkAData.shared82)))++(((ParkAData.shared83++ParkAData.shared84)++(ParkAData.shared85++ParkAData.shared86))++((ParkAData.shared87++ParkAData.shared88)++(ParkAData.shared89++ParkAData.shared90)))))++((((ParkAData.shared91++(ParkAData.shared92++ParkAData.shared93))++((ParkAData.shared94++ParkAData.shared95)++(ParkAData.shared96++ParkAData.shared97)))++(((ParkAData.shared98++ParkAData.shared99)++(ParkAData.shared100++ParkAData.shared101))++((ParkAData.shared102++ParkAData.shared103)++(ParkAData.shared104++ParkAData.shared105))))++((((ParkAData.shared106++ParkAData.shared107)++(ParkAData.shared108++ParkAData.shared109))++((ParkAData.shared110++ParkAData.shared111)++(ParkAData.shared112++ParkAData.shared113)))++(((ParkAData.shared114++ParkAData.shared115)++(ParkAData.shared116++ParkAData.shared117))++((ParkAData.shared118++ParkAData.shared1)++(ParkAData.shared2++ParkAData.shared119)))))))

theorem shared4_support : wires ParkAData.shared4⊆wires ParkAData.p0 := by
 change wires ParkAData.shared4⊆wires ((((((ParkAData.shared0++(ParkAData.shared1++ParkAData.shared2))++((ParkAData.shared3++ParkAData.shared4)++(ParkAData.shared5++ParkAData.shared6)))++(((ParkAData.shared7++ParkAData.shared8)++(ParkAData.shared9++ParkAData.shared10))++((ParkAData.shared11++ParkAData.shared12)++(ParkAData.shared13++ParkAData.shared14))))++(((ParkAData.shared15++(ParkAData.shared16++ParkAData.shared17))++((ParkAData.shared18++ParkAData.shared19)++(ParkAData.shared20++ParkAData.shared21)))++(((ParkAData.shared22++ParkAData.shared23)++(ParkAData.shared24++ParkAData.shared25))++((ParkAData.shared26++ParkAData.shared27)++(ParkAData.shared28++ParkAData.shared29)))))++((((ParkAData.shared30++(ParkAData.shared31++ParkAData.shared32))++((ParkAData.shared33++ParkAData.shared34)++(ParkAData.shared35++ParkAData.shared36)))++(((ParkAData.shared37++ParkAData.shared38)++(ParkAData.shared39++ParkAData.shared40))++((ParkAData.shared41++ParkAData.shared42)++(ParkAData.shared43++ParkAData.shared44))))++((((ParkAData.shared45++ParkAData.shared46)++(ParkAData.shared47++ParkAData.shared48))++((ParkAData.shared49++ParkAData.shared50)++(ParkAData.shared51++ParkAData.shared52)))++(((ParkAData.shared53++ParkAData.shared54)++(ParkAData.shared55++ParkAData.shared56))++((ParkAData.shared57++ParkAData.shared58)++(ParkAData.shared59++ParkAData.shared60))))))++(((((ParkAData.shared61++(ParkAData.shared62++ParkAData.shared63))++((ParkAData.shared64++ParkAData.shared65)++(ParkAData.shared66++ParkAData.shared67)))++(((ParkAData.shared68++ParkAData.shared69)++(ParkAData.shared70++ParkAData.shared71))++((ParkAData.shared72++ParkAData.shared73)++(ParkAData.shared74++ParkAData.shared75))))++(((ParkAData.shared76++(ParkAData.shared77++ParkAData.shared78))++((ParkAData.shared79++ParkAData.shared80)++(ParkAData.shared81++ParkAData.shared82)))++(((ParkAData.shared83++ParkAData.shared84)++(ParkAData.shared85++ParkAData.shared86))++((ParkAData.shared87++ParkAData.shared88)++(ParkAData.shared89++ParkAData.shared90)))))++((((ParkAData.shared91++(ParkAData.shared92++ParkAData.shared93))++((ParkAData.shared94++ParkAData.shared95)++(ParkAData.shared96++ParkAData.shared97)))++(((ParkAData.shared98++ParkAData.shared99)++(ParkAData.shared100++ParkAData.shared101))++((ParkAData.shared102++ParkAData.shared103)++(ParkAData.shared104++ParkAData.shared105))))++((((ParkAData.shared106++ParkAData.shared107)++(ParkAData.shared108++ParkAData.shared109))++((ParkAData.shared110++ParkAData.shared111)++(ParkAData.shared112++ParkAData.shared113)))++(((ParkAData.shared114++ParkAData.shared115)++(ParkAData.shared116++ParkAData.shared117))++((ParkAData.shared118++ParkAData.shared1)++(ParkAData.shared2++ParkAData.shared119)))))))
 exact ((((((((show wires ParkAData.shared4⊆wires ParkAData.shared4 from fun _ h=>h)).trans (append_right ParkAData.shared3 ParkAData.shared4)).trans (append_left (ParkAData.shared3++ParkAData.shared4) (ParkAData.shared5++ParkAData.shared6))).trans (append_right (ParkAData.shared0++(ParkAData.shared1++ParkAData.shared2)) ((ParkAData.shared3++ParkAData.shared4)++(ParkAData.shared5++ParkAData.shared6)))).trans (append_left ((ParkAData.shared0++(ParkAData.shared1++ParkAData.shared2))++((ParkAData.shared3++ParkAData.shared4)++(ParkAData.shared5++ParkAData.shared6))) (((ParkAData.shared7++ParkAData.shared8)++(ParkAData.shared9++ParkAData.shared10))++((ParkAData.shared11++ParkAData.shared12)++(ParkAData.shared13++ParkAData.shared14))))).trans (append_left (((ParkAData.shared0++(ParkAData.shared1++ParkAData.shared2))++((ParkAData.shared3++ParkAData.shared4)++(ParkAData.shared5++ParkAData.shared6)))++(((ParkAData.shared7++ParkAData.shared8)++(ParkAData.shared9++ParkAData.shared10))++((ParkAData.shared11++ParkAData.shared12)++(ParkAData.shared13++ParkAData.shared14)))) (((ParkAData.shared15++(ParkAData.shared16++ParkAData.shared17))++((ParkAData.shared18++ParkAData.shared19)++(ParkAData.shared20++ParkAData.shared21)))++(((ParkAData.shared22++ParkAData.shared23)++(ParkAData.shared24++ParkAData.shared25))++((ParkAData.shared26++ParkAData.shared27)++(ParkAData.shared28++ParkAData.shared29)))))).trans (append_left ((((ParkAData.shared0++(ParkAData.shared1++ParkAData.shared2))++((ParkAData.shared3++ParkAData.shared4)++(ParkAData.shared5++ParkAData.shared6)))++(((ParkAData.shared7++ParkAData.shared8)++(ParkAData.shared9++ParkAData.shared10))++((ParkAData.shared11++ParkAData.shared12)++(ParkAData.shared13++ParkAData.shared14))))++(((ParkAData.shared15++(ParkAData.shared16++ParkAData.shared17))++((ParkAData.shared18++ParkAData.shared19)++(ParkAData.shared20++ParkAData.shared21)))++(((ParkAData.shared22++ParkAData.shared23)++(ParkAData.shared24++ParkAData.shared25))++((ParkAData.shared26++ParkAData.shared27)++(ParkAData.shared28++ParkAData.shared29))))) ((((ParkAData.shared30++(ParkAData.shared31++ParkAData.shared32))++((ParkAData.shared33++ParkAData.shared34)++(ParkAData.shared35++ParkAData.shared36)))++(((ParkAData.shared37++ParkAData.shared38)++(ParkAData.shared39++ParkAData.shared40))++((ParkAData.shared41++ParkAData.shared42)++(ParkAData.shared43++ParkAData.shared44))))++((((ParkAData.shared45++ParkAData.shared46)++(ParkAData.shared47++ParkAData.shared48))++((ParkAData.shared49++ParkAData.shared50)++(ParkAData.shared51++ParkAData.shared52)))++(((ParkAData.shared53++ParkAData.shared54)++(ParkAData.shared55++ParkAData.shared56))++((ParkAData.shared57++ParkAData.shared58)++(ParkAData.shared59++ParkAData.shared60))))))).trans (append_left (((((ParkAData.shared0++(ParkAData.shared1++ParkAData.shared2))++((ParkAData.shared3++ParkAData.shared4)++(ParkAData.shared5++ParkAData.shared6)))++(((ParkAData.shared7++ParkAData.shared8)++(ParkAData.shared9++ParkAData.shared10))++((ParkAData.shared11++ParkAData.shared12)++(ParkAData.shared13++ParkAData.shared14))))++(((ParkAData.shared15++(ParkAData.shared16++ParkAData.shared17))++((ParkAData.shared18++ParkAData.shared19)++(ParkAData.shared20++ParkAData.shared21)))++(((ParkAData.shared22++ParkAData.shared23)++(ParkAData.shared24++ParkAData.shared25))++((ParkAData.shared26++ParkAData.shared27)++(ParkAData.shared28++ParkAData.shared29)))))++((((ParkAData.shared30++(ParkAData.shared31++ParkAData.shared32))++((ParkAData.shared33++ParkAData.shared34)++(ParkAData.shared35++ParkAData.shared36)))++(((ParkAData.shared37++ParkAData.shared38)++(ParkAData.shared39++ParkAData.shared40))++((ParkAData.shared41++ParkAData.shared42)++(ParkAData.shared43++ParkAData.shared44))))++((((ParkAData.shared45++ParkAData.shared46)++(ParkAData.shared47++ParkAData.shared48))++((ParkAData.shared49++ParkAData.shared50)++(ParkAData.shared51++ParkAData.shared52)))++(((ParkAData.shared53++ParkAData.shared54)++(ParkAData.shared55++ParkAData.shared56))++((ParkAData.shared57++ParkAData.shared58)++(ParkAData.shared59++ParkAData.shared60)))))) (((((ParkAData.shared61++(ParkAData.shared62++ParkAData.shared63))++((ParkAData.shared64++ParkAData.shared65)++(ParkAData.shared66++ParkAData.shared67)))++(((ParkAData.shared68++ParkAData.shared69)++(ParkAData.shared70++ParkAData.shared71))++((ParkAData.shared72++ParkAData.shared73)++(ParkAData.shared74++ParkAData.shared75))))++(((ParkAData.shared76++(ParkAData.shared77++ParkAData.shared78))++((ParkAData.shared79++ParkAData.shared80)++(ParkAData.shared81++ParkAData.shared82)))++(((ParkAData.shared83++ParkAData.shared84)++(ParkAData.shared85++ParkAData.shared86))++((ParkAData.shared87++ParkAData.shared88)++(ParkAData.shared89++ParkAData.shared90)))))++((((ParkAData.shared91++(ParkAData.shared92++ParkAData.shared93))++((ParkAData.shared94++ParkAData.shared95)++(ParkAData.shared96++ParkAData.shared97)))++(((ParkAData.shared98++ParkAData.shared99)++(ParkAData.shared100++ParkAData.shared101))++((ParkAData.shared102++ParkAData.shared103)++(ParkAData.shared104++ParkAData.shared105))))++((((ParkAData.shared106++ParkAData.shared107)++(ParkAData.shared108++ParkAData.shared109))++((ParkAData.shared110++ParkAData.shared111)++(ParkAData.shared112++ParkAData.shared113)))++(((ParkAData.shared114++ParkAData.shared115)++(ParkAData.shared116++ParkAData.shared117))++((ParkAData.shared118++ParkAData.shared1)++(ParkAData.shared2++ParkAData.shared119)))))))

theorem shared25_support : wires ParkAData.shared25⊆wires ParkAData.p0 := by
 change wires ParkAData.shared25⊆wires ((((((ParkAData.shared0++(ParkAData.shared1++ParkAData.shared2))++((ParkAData.shared3++ParkAData.shared4)++(ParkAData.shared5++ParkAData.shared6)))++(((ParkAData.shared7++ParkAData.shared8)++(ParkAData.shared9++ParkAData.shared10))++((ParkAData.shared11++ParkAData.shared12)++(ParkAData.shared13++ParkAData.shared14))))++(((ParkAData.shared15++(ParkAData.shared16++ParkAData.shared17))++((ParkAData.shared18++ParkAData.shared19)++(ParkAData.shared20++ParkAData.shared21)))++(((ParkAData.shared22++ParkAData.shared23)++(ParkAData.shared24++ParkAData.shared25))++((ParkAData.shared26++ParkAData.shared27)++(ParkAData.shared28++ParkAData.shared29)))))++((((ParkAData.shared30++(ParkAData.shared31++ParkAData.shared32))++((ParkAData.shared33++ParkAData.shared34)++(ParkAData.shared35++ParkAData.shared36)))++(((ParkAData.shared37++ParkAData.shared38)++(ParkAData.shared39++ParkAData.shared40))++((ParkAData.shared41++ParkAData.shared42)++(ParkAData.shared43++ParkAData.shared44))))++((((ParkAData.shared45++ParkAData.shared46)++(ParkAData.shared47++ParkAData.shared48))++((ParkAData.shared49++ParkAData.shared50)++(ParkAData.shared51++ParkAData.shared52)))++(((ParkAData.shared53++ParkAData.shared54)++(ParkAData.shared55++ParkAData.shared56))++((ParkAData.shared57++ParkAData.shared58)++(ParkAData.shared59++ParkAData.shared60))))))++(((((ParkAData.shared61++(ParkAData.shared62++ParkAData.shared63))++((ParkAData.shared64++ParkAData.shared65)++(ParkAData.shared66++ParkAData.shared67)))++(((ParkAData.shared68++ParkAData.shared69)++(ParkAData.shared70++ParkAData.shared71))++((ParkAData.shared72++ParkAData.shared73)++(ParkAData.shared74++ParkAData.shared75))))++(((ParkAData.shared76++(ParkAData.shared77++ParkAData.shared78))++((ParkAData.shared79++ParkAData.shared80)++(ParkAData.shared81++ParkAData.shared82)))++(((ParkAData.shared83++ParkAData.shared84)++(ParkAData.shared85++ParkAData.shared86))++((ParkAData.shared87++ParkAData.shared88)++(ParkAData.shared89++ParkAData.shared90)))))++((((ParkAData.shared91++(ParkAData.shared92++ParkAData.shared93))++((ParkAData.shared94++ParkAData.shared95)++(ParkAData.shared96++ParkAData.shared97)))++(((ParkAData.shared98++ParkAData.shared99)++(ParkAData.shared100++ParkAData.shared101))++((ParkAData.shared102++ParkAData.shared103)++(ParkAData.shared104++ParkAData.shared105))))++((((ParkAData.shared106++ParkAData.shared107)++(ParkAData.shared108++ParkAData.shared109))++((ParkAData.shared110++ParkAData.shared111)++(ParkAData.shared112++ParkAData.shared113)))++(((ParkAData.shared114++ParkAData.shared115)++(ParkAData.shared116++ParkAData.shared117))++((ParkAData.shared118++ParkAData.shared1)++(ParkAData.shared2++ParkAData.shared119)))))))
 exact ((((((((show wires ParkAData.shared25⊆wires ParkAData.shared25 from fun _ h=>h)).trans (append_right ParkAData.shared24 ParkAData.shared25)).trans (append_right (ParkAData.shared22++ParkAData.shared23) (ParkAData.shared24++ParkAData.shared25))).trans (append_left ((ParkAData.shared22++ParkAData.shared23)++(ParkAData.shared24++ParkAData.shared25)) ((ParkAData.shared26++ParkAData.shared27)++(ParkAData.shared28++ParkAData.shared29)))).trans (append_right ((ParkAData.shared15++(ParkAData.shared16++ParkAData.shared17))++((ParkAData.shared18++ParkAData.shared19)++(ParkAData.shared20++ParkAData.shared21))) (((ParkAData.shared22++ParkAData.shared23)++(ParkAData.shared24++ParkAData.shared25))++((ParkAData.shared26++ParkAData.shared27)++(ParkAData.shared28++ParkAData.shared29))))).trans (append_right (((ParkAData.shared0++(ParkAData.shared1++ParkAData.shared2))++((ParkAData.shared3++ParkAData.shared4)++(ParkAData.shared5++ParkAData.shared6)))++(((ParkAData.shared7++ParkAData.shared8)++(ParkAData.shared9++ParkAData.shared10))++((ParkAData.shared11++ParkAData.shared12)++(ParkAData.shared13++ParkAData.shared14)))) (((ParkAData.shared15++(ParkAData.shared16++ParkAData.shared17))++((ParkAData.shared18++ParkAData.shared19)++(ParkAData.shared20++ParkAData.shared21)))++(((ParkAData.shared22++ParkAData.shared23)++(ParkAData.shared24++ParkAData.shared25))++((ParkAData.shared26++ParkAData.shared27)++(ParkAData.shared28++ParkAData.shared29)))))).trans (append_left ((((ParkAData.shared0++(ParkAData.shared1++ParkAData.shared2))++((ParkAData.shared3++ParkAData.shared4)++(ParkAData.shared5++ParkAData.shared6)))++(((ParkAData.shared7++ParkAData.shared8)++(ParkAData.shared9++ParkAData.shared10))++((ParkAData.shared11++ParkAData.shared12)++(ParkAData.shared13++ParkAData.shared14))))++(((ParkAData.shared15++(ParkAData.shared16++ParkAData.shared17))++((ParkAData.shared18++ParkAData.shared19)++(ParkAData.shared20++ParkAData.shared21)))++(((ParkAData.shared22++ParkAData.shared23)++(ParkAData.shared24++ParkAData.shared25))++((ParkAData.shared26++ParkAData.shared27)++(ParkAData.shared28++ParkAData.shared29))))) ((((ParkAData.shared30++(ParkAData.shared31++ParkAData.shared32))++((ParkAData.shared33++ParkAData.shared34)++(ParkAData.shared35++ParkAData.shared36)))++(((ParkAData.shared37++ParkAData.shared38)++(ParkAData.shared39++ParkAData.shared40))++((ParkAData.shared41++ParkAData.shared42)++(ParkAData.shared43++ParkAData.shared44))))++((((ParkAData.shared45++ParkAData.shared46)++(ParkAData.shared47++ParkAData.shared48))++((ParkAData.shared49++ParkAData.shared50)++(ParkAData.shared51++ParkAData.shared52)))++(((ParkAData.shared53++ParkAData.shared54)++(ParkAData.shared55++ParkAData.shared56))++((ParkAData.shared57++ParkAData.shared58)++(ParkAData.shared59++ParkAData.shared60))))))).trans (append_left (((((ParkAData.shared0++(ParkAData.shared1++ParkAData.shared2))++((ParkAData.shared3++ParkAData.shared4)++(ParkAData.shared5++ParkAData.shared6)))++(((ParkAData.shared7++ParkAData.shared8)++(ParkAData.shared9++ParkAData.shared10))++((ParkAData.shared11++ParkAData.shared12)++(ParkAData.shared13++ParkAData.shared14))))++(((ParkAData.shared15++(ParkAData.shared16++ParkAData.shared17))++((ParkAData.shared18++ParkAData.shared19)++(ParkAData.shared20++ParkAData.shared21)))++(((ParkAData.shared22++ParkAData.shared23)++(ParkAData.shared24++ParkAData.shared25))++((ParkAData.shared26++ParkAData.shared27)++(ParkAData.shared28++ParkAData.shared29)))))++((((ParkAData.shared30++(ParkAData.shared31++ParkAData.shared32))++((ParkAData.shared33++ParkAData.shared34)++(ParkAData.shared35++ParkAData.shared36)))++(((ParkAData.shared37++ParkAData.shared38)++(ParkAData.shared39++ParkAData.shared40))++((ParkAData.shared41++ParkAData.shared42)++(ParkAData.shared43++ParkAData.shared44))))++((((ParkAData.shared45++ParkAData.shared46)++(ParkAData.shared47++ParkAData.shared48))++((ParkAData.shared49++ParkAData.shared50)++(ParkAData.shared51++ParkAData.shared52)))++(((ParkAData.shared53++ParkAData.shared54)++(ParkAData.shared55++ParkAData.shared56))++((ParkAData.shared57++ParkAData.shared58)++(ParkAData.shared59++ParkAData.shared60)))))) (((((ParkAData.shared61++(ParkAData.shared62++ParkAData.shared63))++((ParkAData.shared64++ParkAData.shared65)++(ParkAData.shared66++ParkAData.shared67)))++(((ParkAData.shared68++ParkAData.shared69)++(ParkAData.shared70++ParkAData.shared71))++((ParkAData.shared72++ParkAData.shared73)++(ParkAData.shared74++ParkAData.shared75))))++(((ParkAData.shared76++(ParkAData.shared77++ParkAData.shared78))++((ParkAData.shared79++ParkAData.shared80)++(ParkAData.shared81++ParkAData.shared82)))++(((ParkAData.shared83++ParkAData.shared84)++(ParkAData.shared85++ParkAData.shared86))++((ParkAData.shared87++ParkAData.shared88)++(ParkAData.shared89++ParkAData.shared90)))))++((((ParkAData.shared91++(ParkAData.shared92++ParkAData.shared93))++((ParkAData.shared94++ParkAData.shared95)++(ParkAData.shared96++ParkAData.shared97)))++(((ParkAData.shared98++ParkAData.shared99)++(ParkAData.shared100++ParkAData.shared101))++((ParkAData.shared102++ParkAData.shared103)++(ParkAData.shared104++ParkAData.shared105))))++((((ParkAData.shared106++ParkAData.shared107)++(ParkAData.shared108++ParkAData.shared109))++((ParkAData.shared110++ParkAData.shared111)++(ParkAData.shared112++ParkAData.shared113)))++(((ParkAData.shared114++ParkAData.shared115)++(ParkAData.shared116++ParkAData.shared117))++((ParkAData.shared118++ParkAData.shared1)++(ParkAData.shared2++ParkAData.shared119)))))))

theorem shared45_support : wires ParkAData.shared45⊆wires ParkAData.p0 := by
 change wires ParkAData.shared45⊆wires ((((((ParkAData.shared0++(ParkAData.shared1++ParkAData.shared2))++((ParkAData.shared3++ParkAData.shared4)++(ParkAData.shared5++ParkAData.shared6)))++(((ParkAData.shared7++ParkAData.shared8)++(ParkAData.shared9++ParkAData.shared10))++((ParkAData.shared11++ParkAData.shared12)++(ParkAData.shared13++ParkAData.shared14))))++(((ParkAData.shared15++(ParkAData.shared16++ParkAData.shared17))++((ParkAData.shared18++ParkAData.shared19)++(ParkAData.shared20++ParkAData.shared21)))++(((ParkAData.shared22++ParkAData.shared23)++(ParkAData.shared24++ParkAData.shared25))++((ParkAData.shared26++ParkAData.shared27)++(ParkAData.shared28++ParkAData.shared29)))))++((((ParkAData.shared30++(ParkAData.shared31++ParkAData.shared32))++((ParkAData.shared33++ParkAData.shared34)++(ParkAData.shared35++ParkAData.shared36)))++(((ParkAData.shared37++ParkAData.shared38)++(ParkAData.shared39++ParkAData.shared40))++((ParkAData.shared41++ParkAData.shared42)++(ParkAData.shared43++ParkAData.shared44))))++((((ParkAData.shared45++ParkAData.shared46)++(ParkAData.shared47++ParkAData.shared48))++((ParkAData.shared49++ParkAData.shared50)++(ParkAData.shared51++ParkAData.shared52)))++(((ParkAData.shared53++ParkAData.shared54)++(ParkAData.shared55++ParkAData.shared56))++((ParkAData.shared57++ParkAData.shared58)++(ParkAData.shared59++ParkAData.shared60))))))++(((((ParkAData.shared61++(ParkAData.shared62++ParkAData.shared63))++((ParkAData.shared64++ParkAData.shared65)++(ParkAData.shared66++ParkAData.shared67)))++(((ParkAData.shared68++ParkAData.shared69)++(ParkAData.shared70++ParkAData.shared71))++((ParkAData.shared72++ParkAData.shared73)++(ParkAData.shared74++ParkAData.shared75))))++(((ParkAData.shared76++(ParkAData.shared77++ParkAData.shared78))++((ParkAData.shared79++ParkAData.shared80)++(ParkAData.shared81++ParkAData.shared82)))++(((ParkAData.shared83++ParkAData.shared84)++(ParkAData.shared85++ParkAData.shared86))++((ParkAData.shared87++ParkAData.shared88)++(ParkAData.shared89++ParkAData.shared90)))))++((((ParkAData.shared91++(ParkAData.shared92++ParkAData.shared93))++((ParkAData.shared94++ParkAData.shared95)++(ParkAData.shared96++ParkAData.shared97)))++(((ParkAData.shared98++ParkAData.shared99)++(ParkAData.shared100++ParkAData.shared101))++((ParkAData.shared102++ParkAData.shared103)++(ParkAData.shared104++ParkAData.shared105))))++((((ParkAData.shared106++ParkAData.shared107)++(ParkAData.shared108++ParkAData.shared109))++((ParkAData.shared110++ParkAData.shared111)++(ParkAData.shared112++ParkAData.shared113)))++(((ParkAData.shared114++ParkAData.shared115)++(ParkAData.shared116++ParkAData.shared117))++((ParkAData.shared118++ParkAData.shared1)++(ParkAData.shared2++ParkAData.shared119)))))))
 exact ((((((((show wires ParkAData.shared45⊆wires ParkAData.shared45 from fun _ h=>h)).trans (append_left ParkAData.shared45 ParkAData.shared46)).trans (append_left (ParkAData.shared45++ParkAData.shared46) (ParkAData.shared47++ParkAData.shared48))).trans (append_left ((ParkAData.shared45++ParkAData.shared46)++(ParkAData.shared47++ParkAData.shared48)) ((ParkAData.shared49++ParkAData.shared50)++(ParkAData.shared51++ParkAData.shared52)))).trans (append_left (((ParkAData.shared45++ParkAData.shared46)++(ParkAData.shared47++ParkAData.shared48))++((ParkAData.shared49++ParkAData.shared50)++(ParkAData.shared51++ParkAData.shared52))) (((ParkAData.shared53++ParkAData.shared54)++(ParkAData.shared55++ParkAData.shared56))++((ParkAData.shared57++ParkAData.shared58)++(ParkAData.shared59++ParkAData.shared60))))).trans (append_right (((ParkAData.shared30++(ParkAData.shared31++ParkAData.shared32))++((ParkAData.shared33++ParkAData.shared34)++(ParkAData.shared35++ParkAData.shared36)))++(((ParkAData.shared37++ParkAData.shared38)++(ParkAData.shared39++ParkAData.shared40))++((ParkAData.shared41++ParkAData.shared42)++(ParkAData.shared43++ParkAData.shared44)))) ((((ParkAData.shared45++ParkAData.shared46)++(ParkAData.shared47++ParkAData.shared48))++((ParkAData.shared49++ParkAData.shared50)++(ParkAData.shared51++ParkAData.shared52)))++(((ParkAData.shared53++ParkAData.shared54)++(ParkAData.shared55++ParkAData.shared56))++((ParkAData.shared57++ParkAData.shared58)++(ParkAData.shared59++ParkAData.shared60)))))).trans (append_right ((((ParkAData.shared0++(ParkAData.shared1++ParkAData.shared2))++((ParkAData.shared3++ParkAData.shared4)++(ParkAData.shared5++ParkAData.shared6)))++(((ParkAData.shared7++ParkAData.shared8)++(ParkAData.shared9++ParkAData.shared10))++((ParkAData.shared11++ParkAData.shared12)++(ParkAData.shared13++ParkAData.shared14))))++(((ParkAData.shared15++(ParkAData.shared16++ParkAData.shared17))++((ParkAData.shared18++ParkAData.shared19)++(ParkAData.shared20++ParkAData.shared21)))++(((ParkAData.shared22++ParkAData.shared23)++(ParkAData.shared24++ParkAData.shared25))++((ParkAData.shared26++ParkAData.shared27)++(ParkAData.shared28++ParkAData.shared29))))) ((((ParkAData.shared30++(ParkAData.shared31++ParkAData.shared32))++((ParkAData.shared33++ParkAData.shared34)++(ParkAData.shared35++ParkAData.shared36)))++(((ParkAData.shared37++ParkAData.shared38)++(ParkAData.shared39++ParkAData.shared40))++((ParkAData.shared41++ParkAData.shared42)++(ParkAData.shared43++ParkAData.shared44))))++((((ParkAData.shared45++ParkAData.shared46)++(ParkAData.shared47++ParkAData.shared48))++((ParkAData.shared49++ParkAData.shared50)++(ParkAData.shared51++ParkAData.shared52)))++(((ParkAData.shared53++ParkAData.shared54)++(ParkAData.shared55++ParkAData.shared56))++((ParkAData.shared57++ParkAData.shared58)++(ParkAData.shared59++ParkAData.shared60))))))).trans (append_left (((((ParkAData.shared0++(ParkAData.shared1++ParkAData.shared2))++((ParkAData.shared3++ParkAData.shared4)++(ParkAData.shared5++ParkAData.shared6)))++(((ParkAData.shared7++ParkAData.shared8)++(ParkAData.shared9++ParkAData.shared10))++((ParkAData.shared11++ParkAData.shared12)++(ParkAData.shared13++ParkAData.shared14))))++(((ParkAData.shared15++(ParkAData.shared16++ParkAData.shared17))++((ParkAData.shared18++ParkAData.shared19)++(ParkAData.shared20++ParkAData.shared21)))++(((ParkAData.shared22++ParkAData.shared23)++(ParkAData.shared24++ParkAData.shared25))++((ParkAData.shared26++ParkAData.shared27)++(ParkAData.shared28++ParkAData.shared29)))))++((((ParkAData.shared30++(ParkAData.shared31++ParkAData.shared32))++((ParkAData.shared33++ParkAData.shared34)++(ParkAData.shared35++ParkAData.shared36)))++(((ParkAData.shared37++ParkAData.shared38)++(ParkAData.shared39++ParkAData.shared40))++((ParkAData.shared41++ParkAData.shared42)++(ParkAData.shared43++ParkAData.shared44))))++((((ParkAData.shared45++ParkAData.shared46)++(ParkAData.shared47++ParkAData.shared48))++((ParkAData.shared49++ParkAData.shared50)++(ParkAData.shared51++ParkAData.shared52)))++(((ParkAData.shared53++ParkAData.shared54)++(ParkAData.shared55++ParkAData.shared56))++((ParkAData.shared57++ParkAData.shared58)++(ParkAData.shared59++ParkAData.shared60)))))) (((((ParkAData.shared61++(ParkAData.shared62++ParkAData.shared63))++((ParkAData.shared64++ParkAData.shared65)++(ParkAData.shared66++ParkAData.shared67)))++(((ParkAData.shared68++ParkAData.shared69)++(ParkAData.shared70++ParkAData.shared71))++((ParkAData.shared72++ParkAData.shared73)++(ParkAData.shared74++ParkAData.shared75))))++(((ParkAData.shared76++(ParkAData.shared77++ParkAData.shared78))++((ParkAData.shared79++ParkAData.shared80)++(ParkAData.shared81++ParkAData.shared82)))++(((ParkAData.shared83++ParkAData.shared84)++(ParkAData.shared85++ParkAData.shared86))++((ParkAData.shared87++ParkAData.shared88)++(ParkAData.shared89++ParkAData.shared90)))))++((((ParkAData.shared91++(ParkAData.shared92++ParkAData.shared93))++((ParkAData.shared94++ParkAData.shared95)++(ParkAData.shared96++ParkAData.shared97)))++(((ParkAData.shared98++ParkAData.shared99)++(ParkAData.shared100++ParkAData.shared101))++((ParkAData.shared102++ParkAData.shared103)++(ParkAData.shared104++ParkAData.shared105))))++((((ParkAData.shared106++ParkAData.shared107)++(ParkAData.shared108++ParkAData.shared109))++((ParkAData.shared110++ParkAData.shared111)++(ParkAData.shared112++ParkAData.shared113)))++(((ParkAData.shared114++ParkAData.shared115)++(ParkAData.shared116++ParkAData.shared117))++((ParkAData.shared118++ParkAData.shared1)++(ParkAData.shared2++ParkAData.shared119)))))))

theorem shared38_support : wires ParkAData.shared38⊆wires ParkAData.p0 := by
 change wires ParkAData.shared38⊆wires ((((((ParkAData.shared0++(ParkAData.shared1++ParkAData.shared2))++((ParkAData.shared3++ParkAData.shared4)++(ParkAData.shared5++ParkAData.shared6)))++(((ParkAData.shared7++ParkAData.shared8)++(ParkAData.shared9++ParkAData.shared10))++((ParkAData.shared11++ParkAData.shared12)++(ParkAData.shared13++ParkAData.shared14))))++(((ParkAData.shared15++(ParkAData.shared16++ParkAData.shared17))++((ParkAData.shared18++ParkAData.shared19)++(ParkAData.shared20++ParkAData.shared21)))++(((ParkAData.shared22++ParkAData.shared23)++(ParkAData.shared24++ParkAData.shared25))++((ParkAData.shared26++ParkAData.shared27)++(ParkAData.shared28++ParkAData.shared29)))))++((((ParkAData.shared30++(ParkAData.shared31++ParkAData.shared32))++((ParkAData.shared33++ParkAData.shared34)++(ParkAData.shared35++ParkAData.shared36)))++(((ParkAData.shared37++ParkAData.shared38)++(ParkAData.shared39++ParkAData.shared40))++((ParkAData.shared41++ParkAData.shared42)++(ParkAData.shared43++ParkAData.shared44))))++((((ParkAData.shared45++ParkAData.shared46)++(ParkAData.shared47++ParkAData.shared48))++((ParkAData.shared49++ParkAData.shared50)++(ParkAData.shared51++ParkAData.shared52)))++(((ParkAData.shared53++ParkAData.shared54)++(ParkAData.shared55++ParkAData.shared56))++((ParkAData.shared57++ParkAData.shared58)++(ParkAData.shared59++ParkAData.shared60))))))++(((((ParkAData.shared61++(ParkAData.shared62++ParkAData.shared63))++((ParkAData.shared64++ParkAData.shared65)++(ParkAData.shared66++ParkAData.shared67)))++(((ParkAData.shared68++ParkAData.shared69)++(ParkAData.shared70++ParkAData.shared71))++((ParkAData.shared72++ParkAData.shared73)++(ParkAData.shared74++ParkAData.shared75))))++(((ParkAData.shared76++(ParkAData.shared77++ParkAData.shared78))++((ParkAData.shared79++ParkAData.shared80)++(ParkAData.shared81++ParkAData.shared82)))++(((ParkAData.shared83++ParkAData.shared84)++(ParkAData.shared85++ParkAData.shared86))++((ParkAData.shared87++ParkAData.shared88)++(ParkAData.shared89++ParkAData.shared90)))))++((((ParkAData.shared91++(ParkAData.shared92++ParkAData.shared93))++((ParkAData.shared94++ParkAData.shared95)++(ParkAData.shared96++ParkAData.shared97)))++(((ParkAData.shared98++ParkAData.shared99)++(ParkAData.shared100++ParkAData.shared101))++((ParkAData.shared102++ParkAData.shared103)++(ParkAData.shared104++ParkAData.shared105))))++((((ParkAData.shared106++ParkAData.shared107)++(ParkAData.shared108++ParkAData.shared109))++((ParkAData.shared110++ParkAData.shared111)++(ParkAData.shared112++ParkAData.shared113)))++(((ParkAData.shared114++ParkAData.shared115)++(ParkAData.shared116++ParkAData.shared117))++((ParkAData.shared118++ParkAData.shared1)++(ParkAData.shared2++ParkAData.shared119)))))))
 exact ((((((((show wires ParkAData.shared38⊆wires ParkAData.shared38 from fun _ h=>h)).trans (append_right ParkAData.shared37 ParkAData.shared38)).trans (append_left (ParkAData.shared37++ParkAData.shared38) (ParkAData.shared39++ParkAData.shared40))).trans (append_left ((ParkAData.shared37++ParkAData.shared38)++(ParkAData.shared39++ParkAData.shared40)) ((ParkAData.shared41++ParkAData.shared42)++(ParkAData.shared43++ParkAData.shared44)))).trans (append_right ((ParkAData.shared30++(ParkAData.shared31++ParkAData.shared32))++((ParkAData.shared33++ParkAData.shared34)++(ParkAData.shared35++ParkAData.shared36))) (((ParkAData.shared37++ParkAData.shared38)++(ParkAData.shared39++ParkAData.shared40))++((ParkAData.shared41++ParkAData.shared42)++(ParkAData.shared43++ParkAData.shared44))))).trans (append_left (((ParkAData.shared30++(ParkAData.shared31++ParkAData.shared32))++((ParkAData.shared33++ParkAData.shared34)++(ParkAData.shared35++ParkAData.shared36)))++(((ParkAData.shared37++ParkAData.shared38)++(ParkAData.shared39++ParkAData.shared40))++((ParkAData.shared41++ParkAData.shared42)++(ParkAData.shared43++ParkAData.shared44)))) ((((ParkAData.shared45++ParkAData.shared46)++(ParkAData.shared47++ParkAData.shared48))++((ParkAData.shared49++ParkAData.shared50)++(ParkAData.shared51++ParkAData.shared52)))++(((ParkAData.shared53++ParkAData.shared54)++(ParkAData.shared55++ParkAData.shared56))++((ParkAData.shared57++ParkAData.shared58)++(ParkAData.shared59++ParkAData.shared60)))))).trans (append_right ((((ParkAData.shared0++(ParkAData.shared1++ParkAData.shared2))++((ParkAData.shared3++ParkAData.shared4)++(ParkAData.shared5++ParkAData.shared6)))++(((ParkAData.shared7++ParkAData.shared8)++(ParkAData.shared9++ParkAData.shared10))++((ParkAData.shared11++ParkAData.shared12)++(ParkAData.shared13++ParkAData.shared14))))++(((ParkAData.shared15++(ParkAData.shared16++ParkAData.shared17))++((ParkAData.shared18++ParkAData.shared19)++(ParkAData.shared20++ParkAData.shared21)))++(((ParkAData.shared22++ParkAData.shared23)++(ParkAData.shared24++ParkAData.shared25))++((ParkAData.shared26++ParkAData.shared27)++(ParkAData.shared28++ParkAData.shared29))))) ((((ParkAData.shared30++(ParkAData.shared31++ParkAData.shared32))++((ParkAData.shared33++ParkAData.shared34)++(ParkAData.shared35++ParkAData.shared36)))++(((ParkAData.shared37++ParkAData.shared38)++(ParkAData.shared39++ParkAData.shared40))++((ParkAData.shared41++ParkAData.shared42)++(ParkAData.shared43++ParkAData.shared44))))++((((ParkAData.shared45++ParkAData.shared46)++(ParkAData.shared47++ParkAData.shared48))++((ParkAData.shared49++ParkAData.shared50)++(ParkAData.shared51++ParkAData.shared52)))++(((ParkAData.shared53++ParkAData.shared54)++(ParkAData.shared55++ParkAData.shared56))++((ParkAData.shared57++ParkAData.shared58)++(ParkAData.shared59++ParkAData.shared60))))))).trans (append_left (((((ParkAData.shared0++(ParkAData.shared1++ParkAData.shared2))++((ParkAData.shared3++ParkAData.shared4)++(ParkAData.shared5++ParkAData.shared6)))++(((ParkAData.shared7++ParkAData.shared8)++(ParkAData.shared9++ParkAData.shared10))++((ParkAData.shared11++ParkAData.shared12)++(ParkAData.shared13++ParkAData.shared14))))++(((ParkAData.shared15++(ParkAData.shared16++ParkAData.shared17))++((ParkAData.shared18++ParkAData.shared19)++(ParkAData.shared20++ParkAData.shared21)))++(((ParkAData.shared22++ParkAData.shared23)++(ParkAData.shared24++ParkAData.shared25))++((ParkAData.shared26++ParkAData.shared27)++(ParkAData.shared28++ParkAData.shared29)))))++((((ParkAData.shared30++(ParkAData.shared31++ParkAData.shared32))++((ParkAData.shared33++ParkAData.shared34)++(ParkAData.shared35++ParkAData.shared36)))++(((ParkAData.shared37++ParkAData.shared38)++(ParkAData.shared39++ParkAData.shared40))++((ParkAData.shared41++ParkAData.shared42)++(ParkAData.shared43++ParkAData.shared44))))++((((ParkAData.shared45++ParkAData.shared46)++(ParkAData.shared47++ParkAData.shared48))++((ParkAData.shared49++ParkAData.shared50)++(ParkAData.shared51++ParkAData.shared52)))++(((ParkAData.shared53++ParkAData.shared54)++(ParkAData.shared55++ParkAData.shared56))++((ParkAData.shared57++ParkAData.shared58)++(ParkAData.shared59++ParkAData.shared60)))))) (((((ParkAData.shared61++(ParkAData.shared62++ParkAData.shared63))++((ParkAData.shared64++ParkAData.shared65)++(ParkAData.shared66++ParkAData.shared67)))++(((ParkAData.shared68++ParkAData.shared69)++(ParkAData.shared70++ParkAData.shared71))++((ParkAData.shared72++ParkAData.shared73)++(ParkAData.shared74++ParkAData.shared75))))++(((ParkAData.shared76++(ParkAData.shared77++ParkAData.shared78))++((ParkAData.shared79++ParkAData.shared80)++(ParkAData.shared81++ParkAData.shared82)))++(((ParkAData.shared83++ParkAData.shared84)++(ParkAData.shared85++ParkAData.shared86))++((ParkAData.shared87++ParkAData.shared88)++(ParkAData.shared89++ParkAData.shared90)))))++((((ParkAData.shared91++(ParkAData.shared92++ParkAData.shared93))++((ParkAData.shared94++ParkAData.shared95)++(ParkAData.shared96++ParkAData.shared97)))++(((ParkAData.shared98++ParkAData.shared99)++(ParkAData.shared100++ParkAData.shared101))++((ParkAData.shared102++ParkAData.shared103)++(ParkAData.shared104++ParkAData.shared105))))++((((ParkAData.shared106++ParkAData.shared107)++(ParkAData.shared108++ParkAData.shared109))++((ParkAData.shared110++ParkAData.shared111)++(ParkAData.shared112++ParkAData.shared113)))++(((ParkAData.shared114++ParkAData.shared115)++(ParkAData.shared116++ParkAData.shared117))++((ParkAData.shared118++ParkAData.shared1)++(ParkAData.shared2++ParkAData.shared119)))))))

theorem shared106_support : wires ParkAData.shared106⊆wires ParkAData.p0 := by
 change wires ParkAData.shared106⊆wires ((((((ParkAData.shared0++(ParkAData.shared1++ParkAData.shared2))++((ParkAData.shared3++ParkAData.shared4)++(ParkAData.shared5++ParkAData.shared6)))++(((ParkAData.shared7++ParkAData.shared8)++(ParkAData.shared9++ParkAData.shared10))++((ParkAData.shared11++ParkAData.shared12)++(ParkAData.shared13++ParkAData.shared14))))++(((ParkAData.shared15++(ParkAData.shared16++ParkAData.shared17))++((ParkAData.shared18++ParkAData.shared19)++(ParkAData.shared20++ParkAData.shared21)))++(((ParkAData.shared22++ParkAData.shared23)++(ParkAData.shared24++ParkAData.shared25))++((ParkAData.shared26++ParkAData.shared27)++(ParkAData.shared28++ParkAData.shared29)))))++((((ParkAData.shared30++(ParkAData.shared31++ParkAData.shared32))++((ParkAData.shared33++ParkAData.shared34)++(ParkAData.shared35++ParkAData.shared36)))++(((ParkAData.shared37++ParkAData.shared38)++(ParkAData.shared39++ParkAData.shared40))++((ParkAData.shared41++ParkAData.shared42)++(ParkAData.shared43++ParkAData.shared44))))++((((ParkAData.shared45++ParkAData.shared46)++(ParkAData.shared47++ParkAData.shared48))++((ParkAData.shared49++ParkAData.shared50)++(ParkAData.shared51++ParkAData.shared52)))++(((ParkAData.shared53++ParkAData.shared54)++(ParkAData.shared55++ParkAData.shared56))++((ParkAData.shared57++ParkAData.shared58)++(ParkAData.shared59++ParkAData.shared60))))))++(((((ParkAData.shared61++(ParkAData.shared62++ParkAData.shared63))++((ParkAData.shared64++ParkAData.shared65)++(ParkAData.shared66++ParkAData.shared67)))++(((ParkAData.shared68++ParkAData.shared69)++(ParkAData.shared70++ParkAData.shared71))++((ParkAData.shared72++ParkAData.shared73)++(ParkAData.shared74++ParkAData.shared75))))++(((ParkAData.shared76++(ParkAData.shared77++ParkAData.shared78))++((ParkAData.shared79++ParkAData.shared80)++(ParkAData.shared81++ParkAData.shared82)))++(((ParkAData.shared83++ParkAData.shared84)++(ParkAData.shared85++ParkAData.shared86))++((ParkAData.shared87++ParkAData.shared88)++(ParkAData.shared89++ParkAData.shared90)))))++((((ParkAData.shared91++(ParkAData.shared92++ParkAData.shared93))++((ParkAData.shared94++ParkAData.shared95)++(ParkAData.shared96++ParkAData.shared97)))++(((ParkAData.shared98++ParkAData.shared99)++(ParkAData.shared100++ParkAData.shared101))++((ParkAData.shared102++ParkAData.shared103)++(ParkAData.shared104++ParkAData.shared105))))++((((ParkAData.shared106++ParkAData.shared107)++(ParkAData.shared108++ParkAData.shared109))++((ParkAData.shared110++ParkAData.shared111)++(ParkAData.shared112++ParkAData.shared113)))++(((ParkAData.shared114++ParkAData.shared115)++(ParkAData.shared116++ParkAData.shared117))++((ParkAData.shared118++ParkAData.shared1)++(ParkAData.shared2++ParkAData.shared119)))))))
 exact ((((((((show wires ParkAData.shared106⊆wires ParkAData.shared106 from fun _ h=>h)).trans (append_left ParkAData.shared106 ParkAData.shared107)).trans (append_left (ParkAData.shared106++ParkAData.shared107) (ParkAData.shared108++ParkAData.shared109))).trans (append_left ((ParkAData.shared106++ParkAData.shared107)++(ParkAData.shared108++ParkAData.shared109)) ((ParkAData.shared110++ParkAData.shared111)++(ParkAData.shared112++ParkAData.shared113)))).trans (append_left (((ParkAData.shared106++ParkAData.shared107)++(ParkAData.shared108++ParkAData.shared109))++((ParkAData.shared110++ParkAData.shared111)++(ParkAData.shared112++ParkAData.shared113))) (((ParkAData.shared114++ParkAData.shared115)++(ParkAData.shared116++ParkAData.shared117))++((ParkAData.shared118++ParkAData.shared1)++(ParkAData.shared2++ParkAData.shared119))))).trans (append_right (((ParkAData.shared91++(ParkAData.shared92++ParkAData.shared93))++((ParkAData.shared94++ParkAData.shared95)++(ParkAData.shared96++ParkAData.shared97)))++(((ParkAData.shared98++ParkAData.shared99)++(ParkAData.shared100++ParkAData.shared101))++((ParkAData.shared102++ParkAData.shared103)++(ParkAData.shared104++ParkAData.shared105)))) ((((ParkAData.shared106++ParkAData.shared107)++(ParkAData.shared108++ParkAData.shared109))++((ParkAData.shared110++ParkAData.shared111)++(ParkAData.shared112++ParkAData.shared113)))++(((ParkAData.shared114++ParkAData.shared115)++(ParkAData.shared116++ParkAData.shared117))++((ParkAData.shared118++ParkAData.shared1)++(ParkAData.shared2++ParkAData.shared119)))))).trans (append_right ((((ParkAData.shared61++(ParkAData.shared62++ParkAData.shared63))++((ParkAData.shared64++ParkAData.shared65)++(ParkAData.shared66++ParkAData.shared67)))++(((ParkAData.shared68++ParkAData.shared69)++(ParkAData.shared70++ParkAData.shared71))++((ParkAData.shared72++ParkAData.shared73)++(ParkAData.shared74++ParkAData.shared75))))++(((ParkAData.shared76++(ParkAData.shared77++ParkAData.shared78))++((ParkAData.shared79++ParkAData.shared80)++(ParkAData.shared81++ParkAData.shared82)))++(((ParkAData.shared83++ParkAData.shared84)++(ParkAData.shared85++ParkAData.shared86))++((ParkAData.shared87++ParkAData.shared88)++(ParkAData.shared89++ParkAData.shared90))))) ((((ParkAData.shared91++(ParkAData.shared92++ParkAData.shared93))++((ParkAData.shared94++ParkAData.shared95)++(ParkAData.shared96++ParkAData.shared97)))++(((ParkAData.shared98++ParkAData.shared99)++(ParkAData.shared100++ParkAData.shared101))++((ParkAData.shared102++ParkAData.shared103)++(ParkAData.shared104++ParkAData.shared105))))++((((ParkAData.shared106++ParkAData.shared107)++(ParkAData.shared108++ParkAData.shared109))++((ParkAData.shared110++ParkAData.shared111)++(ParkAData.shared112++ParkAData.shared113)))++(((ParkAData.shared114++ParkAData.shared115)++(ParkAData.shared116++ParkAData.shared117))++((ParkAData.shared118++ParkAData.shared1)++(ParkAData.shared2++ParkAData.shared119))))))).trans (append_right (((((ParkAData.shared0++(ParkAData.shared1++ParkAData.shared2))++((ParkAData.shared3++ParkAData.shared4)++(ParkAData.shared5++ParkAData.shared6)))++(((ParkAData.shared7++ParkAData.shared8)++(ParkAData.shared9++ParkAData.shared10))++((ParkAData.shared11++ParkAData.shared12)++(ParkAData.shared13++ParkAData.shared14))))++(((ParkAData.shared15++(ParkAData.shared16++ParkAData.shared17))++((ParkAData.shared18++ParkAData.shared19)++(ParkAData.shared20++ParkAData.shared21)))++(((ParkAData.shared22++ParkAData.shared23)++(ParkAData.shared24++ParkAData.shared25))++((ParkAData.shared26++ParkAData.shared27)++(ParkAData.shared28++ParkAData.shared29)))))++((((ParkAData.shared30++(ParkAData.shared31++ParkAData.shared32))++((ParkAData.shared33++ParkAData.shared34)++(ParkAData.shared35++ParkAData.shared36)))++(((ParkAData.shared37++ParkAData.shared38)++(ParkAData.shared39++ParkAData.shared40))++((ParkAData.shared41++ParkAData.shared42)++(ParkAData.shared43++ParkAData.shared44))))++((((ParkAData.shared45++ParkAData.shared46)++(ParkAData.shared47++ParkAData.shared48))++((ParkAData.shared49++ParkAData.shared50)++(ParkAData.shared51++ParkAData.shared52)))++(((ParkAData.shared53++ParkAData.shared54)++(ParkAData.shared55++ParkAData.shared56))++((ParkAData.shared57++ParkAData.shared58)++(ParkAData.shared59++ParkAData.shared60)))))) (((((ParkAData.shared61++(ParkAData.shared62++ParkAData.shared63))++((ParkAData.shared64++ParkAData.shared65)++(ParkAData.shared66++ParkAData.shared67)))++(((ParkAData.shared68++ParkAData.shared69)++(ParkAData.shared70++ParkAData.shared71))++((ParkAData.shared72++ParkAData.shared73)++(ParkAData.shared74++ParkAData.shared75))))++(((ParkAData.shared76++(ParkAData.shared77++ParkAData.shared78))++((ParkAData.shared79++ParkAData.shared80)++(ParkAData.shared81++ParkAData.shared82)))++(((ParkAData.shared83++ParkAData.shared84)++(ParkAData.shared85++ParkAData.shared86))++((ParkAData.shared87++ParkAData.shared88)++(ParkAData.shared89++ParkAData.shared90)))))++((((ParkAData.shared91++(ParkAData.shared92++ParkAData.shared93))++((ParkAData.shared94++ParkAData.shared95)++(ParkAData.shared96++ParkAData.shared97)))++(((ParkAData.shared98++ParkAData.shared99)++(ParkAData.shared100++ParkAData.shared101))++((ParkAData.shared102++ParkAData.shared103)++(ParkAData.shared104++ParkAData.shared105))))++((((ParkAData.shared106++ParkAData.shared107)++(ParkAData.shared108++ParkAData.shared109))++((ParkAData.shared110++ParkAData.shared111)++(ParkAData.shared112++ParkAData.shared113)))++(((ParkAData.shared114++ParkAData.shared115)++(ParkAData.shared116++ParkAData.shared117))++((ParkAData.shared118++ParkAData.shared1)++(ParkAData.shared2++ParkAData.shared119)))))))

theorem shared33_support : wires ParkAData.shared33⊆wires ParkAData.p0 := by
 change wires ParkAData.shared33⊆wires ((((((ParkAData.shared0++(ParkAData.shared1++ParkAData.shared2))++((ParkAData.shared3++ParkAData.shared4)++(ParkAData.shared5++ParkAData.shared6)))++(((ParkAData.shared7++ParkAData.shared8)++(ParkAData.shared9++ParkAData.shared10))++((ParkAData.shared11++ParkAData.shared12)++(ParkAData.shared13++ParkAData.shared14))))++(((ParkAData.shared15++(ParkAData.shared16++ParkAData.shared17))++((ParkAData.shared18++ParkAData.shared19)++(ParkAData.shared20++ParkAData.shared21)))++(((ParkAData.shared22++ParkAData.shared23)++(ParkAData.shared24++ParkAData.shared25))++((ParkAData.shared26++ParkAData.shared27)++(ParkAData.shared28++ParkAData.shared29)))))++((((ParkAData.shared30++(ParkAData.shared31++ParkAData.shared32))++((ParkAData.shared33++ParkAData.shared34)++(ParkAData.shared35++ParkAData.shared36)))++(((ParkAData.shared37++ParkAData.shared38)++(ParkAData.shared39++ParkAData.shared40))++((ParkAData.shared41++ParkAData.shared42)++(ParkAData.shared43++ParkAData.shared44))))++((((ParkAData.shared45++ParkAData.shared46)++(ParkAData.shared47++ParkAData.shared48))++((ParkAData.shared49++ParkAData.shared50)++(ParkAData.shared51++ParkAData.shared52)))++(((ParkAData.shared53++ParkAData.shared54)++(ParkAData.shared55++ParkAData.shared56))++((ParkAData.shared57++ParkAData.shared58)++(ParkAData.shared59++ParkAData.shared60))))))++(((((ParkAData.shared61++(ParkAData.shared62++ParkAData.shared63))++((ParkAData.shared64++ParkAData.shared65)++(ParkAData.shared66++ParkAData.shared67)))++(((ParkAData.shared68++ParkAData.shared69)++(ParkAData.shared70++ParkAData.shared71))++((ParkAData.shared72++ParkAData.shared73)++(ParkAData.shared74++ParkAData.shared75))))++(((ParkAData.shared76++(ParkAData.shared77++ParkAData.shared78))++((ParkAData.shared79++ParkAData.shared80)++(ParkAData.shared81++ParkAData.shared82)))++(((ParkAData.shared83++ParkAData.shared84)++(ParkAData.shared85++ParkAData.shared86))++((ParkAData.shared87++ParkAData.shared88)++(ParkAData.shared89++ParkAData.shared90)))))++((((ParkAData.shared91++(ParkAData.shared92++ParkAData.shared93))++((ParkAData.shared94++ParkAData.shared95)++(ParkAData.shared96++ParkAData.shared97)))++(((ParkAData.shared98++ParkAData.shared99)++(ParkAData.shared100++ParkAData.shared101))++((ParkAData.shared102++ParkAData.shared103)++(ParkAData.shared104++ParkAData.shared105))))++((((ParkAData.shared106++ParkAData.shared107)++(ParkAData.shared108++ParkAData.shared109))++((ParkAData.shared110++ParkAData.shared111)++(ParkAData.shared112++ParkAData.shared113)))++(((ParkAData.shared114++ParkAData.shared115)++(ParkAData.shared116++ParkAData.shared117))++((ParkAData.shared118++ParkAData.shared1)++(ParkAData.shared2++ParkAData.shared119)))))))
 exact ((((((((show wires ParkAData.shared33⊆wires ParkAData.shared33 from fun _ h=>h)).trans (append_left ParkAData.shared33 ParkAData.shared34)).trans (append_left (ParkAData.shared33++ParkAData.shared34) (ParkAData.shared35++ParkAData.shared36))).trans (append_right (ParkAData.shared30++(ParkAData.shared31++ParkAData.shared32)) ((ParkAData.shared33++ParkAData.shared34)++(ParkAData.shared35++ParkAData.shared36)))).trans (append_left ((ParkAData.shared30++(ParkAData.shared31++ParkAData.shared32))++((ParkAData.shared33++ParkAData.shared34)++(ParkAData.shared35++ParkAData.shared36))) (((ParkAData.shared37++ParkAData.shared38)++(ParkAData.shared39++ParkAData.shared40))++((ParkAData.shared41++ParkAData.shared42)++(ParkAData.shared43++ParkAData.shared44))))).trans (append_left (((ParkAData.shared30++(ParkAData.shared31++ParkAData.shared32))++((ParkAData.shared33++ParkAData.shared34)++(ParkAData.shared35++ParkAData.shared36)))++(((ParkAData.shared37++ParkAData.shared38)++(ParkAData.shared39++ParkAData.shared40))++((ParkAData.shared41++ParkAData.shared42)++(ParkAData.shared43++ParkAData.shared44)))) ((((ParkAData.shared45++ParkAData.shared46)++(ParkAData.shared47++ParkAData.shared48))++((ParkAData.shared49++ParkAData.shared50)++(ParkAData.shared51++ParkAData.shared52)))++(((ParkAData.shared53++ParkAData.shared54)++(ParkAData.shared55++ParkAData.shared56))++((ParkAData.shared57++ParkAData.shared58)++(ParkAData.shared59++ParkAData.shared60)))))).trans (append_right ((((ParkAData.shared0++(ParkAData.shared1++ParkAData.shared2))++((ParkAData.shared3++ParkAData.shared4)++(ParkAData.shared5++ParkAData.shared6)))++(((ParkAData.shared7++ParkAData.shared8)++(ParkAData.shared9++ParkAData.shared10))++((ParkAData.shared11++ParkAData.shared12)++(ParkAData.shared13++ParkAData.shared14))))++(((ParkAData.shared15++(ParkAData.shared16++ParkAData.shared17))++((ParkAData.shared18++ParkAData.shared19)++(ParkAData.shared20++ParkAData.shared21)))++(((ParkAData.shared22++ParkAData.shared23)++(ParkAData.shared24++ParkAData.shared25))++((ParkAData.shared26++ParkAData.shared27)++(ParkAData.shared28++ParkAData.shared29))))) ((((ParkAData.shared30++(ParkAData.shared31++ParkAData.shared32))++((ParkAData.shared33++ParkAData.shared34)++(ParkAData.shared35++ParkAData.shared36)))++(((ParkAData.shared37++ParkAData.shared38)++(ParkAData.shared39++ParkAData.shared40))++((ParkAData.shared41++ParkAData.shared42)++(ParkAData.shared43++ParkAData.shared44))))++((((ParkAData.shared45++ParkAData.shared46)++(ParkAData.shared47++ParkAData.shared48))++((ParkAData.shared49++ParkAData.shared50)++(ParkAData.shared51++ParkAData.shared52)))++(((ParkAData.shared53++ParkAData.shared54)++(ParkAData.shared55++ParkAData.shared56))++((ParkAData.shared57++ParkAData.shared58)++(ParkAData.shared59++ParkAData.shared60))))))).trans (append_left (((((ParkAData.shared0++(ParkAData.shared1++ParkAData.shared2))++((ParkAData.shared3++ParkAData.shared4)++(ParkAData.shared5++ParkAData.shared6)))++(((ParkAData.shared7++ParkAData.shared8)++(ParkAData.shared9++ParkAData.shared10))++((ParkAData.shared11++ParkAData.shared12)++(ParkAData.shared13++ParkAData.shared14))))++(((ParkAData.shared15++(ParkAData.shared16++ParkAData.shared17))++((ParkAData.shared18++ParkAData.shared19)++(ParkAData.shared20++ParkAData.shared21)))++(((ParkAData.shared22++ParkAData.shared23)++(ParkAData.shared24++ParkAData.shared25))++((ParkAData.shared26++ParkAData.shared27)++(ParkAData.shared28++ParkAData.shared29)))))++((((ParkAData.shared30++(ParkAData.shared31++ParkAData.shared32))++((ParkAData.shared33++ParkAData.shared34)++(ParkAData.shared35++ParkAData.shared36)))++(((ParkAData.shared37++ParkAData.shared38)++(ParkAData.shared39++ParkAData.shared40))++((ParkAData.shared41++ParkAData.shared42)++(ParkAData.shared43++ParkAData.shared44))))++((((ParkAData.shared45++ParkAData.shared46)++(ParkAData.shared47++ParkAData.shared48))++((ParkAData.shared49++ParkAData.shared50)++(ParkAData.shared51++ParkAData.shared52)))++(((ParkAData.shared53++ParkAData.shared54)++(ParkAData.shared55++ParkAData.shared56))++((ParkAData.shared57++ParkAData.shared58)++(ParkAData.shared59++ParkAData.shared60)))))) (((((ParkAData.shared61++(ParkAData.shared62++ParkAData.shared63))++((ParkAData.shared64++ParkAData.shared65)++(ParkAData.shared66++ParkAData.shared67)))++(((ParkAData.shared68++ParkAData.shared69)++(ParkAData.shared70++ParkAData.shared71))++((ParkAData.shared72++ParkAData.shared73)++(ParkAData.shared74++ParkAData.shared75))))++(((ParkAData.shared76++(ParkAData.shared77++ParkAData.shared78))++((ParkAData.shared79++ParkAData.shared80)++(ParkAData.shared81++ParkAData.shared82)))++(((ParkAData.shared83++ParkAData.shared84)++(ParkAData.shared85++ParkAData.shared86))++((ParkAData.shared87++ParkAData.shared88)++(ParkAData.shared89++ParkAData.shared90)))))++((((ParkAData.shared91++(ParkAData.shared92++ParkAData.shared93))++((ParkAData.shared94++ParkAData.shared95)++(ParkAData.shared96++ParkAData.shared97)))++(((ParkAData.shared98++ParkAData.shared99)++(ParkAData.shared100++ParkAData.shared101))++((ParkAData.shared102++ParkAData.shared103)++(ParkAData.shared104++ParkAData.shared105))))++((((ParkAData.shared106++ParkAData.shared107)++(ParkAData.shared108++ParkAData.shared109))++((ParkAData.shared110++ParkAData.shared111)++(ParkAData.shared112++ParkAData.shared113)))++(((ParkAData.shared114++ParkAData.shared115)++(ParkAData.shared116++ParkAData.shared117))++((ParkAData.shared118++ParkAData.shared1)++(ParkAData.shared2++ParkAData.shared119)))))))

theorem shared5_support : wires ParkAData.shared5⊆wires ParkAData.p0 := by
 change wires ParkAData.shared5⊆wires ((((((ParkAData.shared0++(ParkAData.shared1++ParkAData.shared2))++((ParkAData.shared3++ParkAData.shared4)++(ParkAData.shared5++ParkAData.shared6)))++(((ParkAData.shared7++ParkAData.shared8)++(ParkAData.shared9++ParkAData.shared10))++((ParkAData.shared11++ParkAData.shared12)++(ParkAData.shared13++ParkAData.shared14))))++(((ParkAData.shared15++(ParkAData.shared16++ParkAData.shared17))++((ParkAData.shared18++ParkAData.shared19)++(ParkAData.shared20++ParkAData.shared21)))++(((ParkAData.shared22++ParkAData.shared23)++(ParkAData.shared24++ParkAData.shared25))++((ParkAData.shared26++ParkAData.shared27)++(ParkAData.shared28++ParkAData.shared29)))))++((((ParkAData.shared30++(ParkAData.shared31++ParkAData.shared32))++((ParkAData.shared33++ParkAData.shared34)++(ParkAData.shared35++ParkAData.shared36)))++(((ParkAData.shared37++ParkAData.shared38)++(ParkAData.shared39++ParkAData.shared40))++((ParkAData.shared41++ParkAData.shared42)++(ParkAData.shared43++ParkAData.shared44))))++((((ParkAData.shared45++ParkAData.shared46)++(ParkAData.shared47++ParkAData.shared48))++((ParkAData.shared49++ParkAData.shared50)++(ParkAData.shared51++ParkAData.shared52)))++(((ParkAData.shared53++ParkAData.shared54)++(ParkAData.shared55++ParkAData.shared56))++((ParkAData.shared57++ParkAData.shared58)++(ParkAData.shared59++ParkAData.shared60))))))++(((((ParkAData.shared61++(ParkAData.shared62++ParkAData.shared63))++((ParkAData.shared64++ParkAData.shared65)++(ParkAData.shared66++ParkAData.shared67)))++(((ParkAData.shared68++ParkAData.shared69)++(ParkAData.shared70++ParkAData.shared71))++((ParkAData.shared72++ParkAData.shared73)++(ParkAData.shared74++ParkAData.shared75))))++(((ParkAData.shared76++(ParkAData.shared77++ParkAData.shared78))++((ParkAData.shared79++ParkAData.shared80)++(ParkAData.shared81++ParkAData.shared82)))++(((ParkAData.shared83++ParkAData.shared84)++(ParkAData.shared85++ParkAData.shared86))++((ParkAData.shared87++ParkAData.shared88)++(ParkAData.shared89++ParkAData.shared90)))))++((((ParkAData.shared91++(ParkAData.shared92++ParkAData.shared93))++((ParkAData.shared94++ParkAData.shared95)++(ParkAData.shared96++ParkAData.shared97)))++(((ParkAData.shared98++ParkAData.shared99)++(ParkAData.shared100++ParkAData.shared101))++((ParkAData.shared102++ParkAData.shared103)++(ParkAData.shared104++ParkAData.shared105))))++((((ParkAData.shared106++ParkAData.shared107)++(ParkAData.shared108++ParkAData.shared109))++((ParkAData.shared110++ParkAData.shared111)++(ParkAData.shared112++ParkAData.shared113)))++(((ParkAData.shared114++ParkAData.shared115)++(ParkAData.shared116++ParkAData.shared117))++((ParkAData.shared118++ParkAData.shared1)++(ParkAData.shared2++ParkAData.shared119)))))))
 exact ((((((((show wires ParkAData.shared5⊆wires ParkAData.shared5 from fun _ h=>h)).trans (append_left ParkAData.shared5 ParkAData.shared6)).trans (append_right (ParkAData.shared3++ParkAData.shared4) (ParkAData.shared5++ParkAData.shared6))).trans (append_right (ParkAData.shared0++(ParkAData.shared1++ParkAData.shared2)) ((ParkAData.shared3++ParkAData.shared4)++(ParkAData.shared5++ParkAData.shared6)))).trans (append_left ((ParkAData.shared0++(ParkAData.shared1++ParkAData.shared2))++((ParkAData.shared3++ParkAData.shared4)++(ParkAData.shared5++ParkAData.shared6))) (((ParkAData.shared7++ParkAData.shared8)++(ParkAData.shared9++ParkAData.shared10))++((ParkAData.shared11++ParkAData.shared12)++(ParkAData.shared13++ParkAData.shared14))))).trans (append_left (((ParkAData.shared0++(ParkAData.shared1++ParkAData.shared2))++((ParkAData.shared3++ParkAData.shared4)++(ParkAData.shared5++ParkAData.shared6)))++(((ParkAData.shared7++ParkAData.shared8)++(ParkAData.shared9++ParkAData.shared10))++((ParkAData.shared11++ParkAData.shared12)++(ParkAData.shared13++ParkAData.shared14)))) (((ParkAData.shared15++(ParkAData.shared16++ParkAData.shared17))++((ParkAData.shared18++ParkAData.shared19)++(ParkAData.shared20++ParkAData.shared21)))++(((ParkAData.shared22++ParkAData.shared23)++(ParkAData.shared24++ParkAData.shared25))++((ParkAData.shared26++ParkAData.shared27)++(ParkAData.shared28++ParkAData.shared29)))))).trans (append_left ((((ParkAData.shared0++(ParkAData.shared1++ParkAData.shared2))++((ParkAData.shared3++ParkAData.shared4)++(ParkAData.shared5++ParkAData.shared6)))++(((ParkAData.shared7++ParkAData.shared8)++(ParkAData.shared9++ParkAData.shared10))++((ParkAData.shared11++ParkAData.shared12)++(ParkAData.shared13++ParkAData.shared14))))++(((ParkAData.shared15++(ParkAData.shared16++ParkAData.shared17))++((ParkAData.shared18++ParkAData.shared19)++(ParkAData.shared20++ParkAData.shared21)))++(((ParkAData.shared22++ParkAData.shared23)++(ParkAData.shared24++ParkAData.shared25))++((ParkAData.shared26++ParkAData.shared27)++(ParkAData.shared28++ParkAData.shared29))))) ((((ParkAData.shared30++(ParkAData.shared31++ParkAData.shared32))++((ParkAData.shared33++ParkAData.shared34)++(ParkAData.shared35++ParkAData.shared36)))++(((ParkAData.shared37++ParkAData.shared38)++(ParkAData.shared39++ParkAData.shared40))++((ParkAData.shared41++ParkAData.shared42)++(ParkAData.shared43++ParkAData.shared44))))++((((ParkAData.shared45++ParkAData.shared46)++(ParkAData.shared47++ParkAData.shared48))++((ParkAData.shared49++ParkAData.shared50)++(ParkAData.shared51++ParkAData.shared52)))++(((ParkAData.shared53++ParkAData.shared54)++(ParkAData.shared55++ParkAData.shared56))++((ParkAData.shared57++ParkAData.shared58)++(ParkAData.shared59++ParkAData.shared60))))))).trans (append_left (((((ParkAData.shared0++(ParkAData.shared1++ParkAData.shared2))++((ParkAData.shared3++ParkAData.shared4)++(ParkAData.shared5++ParkAData.shared6)))++(((ParkAData.shared7++ParkAData.shared8)++(ParkAData.shared9++ParkAData.shared10))++((ParkAData.shared11++ParkAData.shared12)++(ParkAData.shared13++ParkAData.shared14))))++(((ParkAData.shared15++(ParkAData.shared16++ParkAData.shared17))++((ParkAData.shared18++ParkAData.shared19)++(ParkAData.shared20++ParkAData.shared21)))++(((ParkAData.shared22++ParkAData.shared23)++(ParkAData.shared24++ParkAData.shared25))++((ParkAData.shared26++ParkAData.shared27)++(ParkAData.shared28++ParkAData.shared29)))))++((((ParkAData.shared30++(ParkAData.shared31++ParkAData.shared32))++((ParkAData.shared33++ParkAData.shared34)++(ParkAData.shared35++ParkAData.shared36)))++(((ParkAData.shared37++ParkAData.shared38)++(ParkAData.shared39++ParkAData.shared40))++((ParkAData.shared41++ParkAData.shared42)++(ParkAData.shared43++ParkAData.shared44))))++((((ParkAData.shared45++ParkAData.shared46)++(ParkAData.shared47++ParkAData.shared48))++((ParkAData.shared49++ParkAData.shared50)++(ParkAData.shared51++ParkAData.shared52)))++(((ParkAData.shared53++ParkAData.shared54)++(ParkAData.shared55++ParkAData.shared56))++((ParkAData.shared57++ParkAData.shared58)++(ParkAData.shared59++ParkAData.shared60)))))) (((((ParkAData.shared61++(ParkAData.shared62++ParkAData.shared63))++((ParkAData.shared64++ParkAData.shared65)++(ParkAData.shared66++ParkAData.shared67)))++(((ParkAData.shared68++ParkAData.shared69)++(ParkAData.shared70++ParkAData.shared71))++((ParkAData.shared72++ParkAData.shared73)++(ParkAData.shared74++ParkAData.shared75))))++(((ParkAData.shared76++(ParkAData.shared77++ParkAData.shared78))++((ParkAData.shared79++ParkAData.shared80)++(ParkAData.shared81++ParkAData.shared82)))++(((ParkAData.shared83++ParkAData.shared84)++(ParkAData.shared85++ParkAData.shared86))++((ParkAData.shared87++ParkAData.shared88)++(ParkAData.shared89++ParkAData.shared90)))))++((((ParkAData.shared91++(ParkAData.shared92++ParkAData.shared93))++((ParkAData.shared94++ParkAData.shared95)++(ParkAData.shared96++ParkAData.shared97)))++(((ParkAData.shared98++ParkAData.shared99)++(ParkAData.shared100++ParkAData.shared101))++((ParkAData.shared102++ParkAData.shared103)++(ParkAData.shared104++ParkAData.shared105))))++((((ParkAData.shared106++ParkAData.shared107)++(ParkAData.shared108++ParkAData.shared109))++((ParkAData.shared110++ParkAData.shared111)++(ParkAData.shared112++ParkAData.shared113)))++(((ParkAData.shared114++ParkAData.shared115)++(ParkAData.shared116++ParkAData.shared117))++((ParkAData.shared118++ParkAData.shared1)++(ParkAData.shared2++ParkAData.shared119)))))))

theorem shared0_support : wires ParkAData.shared0⊆wires ParkAData.p0 := by
 change wires ParkAData.shared0⊆wires ((((((ParkAData.shared0++(ParkAData.shared1++ParkAData.shared2))++((ParkAData.shared3++ParkAData.shared4)++(ParkAData.shared5++ParkAData.shared6)))++(((ParkAData.shared7++ParkAData.shared8)++(ParkAData.shared9++ParkAData.shared10))++((ParkAData.shared11++ParkAData.shared12)++(ParkAData.shared13++ParkAData.shared14))))++(((ParkAData.shared15++(ParkAData.shared16++ParkAData.shared17))++((ParkAData.shared18++ParkAData.shared19)++(ParkAData.shared20++ParkAData.shared21)))++(((ParkAData.shared22++ParkAData.shared23)++(ParkAData.shared24++ParkAData.shared25))++((ParkAData.shared26++ParkAData.shared27)++(ParkAData.shared28++ParkAData.shared29)))))++((((ParkAData.shared30++(ParkAData.shared31++ParkAData.shared32))++((ParkAData.shared33++ParkAData.shared34)++(ParkAData.shared35++ParkAData.shared36)))++(((ParkAData.shared37++ParkAData.shared38)++(ParkAData.shared39++ParkAData.shared40))++((ParkAData.shared41++ParkAData.shared42)++(ParkAData.shared43++ParkAData.shared44))))++((((ParkAData.shared45++ParkAData.shared46)++(ParkAData.shared47++ParkAData.shared48))++((ParkAData.shared49++ParkAData.shared50)++(ParkAData.shared51++ParkAData.shared52)))++(((ParkAData.shared53++ParkAData.shared54)++(ParkAData.shared55++ParkAData.shared56))++((ParkAData.shared57++ParkAData.shared58)++(ParkAData.shared59++ParkAData.shared60))))))++(((((ParkAData.shared61++(ParkAData.shared62++ParkAData.shared63))++((ParkAData.shared64++ParkAData.shared65)++(ParkAData.shared66++ParkAData.shared67)))++(((ParkAData.shared68++ParkAData.shared69)++(ParkAData.shared70++ParkAData.shared71))++((ParkAData.shared72++ParkAData.shared73)++(ParkAData.shared74++ParkAData.shared75))))++(((ParkAData.shared76++(ParkAData.shared77++ParkAData.shared78))++((ParkAData.shared79++ParkAData.shared80)++(ParkAData.shared81++ParkAData.shared82)))++(((ParkAData.shared83++ParkAData.shared84)++(ParkAData.shared85++ParkAData.shared86))++((ParkAData.shared87++ParkAData.shared88)++(ParkAData.shared89++ParkAData.shared90)))))++((((ParkAData.shared91++(ParkAData.shared92++ParkAData.shared93))++((ParkAData.shared94++ParkAData.shared95)++(ParkAData.shared96++ParkAData.shared97)))++(((ParkAData.shared98++ParkAData.shared99)++(ParkAData.shared100++ParkAData.shared101))++((ParkAData.shared102++ParkAData.shared103)++(ParkAData.shared104++ParkAData.shared105))))++((((ParkAData.shared106++ParkAData.shared107)++(ParkAData.shared108++ParkAData.shared109))++((ParkAData.shared110++ParkAData.shared111)++(ParkAData.shared112++ParkAData.shared113)))++(((ParkAData.shared114++ParkAData.shared115)++(ParkAData.shared116++ParkAData.shared117))++((ParkAData.shared118++ParkAData.shared1)++(ParkAData.shared2++ParkAData.shared119)))))))
 exact (((((((show wires ParkAData.shared0⊆wires ParkAData.shared0 from fun _ h=>h)).trans (append_left ParkAData.shared0 (ParkAData.shared1++ParkAData.shared2))).trans (append_left (ParkAData.shared0++(ParkAData.shared1++ParkAData.shared2)) ((ParkAData.shared3++ParkAData.shared4)++(ParkAData.shared5++ParkAData.shared6)))).trans (append_left ((ParkAData.shared0++(ParkAData.shared1++ParkAData.shared2))++((ParkAData.shared3++ParkAData.shared4)++(ParkAData.shared5++ParkAData.shared6))) (((ParkAData.shared7++ParkAData.shared8)++(ParkAData.shared9++ParkAData.shared10))++((ParkAData.shared11++ParkAData.shared12)++(ParkAData.shared13++ParkAData.shared14))))).trans (append_left (((ParkAData.shared0++(ParkAData.shared1++ParkAData.shared2))++((ParkAData.shared3++ParkAData.shared4)++(ParkAData.shared5++ParkAData.shared6)))++(((ParkAData.shared7++ParkAData.shared8)++(ParkAData.shared9++ParkAData.shared10))++((ParkAData.shared11++ParkAData.shared12)++(ParkAData.shared13++ParkAData.shared14)))) (((ParkAData.shared15++(ParkAData.shared16++ParkAData.shared17))++((ParkAData.shared18++ParkAData.shared19)++(ParkAData.shared20++ParkAData.shared21)))++(((ParkAData.shared22++ParkAData.shared23)++(ParkAData.shared24++ParkAData.shared25))++((ParkAData.shared26++ParkAData.shared27)++(ParkAData.shared28++ParkAData.shared29)))))).trans (append_left ((((ParkAData.shared0++(ParkAData.shared1++ParkAData.shared2))++((ParkAData.shared3++ParkAData.shared4)++(ParkAData.shared5++ParkAData.shared6)))++(((ParkAData.shared7++ParkAData.shared8)++(ParkAData.shared9++ParkAData.shared10))++((ParkAData.shared11++ParkAData.shared12)++(ParkAData.shared13++ParkAData.shared14))))++(((ParkAData.shared15++(ParkAData.shared16++ParkAData.shared17))++((ParkAData.shared18++ParkAData.shared19)++(ParkAData.shared20++ParkAData.shared21)))++(((ParkAData.shared22++ParkAData.shared23)++(ParkAData.shared24++ParkAData.shared25))++((ParkAData.shared26++ParkAData.shared27)++(ParkAData.shared28++ParkAData.shared29))))) ((((ParkAData.shared30++(ParkAData.shared31++ParkAData.shared32))++((ParkAData.shared33++ParkAData.shared34)++(ParkAData.shared35++ParkAData.shared36)))++(((ParkAData.shared37++ParkAData.shared38)++(ParkAData.shared39++ParkAData.shared40))++((ParkAData.shared41++ParkAData.shared42)++(ParkAData.shared43++ParkAData.shared44))))++((((ParkAData.shared45++ParkAData.shared46)++(ParkAData.shared47++ParkAData.shared48))++((ParkAData.shared49++ParkAData.shared50)++(ParkAData.shared51++ParkAData.shared52)))++(((ParkAData.shared53++ParkAData.shared54)++(ParkAData.shared55++ParkAData.shared56))++((ParkAData.shared57++ParkAData.shared58)++(ParkAData.shared59++ParkAData.shared60))))))).trans (append_left (((((ParkAData.shared0++(ParkAData.shared1++ParkAData.shared2))++((ParkAData.shared3++ParkAData.shared4)++(ParkAData.shared5++ParkAData.shared6)))++(((ParkAData.shared7++ParkAData.shared8)++(ParkAData.shared9++ParkAData.shared10))++((ParkAData.shared11++ParkAData.shared12)++(ParkAData.shared13++ParkAData.shared14))))++(((ParkAData.shared15++(ParkAData.shared16++ParkAData.shared17))++((ParkAData.shared18++ParkAData.shared19)++(ParkAData.shared20++ParkAData.shared21)))++(((ParkAData.shared22++ParkAData.shared23)++(ParkAData.shared24++ParkAData.shared25))++((ParkAData.shared26++ParkAData.shared27)++(ParkAData.shared28++ParkAData.shared29)))))++((((ParkAData.shared30++(ParkAData.shared31++ParkAData.shared32))++((ParkAData.shared33++ParkAData.shared34)++(ParkAData.shared35++ParkAData.shared36)))++(((ParkAData.shared37++ParkAData.shared38)++(ParkAData.shared39++ParkAData.shared40))++((ParkAData.shared41++ParkAData.shared42)++(ParkAData.shared43++ParkAData.shared44))))++((((ParkAData.shared45++ParkAData.shared46)++(ParkAData.shared47++ParkAData.shared48))++((ParkAData.shared49++ParkAData.shared50)++(ParkAData.shared51++ParkAData.shared52)))++(((ParkAData.shared53++ParkAData.shared54)++(ParkAData.shared55++ParkAData.shared56))++((ParkAData.shared57++ParkAData.shared58)++(ParkAData.shared59++ParkAData.shared60)))))) (((((ParkAData.shared61++(ParkAData.shared62++ParkAData.shared63))++((ParkAData.shared64++ParkAData.shared65)++(ParkAData.shared66++ParkAData.shared67)))++(((ParkAData.shared68++ParkAData.shared69)++(ParkAData.shared70++ParkAData.shared71))++((ParkAData.shared72++ParkAData.shared73)++(ParkAData.shared74++ParkAData.shared75))))++(((ParkAData.shared76++(ParkAData.shared77++ParkAData.shared78))++((ParkAData.shared79++ParkAData.shared80)++(ParkAData.shared81++ParkAData.shared82)))++(((ParkAData.shared83++ParkAData.shared84)++(ParkAData.shared85++ParkAData.shared86))++((ParkAData.shared87++ParkAData.shared88)++(ParkAData.shared89++ParkAData.shared90)))))++((((ParkAData.shared91++(ParkAData.shared92++ParkAData.shared93))++((ParkAData.shared94++ParkAData.shared95)++(ParkAData.shared96++ParkAData.shared97)))++(((ParkAData.shared98++ParkAData.shared99)++(ParkAData.shared100++ParkAData.shared101))++((ParkAData.shared102++ParkAData.shared103)++(ParkAData.shared104++ParkAData.shared105))))++((((ParkAData.shared106++ParkAData.shared107)++(ParkAData.shared108++ParkAData.shared109))++((ParkAData.shared110++ParkAData.shared111)++(ParkAData.shared112++ParkAData.shared113)))++(((ParkAData.shared114++ParkAData.shared115)++(ParkAData.shared116++ParkAData.shared117))++((ParkAData.shared118++ParkAData.shared1)++(ParkAData.shared2++ParkAData.shared119)))))))

theorem shared22_support : wires ParkAData.shared22⊆wires ParkAData.p0 := by
 change wires ParkAData.shared22⊆wires ((((((ParkAData.shared0++(ParkAData.shared1++ParkAData.shared2))++((ParkAData.shared3++ParkAData.shared4)++(ParkAData.shared5++ParkAData.shared6)))++(((ParkAData.shared7++ParkAData.shared8)++(ParkAData.shared9++ParkAData.shared10))++((ParkAData.shared11++ParkAData.shared12)++(ParkAData.shared13++ParkAData.shared14))))++(((ParkAData.shared15++(ParkAData.shared16++ParkAData.shared17))++((ParkAData.shared18++ParkAData.shared19)++(ParkAData.shared20++ParkAData.shared21)))++(((ParkAData.shared22++ParkAData.shared23)++(ParkAData.shared24++ParkAData.shared25))++((ParkAData.shared26++ParkAData.shared27)++(ParkAData.shared28++ParkAData.shared29)))))++((((ParkAData.shared30++(ParkAData.shared31++ParkAData.shared32))++((ParkAData.shared33++ParkAData.shared34)++(ParkAData.shared35++ParkAData.shared36)))++(((ParkAData.shared37++ParkAData.shared38)++(ParkAData.shared39++ParkAData.shared40))++((ParkAData.shared41++ParkAData.shared42)++(ParkAData.shared43++ParkAData.shared44))))++((((ParkAData.shared45++ParkAData.shared46)++(ParkAData.shared47++ParkAData.shared48))++((ParkAData.shared49++ParkAData.shared50)++(ParkAData.shared51++ParkAData.shared52)))++(((ParkAData.shared53++ParkAData.shared54)++(ParkAData.shared55++ParkAData.shared56))++((ParkAData.shared57++ParkAData.shared58)++(ParkAData.shared59++ParkAData.shared60))))))++(((((ParkAData.shared61++(ParkAData.shared62++ParkAData.shared63))++((ParkAData.shared64++ParkAData.shared65)++(ParkAData.shared66++ParkAData.shared67)))++(((ParkAData.shared68++ParkAData.shared69)++(ParkAData.shared70++ParkAData.shared71))++((ParkAData.shared72++ParkAData.shared73)++(ParkAData.shared74++ParkAData.shared75))))++(((ParkAData.shared76++(ParkAData.shared77++ParkAData.shared78))++((ParkAData.shared79++ParkAData.shared80)++(ParkAData.shared81++ParkAData.shared82)))++(((ParkAData.shared83++ParkAData.shared84)++(ParkAData.shared85++ParkAData.shared86))++((ParkAData.shared87++ParkAData.shared88)++(ParkAData.shared89++ParkAData.shared90)))))++((((ParkAData.shared91++(ParkAData.shared92++ParkAData.shared93))++((ParkAData.shared94++ParkAData.shared95)++(ParkAData.shared96++ParkAData.shared97)))++(((ParkAData.shared98++ParkAData.shared99)++(ParkAData.shared100++ParkAData.shared101))++((ParkAData.shared102++ParkAData.shared103)++(ParkAData.shared104++ParkAData.shared105))))++((((ParkAData.shared106++ParkAData.shared107)++(ParkAData.shared108++ParkAData.shared109))++((ParkAData.shared110++ParkAData.shared111)++(ParkAData.shared112++ParkAData.shared113)))++(((ParkAData.shared114++ParkAData.shared115)++(ParkAData.shared116++ParkAData.shared117))++((ParkAData.shared118++ParkAData.shared1)++(ParkAData.shared2++ParkAData.shared119)))))))
 exact ((((((((show wires ParkAData.shared22⊆wires ParkAData.shared22 from fun _ h=>h)).trans (append_left ParkAData.shared22 ParkAData.shared23)).trans (append_left (ParkAData.shared22++ParkAData.shared23) (ParkAData.shared24++ParkAData.shared25))).trans (append_left ((ParkAData.shared22++ParkAData.shared23)++(ParkAData.shared24++ParkAData.shared25)) ((ParkAData.shared26++ParkAData.shared27)++(ParkAData.shared28++ParkAData.shared29)))).trans (append_right ((ParkAData.shared15++(ParkAData.shared16++ParkAData.shared17))++((ParkAData.shared18++ParkAData.shared19)++(ParkAData.shared20++ParkAData.shared21))) (((ParkAData.shared22++ParkAData.shared23)++(ParkAData.shared24++ParkAData.shared25))++((ParkAData.shared26++ParkAData.shared27)++(ParkAData.shared28++ParkAData.shared29))))).trans (append_right (((ParkAData.shared0++(ParkAData.shared1++ParkAData.shared2))++((ParkAData.shared3++ParkAData.shared4)++(ParkAData.shared5++ParkAData.shared6)))++(((ParkAData.shared7++ParkAData.shared8)++(ParkAData.shared9++ParkAData.shared10))++((ParkAData.shared11++ParkAData.shared12)++(ParkAData.shared13++ParkAData.shared14)))) (((ParkAData.shared15++(ParkAData.shared16++ParkAData.shared17))++((ParkAData.shared18++ParkAData.shared19)++(ParkAData.shared20++ParkAData.shared21)))++(((ParkAData.shared22++ParkAData.shared23)++(ParkAData.shared24++ParkAData.shared25))++((ParkAData.shared26++ParkAData.shared27)++(ParkAData.shared28++ParkAData.shared29)))))).trans (append_left ((((ParkAData.shared0++(ParkAData.shared1++ParkAData.shared2))++((ParkAData.shared3++ParkAData.shared4)++(ParkAData.shared5++ParkAData.shared6)))++(((ParkAData.shared7++ParkAData.shared8)++(ParkAData.shared9++ParkAData.shared10))++((ParkAData.shared11++ParkAData.shared12)++(ParkAData.shared13++ParkAData.shared14))))++(((ParkAData.shared15++(ParkAData.shared16++ParkAData.shared17))++((ParkAData.shared18++ParkAData.shared19)++(ParkAData.shared20++ParkAData.shared21)))++(((ParkAData.shared22++ParkAData.shared23)++(ParkAData.shared24++ParkAData.shared25))++((ParkAData.shared26++ParkAData.shared27)++(ParkAData.shared28++ParkAData.shared29))))) ((((ParkAData.shared30++(ParkAData.shared31++ParkAData.shared32))++((ParkAData.shared33++ParkAData.shared34)++(ParkAData.shared35++ParkAData.shared36)))++(((ParkAData.shared37++ParkAData.shared38)++(ParkAData.shared39++ParkAData.shared40))++((ParkAData.shared41++ParkAData.shared42)++(ParkAData.shared43++ParkAData.shared44))))++((((ParkAData.shared45++ParkAData.shared46)++(ParkAData.shared47++ParkAData.shared48))++((ParkAData.shared49++ParkAData.shared50)++(ParkAData.shared51++ParkAData.shared52)))++(((ParkAData.shared53++ParkAData.shared54)++(ParkAData.shared55++ParkAData.shared56))++((ParkAData.shared57++ParkAData.shared58)++(ParkAData.shared59++ParkAData.shared60))))))).trans (append_left (((((ParkAData.shared0++(ParkAData.shared1++ParkAData.shared2))++((ParkAData.shared3++ParkAData.shared4)++(ParkAData.shared5++ParkAData.shared6)))++(((ParkAData.shared7++ParkAData.shared8)++(ParkAData.shared9++ParkAData.shared10))++((ParkAData.shared11++ParkAData.shared12)++(ParkAData.shared13++ParkAData.shared14))))++(((ParkAData.shared15++(ParkAData.shared16++ParkAData.shared17))++((ParkAData.shared18++ParkAData.shared19)++(ParkAData.shared20++ParkAData.shared21)))++(((ParkAData.shared22++ParkAData.shared23)++(ParkAData.shared24++ParkAData.shared25))++((ParkAData.shared26++ParkAData.shared27)++(ParkAData.shared28++ParkAData.shared29)))))++((((ParkAData.shared30++(ParkAData.shared31++ParkAData.shared32))++((ParkAData.shared33++ParkAData.shared34)++(ParkAData.shared35++ParkAData.shared36)))++(((ParkAData.shared37++ParkAData.shared38)++(ParkAData.shared39++ParkAData.shared40))++((ParkAData.shared41++ParkAData.shared42)++(ParkAData.shared43++ParkAData.shared44))))++((((ParkAData.shared45++ParkAData.shared46)++(ParkAData.shared47++ParkAData.shared48))++((ParkAData.shared49++ParkAData.shared50)++(ParkAData.shared51++ParkAData.shared52)))++(((ParkAData.shared53++ParkAData.shared54)++(ParkAData.shared55++ParkAData.shared56))++((ParkAData.shared57++ParkAData.shared58)++(ParkAData.shared59++ParkAData.shared60)))))) (((((ParkAData.shared61++(ParkAData.shared62++ParkAData.shared63))++((ParkAData.shared64++ParkAData.shared65)++(ParkAData.shared66++ParkAData.shared67)))++(((ParkAData.shared68++ParkAData.shared69)++(ParkAData.shared70++ParkAData.shared71))++((ParkAData.shared72++ParkAData.shared73)++(ParkAData.shared74++ParkAData.shared75))))++(((ParkAData.shared76++(ParkAData.shared77++ParkAData.shared78))++((ParkAData.shared79++ParkAData.shared80)++(ParkAData.shared81++ParkAData.shared82)))++(((ParkAData.shared83++ParkAData.shared84)++(ParkAData.shared85++ParkAData.shared86))++((ParkAData.shared87++ParkAData.shared88)++(ParkAData.shared89++ParkAData.shared90)))))++((((ParkAData.shared91++(ParkAData.shared92++ParkAData.shared93))++((ParkAData.shared94++ParkAData.shared95)++(ParkAData.shared96++ParkAData.shared97)))++(((ParkAData.shared98++ParkAData.shared99)++(ParkAData.shared100++ParkAData.shared101))++((ParkAData.shared102++ParkAData.shared103)++(ParkAData.shared104++ParkAData.shared105))))++((((ParkAData.shared106++ParkAData.shared107)++(ParkAData.shared108++ParkAData.shared109))++((ParkAData.shared110++ParkAData.shared111)++(ParkAData.shared112++ParkAData.shared113)))++(((ParkAData.shared114++ParkAData.shared115)++(ParkAData.shared116++ParkAData.shared117))++((ParkAData.shared118++ParkAData.shared1)++(ParkAData.shared2++ParkAData.shared119)))))))

def witnessProgram : Program := (((ParkAData.shared35++ParkAData.shared4)++(ParkAData.shared25++(ParkAData.shared45++ParkAData.shared38)))++((ParkAData.shared106++ParkAData.shared33)++(ParkAData.shared5++(ParkAData.shared0++ParkAData.shared22))))

theorem witness_support : wires witnessProgram⊆wires ParkAData.p0 :=
 (append_union ((ParkAData.shared35++ParkAData.shared4)++(ParkAData.shared25++(ParkAData.shared45++ParkAData.shared38))) ((ParkAData.shared106++ParkAData.shared33)++(ParkAData.shared5++(ParkAData.shared0++ParkAData.shared22))) ParkAData.p0 (append_union (ParkAData.shared35++ParkAData.shared4) (ParkAData.shared25++(ParkAData.shared45++ParkAData.shared38)) ParkAData.p0 (append_union ParkAData.shared35 ParkAData.shared4 ParkAData.p0 shared35_support shared4_support) (append_union ParkAData.shared25 (ParkAData.shared45++ParkAData.shared38) ParkAData.p0 shared25_support (append_union ParkAData.shared45 ParkAData.shared38 ParkAData.p0 shared45_support shared38_support))) (append_union (ParkAData.shared106++ParkAData.shared33) (ParkAData.shared5++(ParkAData.shared0++ParkAData.shared22)) ParkAData.p0 (append_union ParkAData.shared106 ParkAData.shared33 ParkAData.p0 shared106_support shared33_support) (append_union ParkAData.shared5 (ParkAData.shared0++ParkAData.shared22) ParkAData.p0 shared5_support (append_union ParkAData.shared0 ParkAData.shared22 ParkAData.p0 shared0_support shared22_support))))

def cover (u:Wire) : Bool := u==d || (FullPadSupport.supportDomain L).contains u || touched witnessProgram u

/-- replay relief (odd-word): `touched` by one wire bit-mask pass, the whole ambient list in one decide. -/
theorem owTouchedMask (P : Program) (q : Wire) : touched P q = (FourthASavedCarryDevelop.owWireMask P).testBit q := by
  rw [← FourthASavedCarryDevelop.owHasWire]
  apply Bool.eq_iff_iff.mpr
  rw [touched_spec, FourthASavedCarryDevelop.hasWire_iff]

def owCoverFast (m sd : Nat) (u : Wire) : Bool := u==d || sd.testBit u || m.testBit u

theorem owCoverEq : cover = owCoverFast (FourthASavedCarryDevelop.owWireMask witnessProgram)
    (ZeroSetDevelop.owMask (FullPadSupport.supportDomain L)) := by
  funext u
  simp only [cover, owCoverFast, owTouchedMask, ZeroSetDevelop.owMask_testBit]
  simp

theorem owAllFast : (A161GenericFold.ambient L g hs96).all
    (owCoverFast (FourthASavedCarryDevelop.owWireMask witnessProgram)
      (ZeroSetDevelop.owMask (FullPadSupport.supportDomain L))) = true := by
  decide +kernel

theorem owAll : (A161GenericFold.ambient L g hs96).all cover = true := by
  rw [owCoverEq]
  exact owAllFast

theorem owChunk (k : Nat) : (((A161GenericFold.ambient L g hs96).drop k).take 80).all cover = true :=
  List.all_eq_true.mpr (fun x hx => List.all_eq_true.mp owAll x (List.mem_of_mem_drop (List.mem_of_mem_take hx)))
theorem used0 : (((A161GenericFold.ambient L g hs96).drop 0).take 80).all cover=true := owChunk 0
theorem used1 : (((A161GenericFold.ambient L g hs96).drop 80).take 80).all cover=true := owChunk 80
theorem used2 : (((A161GenericFold.ambient L g hs96).drop 160).take 80).all cover=true := owChunk 160
theorem used3 : (((A161GenericFold.ambient L g hs96).drop 240).take 80).all cover=true := owChunk 240
theorem used4 : (((A161GenericFold.ambient L g hs96).drop 320).take 80).all cover=true := owChunk 320
theorem used5 : (((A161GenericFold.ambient L g hs96).drop 400).take 80).all cover=true := owChunk 400
theorem used6 : (((A161GenericFold.ambient L g hs96).drop 480).take 80).all cover=true := owChunk 480
theorem used7 : (((A161GenericFold.ambient L g hs96).drop 560).take 80).all cover=true := owChunk 560
theorem used8 : (((A161GenericFold.ambient L g hs96).drop 640).take 80).all cover=true := owChunk 640
theorem used9 : (((A161GenericFold.ambient L g hs96).drop 720).take 80).all cover=true := owChunk 720
theorem used10 : (((A161GenericFold.ambient L g hs96).drop 800).take 80).all cover=true := owChunk 800

end ECDSAAdd.Entrant.A161SupportCover
end
end

-- ==== assemble.py: piece KnownZeroArithmetic [17..] ====
section
-- Rebalanced closed source chunks; all ordinary declarations and circuit literals retained.
section
open ECDSAAdd
namespace ECDSAAdd.Entrant.A161SupportCover
open Arithmetic FourthASavedCarryDevelop A161FixedFold

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 100000000
attribute [local irreducible] ECDSAAdd.wires
theorem used11 : (((A161GenericFold.ambient L g hs96).drop 880).take 80).all cover=true := owChunk 880
theorem used12 : (((A161GenericFold.ambient L g hs96).drop 960).take 80).all cover=true := owChunk 960
theorem used13 : (((A161GenericFold.ambient L g hs96).drop 1040).take 80).all cover=true := owChunk 1040
theorem used14 : (((A161GenericFold.ambient L g hs96).drop 1120).take 80).all cover=true := owChunk 1120
theorem used15 : (((A161GenericFold.ambient L g hs96).drop 1200).take 80).all cover=true := owChunk 1200
theorem used16 : (((A161GenericFold.ambient L g hs96).drop 1280).take 80).all cover=true := owChunk 1280
theorem partition : A161GenericFold.ambient L g hs96 = (((A161GenericFold.ambient L g hs96).drop 0).take 80) ++ (((A161GenericFold.ambient L g hs96).drop 80).take 80) ++ (((A161GenericFold.ambient L g hs96).drop 160).take 80) ++ (((A161GenericFold.ambient L g hs96).drop 240).take 80) ++ (((A161GenericFold.ambient L g hs96).drop 320).take 80) ++ (((A161GenericFold.ambient L g hs96).drop 400).take 80) ++ (((A161GenericFold.ambient L g hs96).drop 480).take 80) ++ (((A161GenericFold.ambient L g hs96).drop 560).take 80) ++ (((A161GenericFold.ambient L g hs96).drop 640).take 80) ++ (((A161GenericFold.ambient L g hs96).drop 720).take 80) ++ (((A161GenericFold.ambient L g hs96).drop 800).take 80) ++ (((A161GenericFold.ambient L g hs96).drop 880).take 80) ++ (((A161GenericFold.ambient L g hs96).drop 960).take 80) ++ (((A161GenericFold.ambient L g hs96).drop 1040).take 80) ++ (((A161GenericFold.ambient L g hs96).drop 1120).take 80) ++ (((A161GenericFold.ambient L g hs96).drop 1200).take 80) ++ (((A161GenericFold.ambient L g hs96).drop 1280).take 80) := by decide +kernel
theorem all_cover : (A161GenericFold.ambient L g hs96).all cover=true := by
 rw [partition]
 simp only [List.all_append,used0,used1,used2,used3,used4,used5,used6,used7,used8,used9,used10,used11,used12,used13,used14,used15,used16,Bool.true_and]


end ECDSAAdd.Entrant.A161SupportCover

section
namespace ECDSAAdd.Entrant.A161FineSupport
open Arithmetic Arithmetic.CuccaroStreamedSquareWideLayout InverseCarryDevelop ThirdSavedCarryDevelop
 FourthASavedCarryDevelop A161FixedFold

set_option maxRecDepth 100000
set_option maxHeartbeats 50000000
attribute [local irreducible] ECDSAAdd.wires ECDSAAdd.run List.toFinset

theorem middle_in_body (L:CuccaroStreamedSquareWideLayout) (g:Wire) :
 wires (aMiddle L g)⊆wires (aBodyTriple L g) := by
 intro u hu
 simp only [aBodyTriple,aFoldTriple,wires_append,Finset.mem_union]
 exact Or.inr (Or.inr (Or.inl (Or.inr hu)))

theorem ambient_fine : (A161GenericFold.ambient L g hs96).toFinset⊆insert d (wires (aBodyTriple L g)) := by
 intro u hu
 have hh := List.all_eq_true.mp A161SupportCover.all_cover u (List.mem_toFinset.mp hu)
 simp only [A161SupportCover.cover,Bool.or_eq_true,beq_iff_eq,List.contains_iff_mem] at hh
 rcases hh with (hd|hdomain)|hmid
 · exact Finset.mem_insert.mpr (Or.inl hd)
 · exact Finset.mem_insert_of_mem ((hasWire_iff _ _).mp (FullPadSupport.actual_support_ready u hdomain))
 · have hm : u∈wires ParkAData.p0 := A161SupportCover.witness_support ((A161SupportCover.touched_spec _ _).mp hmid)
   have e := congrArg ECDSAAdd.wires ParkAStagedProof.input_eq
   have hn : u∈wires (aMiddle L g) := e ▸ hm
   exact Finset.mem_insert_of_mem (middle_in_body L g hn)

















end ECDSAAdd.Entrant.A161FineSupport
end

section
namespace ECDSAAdd.Entrant.A161Low4Fine
open Arithmetic Arithmetic.CuccaroStreamedSquareWideLayout InverseCarryDevelop ThirdSavedCarryDevelop
 ControlLoan1589BFFold

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 50000000
attribute [local irreducible] ECDSAAdd.wires ECDSAAdd.run List.toFinset

theorem ambient_subset (L:CuccaroStreamedSquareWideLayout) (g d:Wire) (hs:List Wire) :
 (A161Low4GenericFold.ambient L g ((hs++L.core.work.take 4)++[d])).toFinset⊆
 (A161GenericFold.ambient L g (hs++[d])).toFinset := by
 intro u hu
 have low:∀u∈L.core.work.take 4,u∈A161GenericFold.domain L := by
  intro u hu
  have sub:(L.core.work.take 4).Sublist (A161Fold.accReg L) := by
   have h:=List.take_sublist 4 (L.core.work.take 161)
   simpa only [A161Fold.accReg,List.take_take,show min 4 161=4 by decide] using h
  have acc:=sub.subset hu
  simp only [A161GenericFold.domain,List.mem_cons,List.mem_append]
  tauto
 simp only [A161Low4GenericFold.ambient,List.mem_toFinset,List.mem_cons,List.mem_append,List.not_mem_nil,or_false] at hu
 simp only [A161GenericFold.ambient,List.mem_toFinset,List.mem_cons,List.mem_append,List.not_mem_nil,or_false]
 rcases hu with h|h|h|h|((h|h)|h)
 · tauto
 · tauto
 · tauto
 · tauto
 · tauto
 · tauto
 · have hLow:u∈L.core.work.take 4→u∈A161GenericFold.domain L:=low u
   tauto

open A161Low4FixedFold

theorem ambient_fine : (A161Low4GenericFold.ambient L g hs100).toFinset⊆insert d (wires (aBodyTriple L g)) :=
 (ambient_subset L g d (A161Facts.loans95 L)).trans A161FineSupport.ambient_fine

-- assemble.py: dropped ECDSAAdd.Entrant.A161Low4Fine.fold_fine
-- assemble.py: dropped ECDSAAdd.Entrant.A161Low4Fine.body_fine
end ECDSAAdd.Entrant.A161Low4Fine

end

end
section
















section
open ECDSAAdd

-- Verified component KnownSparseFold
section
open ECDSAAdd ECDSAAdd.Entrant
namespace ECDSAAdd.Entrant.KnownSparseFold
open Arithmetic ZeroReadDevelop
set_option autoImplicit false

set_option maxRecDepth 100000
set_option maxHeartbeats 50000000
set_option linter.unusedSimpArgs false

def Zero (K:List Wire)(s:State):Prop:=∀q∈K,s.basis q=false
def remove (K:List Wire)(t:Wire):List Wire:=K.filter (fun q=>decide (q≠t))
def tracked:List Wire:=[4760,4373,4374,4375,4376]
def next (K:List Wire):Instr→List Wire
 | .X t=>remove K t
 | .CX a t=>if a∈K then K else remove K t
 | .CCX a b t=>if a∈K ∨ b∈K then K else remove K t
 | .measureX t _ _=>if t∈tracked then t::remove K t else remove K t

def emit (K:List Wire):Instr→Program
 | .CCX a b t=>if a∈K ∨ b∈K then [] else [.CCX a b t]
 | i=>[i]

theorem zero_remove(K:List Wire)(i:Instr)(s:State)(m:List Bool)(hz:Zero K s):
 Zero (remove K (targetOf i)) (run [i] m s):=by
 intro q hq
 have h:=List.mem_filter.mp hq
 exact (single_target_preserves q i s m (by simpa using Ne.symm (of_decide_eq_true h.2))).trans (hz q h.1)

theorem cx_zero(a t:Wire)(s:State)(m:List Bool)(hz:s.basis a=false):
 run [.CX a t] m s=s:=by simp [run,hz,writeBit]
theorem ccx_zero(a b t:Wire)(s:State)(m:List Bool)(hz:s.basis a=false ∨ s.basis b=false):
 run [.CCX a b t] m s=s:=by rcases hz with hz|hz <;> simp [run,hz,writeBit]

theorem next_zero(K:List Wire)(i:Instr)(s:State)(m:List Bool)(hz:Zero K s):
 Zero (next K i) (run [i] m s):=by
 cases i with
 | X t=>simpa only [next,targetOf] using zero_remove K (.X t) s m hz
 | CX a t=>
  by_cases ha:a∈K
  · simp only [next,if_pos ha]
    rw [cx_zero a t s m (hz a ha)]
    exact hz
  · simpa only [next,if_neg ha] using zero_remove K (.CX a t) s m hz
 | CCX a b t=>
  by_cases h:a∈K ∨ b∈K
  · simp only [next,if_pos h]
    rw [ccx_zero a b t s m (h.elim (fun h=>Or.inl (hz a h)) (fun h=>Or.inr (hz b h)))]
    exact hz
  · simpa only [next,if_neg h] using zero_remove K (.CCX a b t) s m hz
 | measureX t c0 c1=>
  by_cases ht:t∈tracked
  · intro q hq
    simp only [next,if_pos ht,List.mem_cons] at hq
    rcases hq with rfl|hq
    · simp [run,measureAndCorrect,writeBit]
    · exact zero_remove K (.measureX t c0 c1) s m hz q hq
  · simpa only [next,if_neg ht] using zero_remove K (.measureX t c0 c1) s m hz

theorem emit_eq(K:List Wire)(i:Instr)(s:State)(m:List Bool)(hz:Zero K s):
 run (emit K i) m s=run [i] m s:=by
 cases i with
 | X t=>rfl
 | CX a t=>rfl
 | measureX t c0 c1=>rfl
 | CCX a b t=>
  by_cases h:a∈K ∨ b∈K
  · simp only [emit,if_pos h,run]
    exact (ccx_zero a b t s m (h.elim (fun h=>Or.inl (hz a h)) (fun h=>Or.inr (hz b h)))).symm
  · simp only [emit,if_neg h]

theorem majority_zero(K:List Wire)(a b c d:Wire)(nd:[a,b,c,d].Nodup)
 (s:State)(m:List Bool)(hz:Zero K s):Zero (remove K d) (run (majority a b c d) m s):=by
 rw [majority_correct a b c d nd s m]
 intro q hq
 have h:=List.mem_filter.mp hq
 simpa [writeBit,Function.update_apply,of_decide_eq_true h.2,Ne.symm (of_decide_eq_true h.2)] using hz q h.1




end ECDSAAdd.Entrant.KnownSparseFold

end

-- Verified component KnownSparseCert
section
open ECDSAAdd ECDSAAdd.Entrant
namespace ECDSAAdd.Entrant.KnownSparseFold
open Arithmetic ZeroReadDevelop
set_option autoImplicit false

set_option maxRecDepth 100000
set_option maxHeartbeats 50000000
set_option linter.unusedSimpArgs false

def removed(K:List Wire):Instr→Nat
 | .CCX a b _=>if a∈K ∨ b∈K then 1 else 0
 | _=>0

theorem emit_counts(K:List Wire)(i:Instr):
 toffoliCount (emit K i)+removed K i=toffoliCount [i] ∧
 measurementCount (emit K i)=measurementCount [i]:=by
 cases i with
 | X t=>exact ⟨rfl,rfl⟩
 | CX a t=>exact ⟨rfl,rfl⟩
 | measureX t c0 c1=>exact ⟨rfl,rfl⟩
 | CCX a b t=>by_cases h:a∈K ∨ b∈K <;> simp [emit,removed,h,toffoliCount,measurementCount]

theorem emit_sublist(K:List Wire)(i:Instr):(emit K i).Sublist [i]:=by
 cases i with
 | X t=>exact List.Sublist.refl _
 | CX a t=>exact List.Sublist.refl _
 | measureX t c0 c1=>exact List.Sublist.refl _
 | CCX a b t=>by_cases h:a∈K ∨ b∈K <;> simp [emit,h]

inductive Cert : List Wire→Program→Program→List Wire→Nat→Prop
 | nil(K):Cert K [] [] K 0
 | normal(K)(i)(p r)(Kf)(n)(tail:Cert (next K i) p r Kf n):
  Cert K (i::p) (emit K i++r) Kf (removed K i+n)
 | maj(K)(a b c d)(p r)(Kf)(n)(nd:[a,b,c,d].Nodup)
  (tail:Cert (remove K d) p r Kf n):
  Cert K (majority a b c d++p) (majority a b c d++r) Kf n

theorem Cert.correct(K:List Wire)(p r:Program)(Kf:List Wire)(n:Nat)(h:Cert K p r Kf n)
 (s:State)(m:List Bool)(hz:Zero K s):run r m s=run p m s ∧ Zero Kf (run p m s):=by
 induction h generalizing s m with
 | nil K=>exact ⟨rfl,hz⟩
 | normal K i p r Kf n tail ih=>
  have z:=next_zero K i s m hz
  have hi:=ih (run [i] m s) (m.drop (measurementCount [i])) z
  have mm:measurementCount (emit K i)=measurementCount [i]:=(emit_counts K i).2
  constructor
  · change run (emit K i++r) m s=run ([i]++p) m s
    rw [run_cat,run_cat,mm,emit_eq K i s m hz]
    exact hi.1
  · change Zero Kf (run ([i]++p) m s)
    rw [run_cat]
    exact hi.2
 | maj K a b c d p r Kf n nd tail ih=>
  have z:=majority_zero K a b c d nd s m hz
  have hi:=ih (run (majority a b c d) m s) (m.drop (measurementCount (majority a b c d))) z
  constructor
  · rw [run_cat,run_cat]
    exact hi.1
  · rw [run_cat]
    exact hi.2

theorem Cert.counts(K:List Wire)(p r:Program)(Kf:List Wire)(n:Nat)(h:Cert K p r Kf n):
 toffoliCount r+n=toffoliCount p ∧ measurementCount r=measurementCount p:=by
 induction h with
 | nil K=>exact ⟨rfl,rfl⟩
 | normal K i p r Kf n tail ih=>
  have e:=emit_counts K i
  change toffoliCount (emit K i++r)+(removed K i+n)=toffoliCount ([i]++p) ∧
   measurementCount (emit K i++r)=measurementCount ([i]++p)
  simp only [toffoliCount_append,measurementCount_append]
  exact ⟨by omega,by omega⟩
 | maj K a b c d p r Kf n nd tail ih=>
  simp only [toffoliCount_append,measurementCount_append]
  exact ⟨by omega,by omega⟩

theorem Cert.sublist(K:List Wire)(p r:Program)(Kf:List Wire)(n:Nat)(h:Cert K p r Kf n):r.Sublist p:=by
 induction h with
 | nil K=>exact List.Sublist.refl _
 | normal K i p r Kf n tail ih=>exact (emit_sublist K i).append ih
 | maj K a b c d p r Kf n nd tail ih=>exact (List.Sublist.refl _).append ih

theorem Cert.append(K Kmid Kf:List Wire)(p r p' r':Program)(n n':Nat)
 (h:Cert K p r Kmid n)(h':Cert Kmid p' r' Kf n'):
 Cert K (p++p') (r++r') Kf (n+n'):=by
 induction h with
 | nil K=>simpa using h'
 | normal K i p r Kmid n tail ih=>
  simpa only [List.cons_append,List.append_assoc,Nat.add_assoc] using Cert.normal K i (p++p') (r++r') Kf (n+n') (ih h')
 | maj K a b c d p r Kmid n nd tail ih=>
  simpa only [List.append_assoc] using Cert.maj K a b c d (p++p') (r++r') Kf (n+n') nd (ih h')





end ECDSAAdd.Entrant.KnownSparseFold

end

-- Verified component KnownSparseCompiler
section
open ECDSAAdd ECDSAAdd.Entrant
namespace ECDSAAdd.Entrant.KnownSparseFold
open Arithmetic ZeroReadDevelop
set_option autoImplicit false

set_option maxRecDepth 100000
set_option maxHeartbeats 50000000
set_option linter.unusedSimpArgs false

structure Checked(K:List Wire)(p:Program) where
 out:Program
 final:List Wire
 saved:Nat
 proof:Cert K p out final saved

def normal(K:List Wire)(i:Instr)(p:Program)(r:Option (Checked (next K i) p)):
 Option (Checked K (i::p)):=r.map (fun v=>⟨emit K i++v.out,v.final,removed K i+v.saved,Cert.normal K i p v.out v.final v.saved v.proof⟩)

def compileFuel(K:List Wire):Nat→(p:Program)→Option (Checked K p)
 | 0,_=>none
 | _+1,[]=>some ⟨[],K,0,Cert.nil K⟩
 | n+1,.CX a b::.CX aa c::.CCX bb cc d::i3::i4::i5::rest=>
  if hm:(Instr.CX a b::.CX aa c::.CCX bb cc d::i3::i4::i5::rest).take 6=majority a b c d ∧ [a,b,c,d].Nodup then
   match compileFuel (remove K d) n rest with
   | none=>none
   | some r=>some ⟨majority a b c d++r.out,r.final,r.saved,by
      have hp:(Instr.CX a b::.CX aa c::.CCX bb cc d::i3::i4::i5::rest)=majority a b c d++rest:=by
       calc
        _=(Instr.CX a b::.CX aa c::.CCX bb cc d::i3::i4::i5::rest).take 6++
          (Instr.CX a b::.CX aa c::.CCX bb cc d::i3::i4::i5::rest).drop 6:=(List.take_append_drop 6 _).symm
        _=majority a b c d++rest:=by rw [hm.1];rfl
      simpa only [←hp] using Cert.maj K a b c d rest r.out r.final r.saved hm.2 r.proof⟩
  else normal K (.CX a b) (.CX aa c::.CCX bb cc d::i3::i4::i5::rest)
   (compileFuel (next K (.CX a b)) n (.CX aa c::.CCX bb cc d::i3::i4::i5::rest))
 | n+1,i::rest=>normal K i rest (compileFuel (next K i) n rest)

-- assemble.py: dropped ECDSAAdd.Entrant.KnownSparseFold.majorityHead
-- assemble.py: dropped ECDSAAdd.Entrant.KnownSparseFold.cutAux
end ECDSAAdd.Entrant.KnownSparseFold

end

-- Verified component KnownSparseApply
section
open ECDSAAdd ECDSAAdd.Entrant
namespace ECDSAAdd.Entrant.KnownSparseFold
open Arithmetic
set_option autoImplicit false

set_option maxRecDepth 100000
set_option maxHeartbeats 50000000


























end ECDSAAdd.Entrant.KnownSparseFold

end

-- Verified component KnownSparseResult
section
open ECDSAAdd ECDSAAdd.Entrant
namespace ECDSAAdd.Entrant.KnownSparseFold
set_option autoImplicit false

set_option maxRecDepth 100000
set_option maxHeartbeats 50000000

theorem result_isSome {α β:Type}(o:Option α)(f:α→β)(v:β)(h:o.map f=some v):o.isSome=true:=by
 cases o with
 | none=>simp at h
 | some a=>rfl

def fromResult {α β:Type}(o:Option α)(f:α→β)(v:β)(h:o.map f=some v):α:=
 o.get (result_isSome o f v h)

theorem fromResult_eq {α β:Type}(o:Option α)(f:α→β)(v:β)(h:o.map f=some v):
 f (fromResult o f v h)=v:=by
 cases o with
 | none=>simp at h
 | some a=>exact Option.some.inj h

structure ExactChecked(K:List Wire)(p:Program)(Kf:List Wire)(n:Nat) where
 out:Program
 proof:Cert K p out Kf n

def normalize(K:List Wire)(p:Program)(Kf:List Wire)(n:Nat)(o:Option (Checked K p))
 (h:o.map (fun r=>(r.saved,r.final))=some (n,Kf)):ExactChecked K p Kf n:=
 let r:=fromResult o (fun r=>(r.saved,r.final)) (n,Kf) h
 have he:(r.saved,r.final)=(n,Kf):=fromResult_eq o (fun r=>(r.saved,r.final)) (n,Kf) h
 ⟨r.out,by
   have hs:r.saved=n:=congrArg Prod.fst he
   have hf:r.final=Kf:=congrArg Prod.snd he
   simpa only [hs,hf] using r.proof⟩

def ExactChecked.append(K Km Kf:List Wire)(p q:Program)(n m:Nat)
 (a:ExactChecked K p Km n)(b:ExactChecked Km q Kf m):ExactChecked K (p++q) Kf (n+m):=
 ⟨a.out++b.out,Cert.append K Km Kf p a.out q b.out n m a.proof b.proof⟩

end ECDSAAdd.Entrant.KnownSparseFold

end

-- Verified component KnownCMidStaged
section
open ECDSAAdd ECDSAAdd.Entrant
namespace ECDSAAdd.Entrant.KnownCMidStaged
open Arithmetic KnownSparseFold
set_option autoImplicit false

set_option maxRecDepth 100000
set_option maxHeartbeats 50000000
set_option linter.unusedSimpArgs false
def known0:List Wire:=[4373,4374,4375,4376,4760]
def known1:List Wire:=[4760]
def known2:List Wire:=[4760]
def known3:List Wire:=[4373,4374,4375,4376,4760]
def known4:List Wire:=[4373,4374,4375,4376,4760]
def known5:List Wire:=[4373,4374,4375,4376,4760]
def known6:List Wire:=[4373,4374,4375,4376,4760]
def known7:List Wire:=[4373,4374,4375,4376,4760]
def known8:List Wire:=[4373,4374,4375,4376,4760]
def known9:List Wire:=[4373,4374,4375,4376,4760]
def known10:List Wire:=[4373,4374,4375,4376,4760]
def known11:List Wire:=[4373,4374,4375,4376,4760]
def known12:List Wire:=[4373,4374,4375,4376,4760]
def known13:List Wire:=[4373,4374,4375,4376,4760]
def known14:List Wire:=[4373,4374,4375,4376,4760]
def known15:List Wire:=[4373,4374,4375,4376,4760]
def known16:List Wire:=[4373,4374,4375,4376,4760]
def known17:List Wire:=[4373,4374,4375,4376,4760]
def known18:List Wire:=[4373,4374,4375,4376,4760]
def known19:List Wire:=[4373,4374,4375,4376,4760]
def known20:List Wire:=[4760]
def known21:List Wire:=[4760]
def known22:List Wire:=[4760]
def known23:List Wire:=[4760]
def known24:List Wire:=[4760]
def known25:List Wire:=[4760]
def known26:List Wire:=[4760]
def known27:List Wire:=[4760]
def known28:List Wire:=[4760]
def known29:List Wire:=[4760]
def known30:List Wire:=[4760]
def known31:List Wire:=[4760]
def known32:List Wire:=[4760]
def known33:List Wire:=[4760]
def known34:List Wire:=[4760]
def known35:List Wire:=[4760]
def known36:List Wire:=[4760]
def known37:List Wire:=[4760]
def known38:List Wire:=[4373,4374,4375,4376,4760]
def known39:List Wire:=[4373,4374,4375,4376,4760]
def known40:List Wire:=[4373,4374,4375,4376,4760]
def known41:List Wire:=[4373,4374,4375,4376,4760]
def known42:List Wire:=[4373,4374,4375,4376,4760]
def known43:List Wire:=[4373,4374,4375,4376,4760]
def known44:List Wire:=[4373,4374,4375,4376,4760]
def known45:List Wire:=[4373,4374,4375,4376,4760]
def known46:List Wire:=[4373,4374,4375,4376,4760]
def known47:List Wire:=[4373,4374,4375,4376,4760]
def known48:List Wire:=[4373,4374,4375,4376,4760]
def known49:List Wire:=[4373,4374,4375,4376,4760]
def known50:List Wire:=[4373,4374,4375,4376,4760]
def known51:List Wire:=[4373,4374,4375,4376,4760]
def known52:List Wire:=[4373,4374,4375,4376,4760]
def known53:List Wire:=[4373,4374,4375,4376,4760]
def known54:List Wire:=[4373,4374,4375,4376,4760]
def known55:List Wire:=[4373,4374,4375,4376,4760]
def known56:List Wire:=[4373,4374,4375,4376,4760]
def known57:List Wire:=[4376,4760]
def known58:List Wire:=[4760]
def known59:List Wire:=[4760]
def known60:List Wire:=[4373,4374,4375,4376,4760]
theorem result0:(compileFuel known0 127 block0).map (fun r=>(r.saved,r.final))=some (0,known1):=by decide +kernel
def opt0:ExactChecked known0 block0 known1 0:=normalize _ _ _ _ _ result0
theorem result1:(compileFuel known1 129 block1).map (fun r=>(r.saved,r.final))=some (0,known2):=by decide +kernel
def opt1:ExactChecked known1 block1 known2 0:=normalize _ _ _ _ _ result1
theorem result2:(compileFuel known2 129 block2).map (fun r=>(r.saved,r.final))=some (0,known3):=by decide +kernel
def opt2:ExactChecked known2 block2 known3 0:=normalize _ _ _ _ _ result2
theorem result3:(compileFuel known3 129 block3).map (fun r=>(r.saved,r.final))=some (0,known4):=by decide +kernel
def opt3:ExactChecked known3 block3 known4 0:=normalize _ _ _ _ _ result3
theorem result4:(compileFuel known4 129 block4).map (fun r=>(r.saved,r.final))=some (0,known5):=by decide +kernel
def opt4:ExactChecked known4 block4 known5 0:=normalize _ _ _ _ _ result4
theorem result5:(compileFuel known5 126 block5).map (fun r=>(r.saved,r.final))=some (4,known6):=by decide +kernel
def opt5:ExactChecked known5 block5 known6 4:=normalize _ _ _ _ _ result5
theorem result6:(compileFuel known6 127 block6).map (fun r=>(r.saved,r.final))=some (0,known7):=by decide +kernel
def opt6:ExactChecked known6 block6 known7 0:=normalize _ _ _ _ _ result6
theorem result7:(compileFuel known7 127 block7).map (fun r=>(r.saved,r.final))=some (0,known8):=by decide +kernel
def opt7:ExactChecked known7 block7 known8 0:=normalize _ _ _ _ _ result7
theorem result8:(compileFuel known8 127 block8).map (fun r=>(r.saved,r.final))=some (0,known9):=by decide +kernel
def opt8:ExactChecked known8 block8 known9 0:=normalize _ _ _ _ _ result8
theorem result9:(compileFuel known9 127 block9).map (fun r=>(r.saved,r.final))=some (0,known10):=by decide +kernel
def opt9:ExactChecked known9 block9 known10 0:=normalize _ _ _ _ _ result9
theorem result10:(compileFuel known10 127 block10).map (fun r=>(r.saved,r.final))=some (0,known11):=by decide +kernel
def opt10:ExactChecked known10 block10 known11 0:=normalize _ _ _ _ _ result10
theorem result11:(compileFuel known11 127 block11).map (fun r=>(r.saved,r.final))=some (0,known12):=by decide +kernel
def opt11:ExactChecked known11 block11 known12 0:=normalize _ _ _ _ _ result11
theorem result12:(compileFuel known12 127 block12).map (fun r=>(r.saved,r.final))=some (0,known13):=by decide +kernel
def opt12:ExactChecked known12 block12 known13 0:=normalize _ _ _ _ _ result12
theorem result13:(compileFuel known13 129 block13).map (fun r=>(r.saved,r.final))=some (0,known14):=by decide +kernel
def opt13:ExactChecked known13 block13 known14 0:=normalize _ _ _ _ _ result13
theorem result14:(compileFuel known14 129 block14).map (fun r=>(r.saved,r.final))=some (0,known15):=by decide +kernel
def opt14:ExactChecked known14 block14 known15 0:=normalize _ _ _ _ _ result14
theorem result15:(compileFuel known15 129 block15).map (fun r=>(r.saved,r.final))=some (0,known16):=by decide +kernel
def opt15:ExactChecked known15 block15 known16 0:=normalize _ _ _ _ _ result15
theorem result16:(compileFuel known16 129 block16).map (fun r=>(r.saved,r.final))=some (0,known17):=by decide +kernel
def opt16:ExactChecked known16 block16 known17 0:=normalize _ _ _ _ _ result16
theorem result17:(compileFuel known17 129 block17).map (fun r=>(r.saved,r.final))=some (0,known18):=by decide +kernel
def opt17:ExactChecked known17 block17 known18 0:=normalize _ _ _ _ _ result17
theorem result18:(compileFuel known18 129 block18).map (fun r=>(r.saved,r.final))=some (0,known19):=by decide +kernel
def opt18:ExactChecked known18 block18 known19 0:=normalize _ _ _ _ _ result18
theorem result19:(compileFuel known19 125 block19).map (fun r=>(r.saved,r.final))=some (0,known20):=by decide +kernel
def opt19:ExactChecked known19 block19 known20 0:=normalize _ _ _ _ _ result19
theorem result20:(compileFuel known20 128 block20).map (fun r=>(r.saved,r.final))=some (0,known21):=by decide +kernel
def opt20:ExactChecked known20 block20 known21 0:=normalize _ _ _ _ _ result20
theorem result21:(compileFuel known21 127 block21).map (fun r=>(r.saved,r.final))=some (0,known22):=by decide +kernel
def opt21:ExactChecked known21 block21 known22 0:=normalize _ _ _ _ _ result21
theorem result22:(compileFuel known22 127 block22).map (fun r=>(r.saved,r.final))=some (0,known23):=by decide +kernel
def opt22:ExactChecked known22 block22 known23 0:=normalize _ _ _ _ _ result22
theorem result23:(compileFuel known23 127 block23).map (fun r=>(r.saved,r.final))=some (0,known24):=by decide +kernel
def opt23:ExactChecked known23 block23 known24 0:=normalize _ _ _ _ _ result23
theorem result24:(compileFuel known24 127 block24).map (fun r=>(r.saved,r.final))=some (0,known25):=by decide +kernel
def opt24:ExactChecked known24 block24 known25 0:=normalize _ _ _ _ _ result24
theorem result25:(compileFuel known25 127 block25).map (fun r=>(r.saved,r.final))=some (0,known26):=by decide +kernel
def opt25:ExactChecked known25 block25 known26 0:=normalize _ _ _ _ _ result25
theorem result26:(compileFuel known26 127 block26).map (fun r=>(r.saved,r.final))=some (0,known27):=by decide +kernel
def opt26:ExactChecked known26 block26 known27 0:=normalize _ _ _ _ _ result26
theorem result27:(compileFuel known27 127 block27).map (fun r=>(r.saved,r.final))=some (0,known28):=by decide +kernel
def opt27:ExactChecked known27 block27 known28 0:=normalize _ _ _ _ _ result27
theorem result28:(compileFuel known28 127 block28).map (fun r=>(r.saved,r.final))=some (0,known29):=by decide +kernel
def opt28:ExactChecked known28 block28 known29 0:=normalize _ _ _ _ _ result28
theorem result29:(compileFuel known29 127 block29).map (fun r=>(r.saved,r.final))=some (0,known30):=by decide +kernel
def opt29:ExactChecked known29 block29 known30 0:=normalize _ _ _ _ _ result29
theorem result30:(compileFuel known30 127 block30).map (fun r=>(r.saved,r.final))=some (0,known31):=by decide +kernel
def opt30:ExactChecked known30 block30 known31 0:=normalize _ _ _ _ _ result30
theorem result31:(compileFuel known31 129 block31).map (fun r=>(r.saved,r.final))=some (0,known32):=by decide +kernel
def opt31:ExactChecked known31 block31 known32 0:=normalize _ _ _ _ _ result31
theorem result32:(compileFuel known32 129 block32).map (fun r=>(r.saved,r.final))=some (0,known33):=by decide +kernel
def opt32:ExactChecked known32 block32 known33 0:=normalize _ _ _ _ _ result32
theorem result33:(compileFuel known33 129 block33).map (fun r=>(r.saved,r.final))=some (0,known34):=by decide +kernel
def opt33:ExactChecked known33 block33 known34 0:=normalize _ _ _ _ _ result33
theorem result34:(compileFuel known34 129 block34).map (fun r=>(r.saved,r.final))=some (0,known35):=by decide +kernel
def opt34:ExactChecked known34 block34 known35 0:=normalize _ _ _ _ _ result34
theorem result35:(compileFuel known35 129 block35).map (fun r=>(r.saved,r.final))=some (0,known36):=by decide +kernel
def opt35:ExactChecked known35 block35 known36 0:=normalize _ _ _ _ _ result35
theorem result36:(compileFuel known36 129 block36).map (fun r=>(r.saved,r.final))=some (0,known37):=by decide +kernel
def opt36:ExactChecked known36 block36 known37 0:=normalize _ _ _ _ _ result36
theorem result37:(compileFuel known37 129 block37).map (fun r=>(r.saved,r.final))=some (4,known38):=by decide +kernel
def opt37:ExactChecked known37 block37 known38 4:=normalize _ _ _ _ _ result37
theorem result38:(compileFuel known38 129 block38).map (fun r=>(r.saved,r.final))=some (0,known39):=by decide +kernel
def opt38:ExactChecked known38 block38 known39 0:=normalize _ _ _ _ _ result38
theorem result39:(compileFuel known39 129 block39).map (fun r=>(r.saved,r.final))=some (0,known40):=by decide +kernel
def opt39:ExactChecked known39 block39 known40 0:=normalize _ _ _ _ _ result39
theorem result40:(compileFuel known40 129 block40).map (fun r=>(r.saved,r.final))=some (0,known41):=by decide +kernel
def opt40:ExactChecked known40 block40 known41 0:=normalize _ _ _ _ _ result40
theorem result41:(compileFuel known41 129 block41).map (fun r=>(r.saved,r.final))=some (0,known42):=by decide +kernel
def opt41:ExactChecked known41 block41 known42 0:=normalize _ _ _ _ _ result41
theorem result42:(compileFuel known42 129 block42).map (fun r=>(r.saved,r.final))=some (0,known43):=by decide +kernel
def opt42:ExactChecked known42 block42 known43 0:=normalize _ _ _ _ _ result42
theorem result43:(compileFuel known43 129 block43).map (fun r=>(r.saved,r.final))=some (0,known44):=by decide +kernel
def opt43:ExactChecked known43 block43 known44 0:=normalize _ _ _ _ _ result43
theorem result44:(compileFuel known44 129 block44).map (fun r=>(r.saved,r.final))=some (0,known45):=by decide +kernel
def opt44:ExactChecked known44 block44 known45 0:=normalize _ _ _ _ _ result44
theorem result45:(compileFuel known45 129 block45).map (fun r=>(r.saved,r.final))=some (0,known46):=by decide +kernel
def opt45:ExactChecked known45 block45 known46 0:=normalize _ _ _ _ _ result45
theorem result46:(compileFuel known46 129 block46).map (fun r=>(r.saved,r.final))=some (0,known47):=by decide +kernel
def opt46:ExactChecked known46 block46 known47 0:=normalize _ _ _ _ _ result46
theorem result47:(compileFuel known47 129 block47).map (fun r=>(r.saved,r.final))=some (0,known48):=by decide +kernel
def opt47:ExactChecked known47 block47 known48 0:=normalize _ _ _ _ _ result47
theorem result48:(compileFuel known48 129 block48).map (fun r=>(r.saved,r.final))=some (0,known49):=by decide +kernel
def opt48:ExactChecked known48 block48 known49 0:=normalize _ _ _ _ _ result48
theorem result49:(compileFuel known49 129 block49).map (fun r=>(r.saved,r.final))=some (0,known50):=by decide +kernel
def opt49:ExactChecked known49 block49 known50 0:=normalize _ _ _ _ _ result49
theorem result50:(compileFuel known50 129 block50).map (fun r=>(r.saved,r.final))=some (0,known51):=by decide +kernel
def opt50:ExactChecked known50 block50 known51 0:=normalize _ _ _ _ _ result50
theorem result51:(compileFuel known51 129 block51).map (fun r=>(r.saved,r.final))=some (0,known52):=by decide +kernel
def opt51:ExactChecked known51 block51 known52 0:=normalize _ _ _ _ _ result51
theorem result52:(compileFuel known52 129 block52).map (fun r=>(r.saved,r.final))=some (0,known53):=by decide +kernel
def opt52:ExactChecked known52 block52 known53 0:=normalize _ _ _ _ _ result52
theorem result53:(compileFuel known53 129 block53).map (fun r=>(r.saved,r.final))=some (0,known54):=by decide +kernel
def opt53:ExactChecked known53 block53 known54 0:=normalize _ _ _ _ _ result53
theorem result54:(compileFuel known54 129 block54).map (fun r=>(r.saved,r.final))=some (0,known55):=by decide +kernel
def opt54:ExactChecked known54 block54 known55 0:=normalize _ _ _ _ _ result54
theorem result55:(compileFuel known55 129 block55).map (fun r=>(r.saved,r.final))=some (0,known56):=by decide +kernel
def opt55:ExactChecked known55 block55 known56 0:=normalize _ _ _ _ _ result55
theorem result56:(compileFuel known56 129 block56).map (fun r=>(r.saved,r.final))=some (0,known57):=by decide +kernel
def opt56:ExactChecked known56 block56 known57 0:=normalize _ _ _ _ _ result56
theorem result57:(compileFuel known57 127 block57).map (fun r=>(r.saved,r.final))=some (0,known58):=by decide +kernel
def opt57:ExactChecked known57 block57 known58 0:=normalize _ _ _ _ _ result57
theorem result58:(compileFuel known58 129 block58).map (fun r=>(r.saved,r.final))=some (0,known59):=by decide +kernel
def opt58:ExactChecked known58 block58 known59 0:=normalize _ _ _ _ _ result58
theorem result59:(compileFuel known59 72 block59).map (fun r=>(r.saved,r.final))=some (0,known60):=by decide +kernel
def opt59:ExactChecked known59 block59 known60 0:=normalize _ _ _ _ _ result59
def join1_3Opt:ExactChecked known1 join1_3 known3 0:=ExactChecked.append _ _ _ _ _ _ _ opt1 opt2
def join0_3Opt:ExactChecked known0 join0_3 known3 0:=ExactChecked.append _ _ _ _ _ _ _ opt0 join1_3Opt
def join3_5Opt:ExactChecked known3 join3_5 known5 0:=ExactChecked.append _ _ _ _ _ _ _ opt3 opt4
def join5_7Opt:ExactChecked known5 join5_7 known7 4:=ExactChecked.append _ _ _ _ _ _ _ opt5 opt6
def join3_7Opt:ExactChecked known3 join3_7 known7 4:=ExactChecked.append _ _ _ _ _ _ _ join3_5Opt join5_7Opt
def join0_7Opt:ExactChecked known0 join0_7 known7 4:=ExactChecked.append _ _ _ _ _ _ _ join0_3Opt join3_7Opt
def join7_9Opt:ExactChecked known7 join7_9 known9 0:=ExactChecked.append _ _ _ _ _ _ _ opt7 opt8
def join9_11Opt:ExactChecked known9 join9_11 known11 0:=ExactChecked.append _ _ _ _ _ _ _ opt9 opt10
def join7_11Opt:ExactChecked known7 join7_11 known11 0:=ExactChecked.append _ _ _ _ _ _ _ join7_9Opt join9_11Opt
def join11_13Opt:ExactChecked known11 join11_13 known13 0:=ExactChecked.append _ _ _ _ _ _ _ opt11 opt12
def join13_15Opt:ExactChecked known13 join13_15 known15 0:=ExactChecked.append _ _ _ _ _ _ _ opt13 opt14
def join11_15Opt:ExactChecked known11 join11_15 known15 0:=ExactChecked.append _ _ _ _ _ _ _ join11_13Opt join13_15Opt
def join7_15Opt:ExactChecked known7 join7_15 known15 0:=ExactChecked.append _ _ _ _ _ _ _ join7_11Opt join11_15Opt
def join0_15Opt:ExactChecked known0 join0_15 known15 4:=ExactChecked.append _ _ _ _ _ _ _ join0_7Opt join7_15Opt
def join16_18Opt:ExactChecked known16 join16_18 known18 0:=ExactChecked.append _ _ _ _ _ _ _ opt16 opt17
def join15_18Opt:ExactChecked known15 join15_18 known18 0:=ExactChecked.append _ _ _ _ _ _ _ opt15 join16_18Opt
def join18_20Opt:ExactChecked known18 join18_20 known20 0:=ExactChecked.append _ _ _ _ _ _ _ opt18 opt19
def join20_22Opt:ExactChecked known20 join20_22 known22 0:=ExactChecked.append _ _ _ _ _ _ _ opt20 opt21
def join18_22Opt:ExactChecked known18 join18_22 known22 0:=ExactChecked.append _ _ _ _ _ _ _ join18_20Opt join20_22Opt
def join15_22Opt:ExactChecked known15 join15_22 known22 0:=ExactChecked.append _ _ _ _ _ _ _ join15_18Opt join18_22Opt
def join22_24Opt:ExactChecked known22 join22_24 known24 0:=ExactChecked.append _ _ _ _ _ _ _ opt22 opt23
def join24_26Opt:ExactChecked known24 join24_26 known26 0:=ExactChecked.append _ _ _ _ _ _ _ opt24 opt25
def join22_26Opt:ExactChecked known22 join22_26 known26 0:=ExactChecked.append _ _ _ _ _ _ _ join22_24Opt join24_26Opt
def join26_28Opt:ExactChecked known26 join26_28 known28 0:=ExactChecked.append _ _ _ _ _ _ _ opt26 opt27
def join28_30Opt:ExactChecked known28 join28_30 known30 0:=ExactChecked.append _ _ _ _ _ _ _ opt28 opt29
def join26_30Opt:ExactChecked known26 join26_30 known30 0:=ExactChecked.append _ _ _ _ _ _ _ join26_28Opt join28_30Opt
def join22_30Opt:ExactChecked known22 join22_30 known30 0:=ExactChecked.append _ _ _ _ _ _ _ join22_26Opt join26_30Opt
def join15_30Opt:ExactChecked known15 join15_30 known30 0:=ExactChecked.append _ _ _ _ _ _ _ join15_22Opt join22_30Opt
def join0_30Opt:ExactChecked known0 join0_30 known30 4:=ExactChecked.append _ _ _ _ _ _ _ join0_15Opt join15_30Opt
def join31_33Opt:ExactChecked known31 join31_33 known33 0:=ExactChecked.append _ _ _ _ _ _ _ opt31 opt32
def join30_33Opt:ExactChecked known30 join30_33 known33 0:=ExactChecked.append _ _ _ _ _ _ _ opt30 join31_33Opt
def join33_35Opt:ExactChecked known33 join33_35 known35 0:=ExactChecked.append _ _ _ _ _ _ _ opt33 opt34
def join35_37Opt:ExactChecked known35 join35_37 known37 0:=ExactChecked.append _ _ _ _ _ _ _ opt35 opt36
def join33_37Opt:ExactChecked known33 join33_37 known37 0:=ExactChecked.append _ _ _ _ _ _ _ join33_35Opt join35_37Opt
def join30_37Opt:ExactChecked known30 join30_37 known37 0:=ExactChecked.append _ _ _ _ _ _ _ join30_33Opt join33_37Opt
def join37_39Opt:ExactChecked known37 join37_39 known39 4:=ExactChecked.append _ _ _ _ _ _ _ opt37 opt38
def join39_41Opt:ExactChecked known39 join39_41 known41 0:=ExactChecked.append _ _ _ _ _ _ _ opt39 opt40
def join37_41Opt:ExactChecked known37 join37_41 known41 4:=ExactChecked.append _ _ _ _ _ _ _ join37_39Opt join39_41Opt
def join41_43Opt:ExactChecked known41 join41_43 known43 0:=ExactChecked.append _ _ _ _ _ _ _ opt41 opt42
def join43_45Opt:ExactChecked known43 join43_45 known45 0:=ExactChecked.append _ _ _ _ _ _ _ opt43 opt44
def join41_45Opt:ExactChecked known41 join41_45 known45 0:=ExactChecked.append _ _ _ _ _ _ _ join41_43Opt join43_45Opt
def join37_45Opt:ExactChecked known37 join37_45 known45 4:=ExactChecked.append _ _ _ _ _ _ _ join37_41Opt join41_45Opt
def join30_45Opt:ExactChecked known30 join30_45 known45 4:=ExactChecked.append _ _ _ _ _ _ _ join30_37Opt join37_45Opt
def join46_48Opt:ExactChecked known46 join46_48 known48 0:=ExactChecked.append _ _ _ _ _ _ _ opt46 opt47
def join45_48Opt:ExactChecked known45 join45_48 known48 0:=ExactChecked.append _ _ _ _ _ _ _ opt45 join46_48Opt
def join48_50Opt:ExactChecked known48 join48_50 known50 0:=ExactChecked.append _ _ _ _ _ _ _ opt48 opt49
def join50_52Opt:ExactChecked known50 join50_52 known52 0:=ExactChecked.append _ _ _ _ _ _ _ opt50 opt51
def join48_52Opt:ExactChecked known48 join48_52 known52 0:=ExactChecked.append _ _ _ _ _ _ _ join48_50Opt join50_52Opt
def join45_52Opt:ExactChecked known45 join45_52 known52 0:=ExactChecked.append _ _ _ _ _ _ _ join45_48Opt join48_52Opt
def join52_54Opt:ExactChecked known52 join52_54 known54 0:=ExactChecked.append _ _ _ _ _ _ _ opt52 opt53
def join54_56Opt:ExactChecked known54 join54_56 known56 0:=ExactChecked.append _ _ _ _ _ _ _ opt54 opt55
def join52_56Opt:ExactChecked known52 join52_56 known56 0:=ExactChecked.append _ _ _ _ _ _ _ join52_54Opt join54_56Opt
def join56_58Opt:ExactChecked known56 join56_58 known58 0:=ExactChecked.append _ _ _ _ _ _ _ opt56 opt57
def join58_60Opt:ExactChecked known58 join58_60 known60 0:=ExactChecked.append _ _ _ _ _ _ _ opt58 opt59
def join56_60Opt:ExactChecked known56 join56_60 known60 0:=ExactChecked.append _ _ _ _ _ _ _ join56_58Opt join58_60Opt
def join52_60Opt:ExactChecked known52 join52_60 known60 0:=ExactChecked.append _ _ _ _ _ _ _ join52_56Opt join56_60Opt
def join45_60Opt:ExactChecked known45 join45_60 known60 0:=ExactChecked.append _ _ _ _ _ _ _ join45_52Opt join52_60Opt
def join30_60Opt:ExactChecked known30 join30_60 known60 4:=ExactChecked.append _ _ _ _ _ _ _ join30_45Opt join45_60Opt
def join0_60Opt:ExactChecked known0 join0_60 known60 8:=ExactChecked.append _ _ _ _ _ _ _ join0_30Opt join30_60Opt
def body:Program:=join0_60Opt.out
-- D1 (gate margin): the compiler output is stated once, in Fold98 (`bank_match`).
theorem literal_verified:ParkAProgramBool.programEq literal (C163Low4Middle.bankChecked.out)=true:=by
 unfold C163Low4Middle.bankChecked
 exact ECDSAAdd.Entrant.D1Opt.get_of_elim C163Low4Middle.bank_match C163Low4Middle.compiled_bank
theorem literal_eq:literal=C163Low4Middle.bankChecked.out:=ParkAProgramBool.programEq_sound _ _ literal_verified
theorem cert:Cert known0 (C163Low4Middle.bankChecked.out) body known60 8:=
 Eq.mp (congrArg (fun P:Program=>Cert known0 P body known60 8) literal_eq) join0_60Opt.proof

end ECDSAAdd.Entrant.KnownCMidStaged

end

-- Verified component KnownAMidStaged
section
open ECDSAAdd ECDSAAdd.Entrant
namespace ECDSAAdd.Entrant.KnownAMidStaged
open Arithmetic KnownSparseFold
set_option autoImplicit false

set_option maxRecDepth 100000
set_option maxHeartbeats 50000000
set_option linter.unusedSimpArgs false
def known0:List Wire:=[4373,4374,4375,4376,4760]
def known1:List Wire:=[4373,4374,4375,4376,4760]
def known2:List Wire:=[4373,4374,4375,4376,4760]
def known3:List Wire:=[4373,4374,4375,4376,4760]
def known4:List Wire:=[4373,4374,4375,4376,4760]
def known5:List Wire:=[4373,4374,4375,4376,4760]
def known6:List Wire:=[4373,4374,4375,4376,4760]
def known7:List Wire:=[4373,4374,4375,4376,4760]
def known8:List Wire:=[4373,4374,4375,4376,4760]
def known9:List Wire:=[4373,4374,4375,4376,4760]
def known10:List Wire:=[4373,4374,4375,4376,4760]
def known11:List Wire:=[4373,4374,4375,4376,4760]
def known12:List Wire:=[4373,4374,4375,4376,4760]
def known13:List Wire:=[4373,4374,4375,4376,4760]
def known14:List Wire:=[4373,4374,4375,4376,4760]
def known15:List Wire:=[4373,4374,4375,4376,4760]
def known16:List Wire:=[4373,4374,4375,4376,4760]
def known17:List Wire:=[4760]
def known18:List Wire:=[4760]
def known19:List Wire:=[4760]
def known20:List Wire:=[4760]
def known21:List Wire:=[4760]
def known22:List Wire:=[4760]
def known23:List Wire:=[4760]
def known24:List Wire:=[4760]
def known25:List Wire:=[4760]
def known26:List Wire:=[4760]
def known27:List Wire:=[4760]
def known28:List Wire:=[4760]
def known29:List Wire:=[4760]
def known30:List Wire:=[4760]
def known31:List Wire:=[4760]
def known32:List Wire:=[4760]
def known33:List Wire:=[4760]
def known34:List Wire:=[4760]
def known35:List Wire:=[4373,4374,4375,4376,4760]
def known36:List Wire:=[4373,4374,4375,4376,4760]
def known37:List Wire:=[4373,4374,4375,4376,4760]
def known38:List Wire:=[4373,4374,4375,4376,4760]
def known39:List Wire:=[4373,4374,4375,4376,4760]
def known40:List Wire:=[4373,4374,4375,4376,4760]
def known41:List Wire:=[4373,4374,4375,4376,4760]
def known42:List Wire:=[4373,4374,4375,4376,4760]
def known43:List Wire:=[4373,4374,4375,4376,4760]
def known44:List Wire:=[4373,4374,4375,4376,4760]
def known45:List Wire:=[4373,4374,4375,4376,4760]
def known46:List Wire:=[4373,4374,4375,4376,4760]
def known47:List Wire:=[4373,4374,4375,4376,4760]
def known48:List Wire:=[4373,4374,4375,4376,4760]
def known49:List Wire:=[4373,4374,4375,4376,4760]
def known50:List Wire:=[4373,4374,4375,4376,4760]
def known51:List Wire:=[4373,4374,4375,4376,4760]
def known52:List Wire:=[4373,4374,4375,4376,4760]
def known53:List Wire:=[4373,4374,4375,4376,4760]
def known54:List Wire:=[4373,4374,4375,4376,4760]
theorem result0:(compileFuel known0 129 block0).map (fun r=>(r.saved,r.final))=some (0,known1):=by decide +kernel
def opt0:ExactChecked known0 block0 known1 0:=normalize _ _ _ _ _ result0
theorem result1:(compileFuel known1 129 block1).map (fun r=>(r.saved,r.final))=some (0,known2):=by decide +kernel
def opt1:ExactChecked known1 block1 known2 0:=normalize _ _ _ _ _ result1
theorem result2:(compileFuel known2 129 block2).map (fun r=>(r.saved,r.final))=some (0,known3):=by decide +kernel
def opt2:ExactChecked known2 block2 known3 0:=normalize _ _ _ _ _ result2
theorem result3:(compileFuel known3 124 block3).map (fun r=>(r.saved,r.final))=some (4,known4):=by decide +kernel
def opt3:ExactChecked known3 block3 known4 4:=normalize _ _ _ _ _ result3
theorem result4:(compileFuel known4 127 block4).map (fun r=>(r.saved,r.final))=some (0,known5):=by decide +kernel
def opt4:ExactChecked known4 block4 known5 0:=normalize _ _ _ _ _ result4
theorem result5:(compileFuel known5 127 block5).map (fun r=>(r.saved,r.final))=some (0,known6):=by decide +kernel
def opt5:ExactChecked known5 block5 known6 0:=normalize _ _ _ _ _ result5
theorem result6:(compileFuel known6 127 block6).map (fun r=>(r.saved,r.final))=some (0,known7):=by decide +kernel
def opt6:ExactChecked known6 block6 known7 0:=normalize _ _ _ _ _ result6
theorem result7:(compileFuel known7 127 block7).map (fun r=>(r.saved,r.final))=some (0,known8):=by decide +kernel
def opt7:ExactChecked known7 block7 known8 0:=normalize _ _ _ _ _ result7
theorem result8:(compileFuel known8 127 block8).map (fun r=>(r.saved,r.final))=some (0,known9):=by decide +kernel
def opt8:ExactChecked known8 block8 known9 0:=normalize _ _ _ _ _ result8
theorem result9:(compileFuel known9 127 block9).map (fun r=>(r.saved,r.final))=some (0,known10):=by decide +kernel
def opt9:ExactChecked known9 block9 known10 0:=normalize _ _ _ _ _ result9
theorem result10:(compileFuel known10 129 block10).map (fun r=>(r.saved,r.final))=some (0,known11):=by decide +kernel
def opt10:ExactChecked known10 block10 known11 0:=normalize _ _ _ _ _ result10
theorem result11:(compileFuel known11 129 block11).map (fun r=>(r.saved,r.final))=some (0,known12):=by decide +kernel
def opt11:ExactChecked known11 block11 known12 0:=normalize _ _ _ _ _ result11
theorem result12:(compileFuel known12 129 block12).map (fun r=>(r.saved,r.final))=some (0,known13):=by decide +kernel
def opt12:ExactChecked known12 block12 known13 0:=normalize _ _ _ _ _ result12
theorem result13:(compileFuel known13 129 block13).map (fun r=>(r.saved,r.final))=some (0,known14):=by decide +kernel
def opt13:ExactChecked known13 block13 known14 0:=normalize _ _ _ _ _ result13
theorem result14:(compileFuel known14 129 block14).map (fun r=>(r.saved,r.final))=some (0,known15):=by decide +kernel
def opt14:ExactChecked known14 block14 known15 0:=normalize _ _ _ _ _ result14
theorem result15:(compileFuel known15 129 block15).map (fun r=>(r.saved,r.final))=some (0,known16):=by decide +kernel
def opt15:ExactChecked known15 block15 known16 0:=normalize _ _ _ _ _ result15
theorem result16:(compileFuel known16 129 block16).map (fun r=>(r.saved,r.final))=some (0,known17):=by decide +kernel
def opt16:ExactChecked known16 block16 known17 0:=normalize _ _ _ _ _ result16
theorem result17:(compileFuel known17 129 block17).map (fun r=>(r.saved,r.final))=some (0,known18):=by decide +kernel
def opt17:ExactChecked known17 block17 known18 0:=normalize _ _ _ _ _ result17
theorem result18:(compileFuel known18 128 block18).map (fun r=>(r.saved,r.final))=some (0,known19):=by decide +kernel
def opt18:ExactChecked known18 block18 known19 0:=normalize _ _ _ _ _ result18
theorem result19:(compileFuel known19 127 block19).map (fun r=>(r.saved,r.final))=some (0,known20):=by decide +kernel
def opt19:ExactChecked known19 block19 known20 0:=normalize _ _ _ _ _ result19
theorem result20:(compileFuel known20 127 block20).map (fun r=>(r.saved,r.final))=some (0,known21):=by decide +kernel
def opt20:ExactChecked known20 block20 known21 0:=normalize _ _ _ _ _ result20
theorem result21:(compileFuel known21 127 block21).map (fun r=>(r.saved,r.final))=some (0,known22):=by decide +kernel
def opt21:ExactChecked known21 block21 known22 0:=normalize _ _ _ _ _ result21
theorem result22:(compileFuel known22 127 block22).map (fun r=>(r.saved,r.final))=some (0,known23):=by decide +kernel
def opt22:ExactChecked known22 block22 known23 0:=normalize _ _ _ _ _ result22
theorem result23:(compileFuel known23 127 block23).map (fun r=>(r.saved,r.final))=some (0,known24):=by decide +kernel
def opt23:ExactChecked known23 block23 known24 0:=normalize _ _ _ _ _ result23
theorem result24:(compileFuel known24 127 block24).map (fun r=>(r.saved,r.final))=some (0,known25):=by decide +kernel
def opt24:ExactChecked known24 block24 known25 0:=normalize _ _ _ _ _ result24
theorem result25:(compileFuel known25 127 block25).map (fun r=>(r.saved,r.final))=some (0,known26):=by decide +kernel
def opt25:ExactChecked known25 block25 known26 0:=normalize _ _ _ _ _ result25
theorem result26:(compileFuel known26 127 block26).map (fun r=>(r.saved,r.final))=some (0,known27):=by decide +kernel
def opt26:ExactChecked known26 block26 known27 0:=normalize _ _ _ _ _ result26
theorem result27:(compileFuel known27 127 block27).map (fun r=>(r.saved,r.final))=some (0,known28):=by decide +kernel
def opt27:ExactChecked known27 block27 known28 0:=normalize _ _ _ _ _ result27
theorem result28:(compileFuel known28 129 block28).map (fun r=>(r.saved,r.final))=some (0,known29):=by decide +kernel
def opt28:ExactChecked known28 block28 known29 0:=normalize _ _ _ _ _ result28
theorem result29:(compileFuel known29 129 block29).map (fun r=>(r.saved,r.final))=some (0,known30):=by decide +kernel
def opt29:ExactChecked known29 block29 known30 0:=normalize _ _ _ _ _ result29
theorem result30:(compileFuel known30 129 block30).map (fun r=>(r.saved,r.final))=some (0,known31):=by decide +kernel
def opt30:ExactChecked known30 block30 known31 0:=normalize _ _ _ _ _ result30
theorem result31:(compileFuel known31 129 block31).map (fun r=>(r.saved,r.final))=some (0,known32):=by decide +kernel
def opt31:ExactChecked known31 block31 known32 0:=normalize _ _ _ _ _ result31
theorem result32:(compileFuel known32 129 block32).map (fun r=>(r.saved,r.final))=some (0,known33):=by decide +kernel
def opt32:ExactChecked known32 block32 known33 0:=normalize _ _ _ _ _ result32
theorem result33:(compileFuel known33 129 block33).map (fun r=>(r.saved,r.final))=some (0,known34):=by decide +kernel
def opt33:ExactChecked known33 block33 known34 0:=normalize _ _ _ _ _ result33
theorem result34:(compileFuel known34 128 block34).map (fun r=>(r.saved,r.final))=some (4,known35):=by decide +kernel
def opt34:ExactChecked known34 block34 known35 4:=normalize _ _ _ _ _ result34
theorem result35:(compileFuel known35 129 block35).map (fun r=>(r.saved,r.final))=some (0,known36):=by decide +kernel
def opt35:ExactChecked known35 block35 known36 0:=normalize _ _ _ _ _ result35
theorem result36:(compileFuel known36 129 block36).map (fun r=>(r.saved,r.final))=some (0,known37):=by decide +kernel
def opt36:ExactChecked known36 block36 known37 0:=normalize _ _ _ _ _ result36
theorem result37:(compileFuel known37 129 block37).map (fun r=>(r.saved,r.final))=some (0,known38):=by decide +kernel
def opt37:ExactChecked known37 block37 known38 0:=normalize _ _ _ _ _ result37
theorem result38:(compileFuel known38 129 block38).map (fun r=>(r.saved,r.final))=some (0,known39):=by decide +kernel
def opt38:ExactChecked known38 block38 known39 0:=normalize _ _ _ _ _ result38
theorem result39:(compileFuel known39 129 block39).map (fun r=>(r.saved,r.final))=some (0,known40):=by decide +kernel
def opt39:ExactChecked known39 block39 known40 0:=normalize _ _ _ _ _ result39
theorem result40:(compileFuel known40 129 block40).map (fun r=>(r.saved,r.final))=some (0,known41):=by decide +kernel
def opt40:ExactChecked known40 block40 known41 0:=normalize _ _ _ _ _ result40
theorem result41:(compileFuel known41 129 block41).map (fun r=>(r.saved,r.final))=some (0,known42):=by decide +kernel
def opt41:ExactChecked known41 block41 known42 0:=normalize _ _ _ _ _ result41
theorem result42:(compileFuel known42 129 block42).map (fun r=>(r.saved,r.final))=some (0,known43):=by decide +kernel
def opt42:ExactChecked known42 block42 known43 0:=normalize _ _ _ _ _ result42
theorem result43:(compileFuel known43 129 block43).map (fun r=>(r.saved,r.final))=some (0,known44):=by decide +kernel
def opt43:ExactChecked known43 block43 known44 0:=normalize _ _ _ _ _ result43
theorem result44:(compileFuel known44 129 block44).map (fun r=>(r.saved,r.final))=some (0,known45):=by decide +kernel
def opt44:ExactChecked known44 block44 known45 0:=normalize _ _ _ _ _ result44
theorem result45:(compileFuel known45 129 block45).map (fun r=>(r.saved,r.final))=some (0,known46):=by decide +kernel
def opt45:ExactChecked known45 block45 known46 0:=normalize _ _ _ _ _ result45
theorem result46:(compileFuel known46 129 block46).map (fun r=>(r.saved,r.final))=some (0,known47):=by decide +kernel
def opt46:ExactChecked known46 block46 known47 0:=normalize _ _ _ _ _ result46
theorem result47:(compileFuel known47 129 block47).map (fun r=>(r.saved,r.final))=some (0,known48):=by decide +kernel
def opt47:ExactChecked known47 block47 known48 0:=normalize _ _ _ _ _ result47
theorem result48:(compileFuel known48 129 block48).map (fun r=>(r.saved,r.final))=some (0,known49):=by decide +kernel
def opt48:ExactChecked known48 block48 known49 0:=normalize _ _ _ _ _ result48
theorem result49:(compileFuel known49 129 block49).map (fun r=>(r.saved,r.final))=some (0,known50):=by decide +kernel
def opt49:ExactChecked known49 block49 known50 0:=normalize _ _ _ _ _ result49
theorem result50:(compileFuel known50 129 block50).map (fun r=>(r.saved,r.final))=some (0,known51):=by decide +kernel
def opt50:ExactChecked known50 block50 known51 0:=normalize _ _ _ _ _ result50
theorem result51:(compileFuel known51 129 block51).map (fun r=>(r.saved,r.final))=some (0,known52):=by decide +kernel
def opt51:ExactChecked known51 block51 known52 0:=normalize _ _ _ _ _ result51
theorem result52:(compileFuel known52 129 block52).map (fun r=>(r.saved,r.final))=some (0,known53):=by decide +kernel
def opt52:ExactChecked known52 block52 known53 0:=normalize _ _ _ _ _ result52
theorem result53:(compileFuel known53 119 block53).map (fun r=>(r.saved,r.final))=some (0,known54):=by decide +kernel
def opt53:ExactChecked known53 block53 known54 0:=normalize _ _ _ _ _ result53
def join1_3Opt:ExactChecked known1 join1_3 known3 0:=ExactChecked.append _ _ _ _ _ _ _ opt1 opt2
def join0_3Opt:ExactChecked known0 join0_3 known3 0:=ExactChecked.append _ _ _ _ _ _ _ opt0 join1_3Opt
def join4_6Opt:ExactChecked known4 join4_6 known6 0:=ExactChecked.append _ _ _ _ _ _ _ opt4 opt5
def join3_6Opt:ExactChecked known3 join3_6 known6 4:=ExactChecked.append _ _ _ _ _ _ _ opt3 join4_6Opt
def join0_6Opt:ExactChecked known0 join0_6 known6 4:=ExactChecked.append _ _ _ _ _ _ _ join0_3Opt join3_6Opt
def join7_9Opt:ExactChecked known7 join7_9 known9 0:=ExactChecked.append _ _ _ _ _ _ _ opt7 opt8
def join6_9Opt:ExactChecked known6 join6_9 known9 0:=ExactChecked.append _ _ _ _ _ _ _ opt6 join7_9Opt
def join9_11Opt:ExactChecked known9 join9_11 known11 0:=ExactChecked.append _ _ _ _ _ _ _ opt9 opt10
def join11_13Opt:ExactChecked known11 join11_13 known13 0:=ExactChecked.append _ _ _ _ _ _ _ opt11 opt12
def join9_13Opt:ExactChecked known9 join9_13 known13 0:=ExactChecked.append _ _ _ _ _ _ _ join9_11Opt join11_13Opt
def join6_13Opt:ExactChecked known6 join6_13 known13 0:=ExactChecked.append _ _ _ _ _ _ _ join6_9Opt join9_13Opt
def join0_13Opt:ExactChecked known0 join0_13 known13 4:=ExactChecked.append _ _ _ _ _ _ _ join0_6Opt join6_13Opt
def join14_16Opt:ExactChecked known14 join14_16 known16 0:=ExactChecked.append _ _ _ _ _ _ _ opt14 opt15
def join13_16Opt:ExactChecked known13 join13_16 known16 0:=ExactChecked.append _ _ _ _ _ _ _ opt13 join14_16Opt
def join16_18Opt:ExactChecked known16 join16_18 known18 0:=ExactChecked.append _ _ _ _ _ _ _ opt16 opt17
def join18_20Opt:ExactChecked known18 join18_20 known20 0:=ExactChecked.append _ _ _ _ _ _ _ opt18 opt19
def join16_20Opt:ExactChecked known16 join16_20 known20 0:=ExactChecked.append _ _ _ _ _ _ _ join16_18Opt join18_20Opt
def join13_20Opt:ExactChecked known13 join13_20 known20 0:=ExactChecked.append _ _ _ _ _ _ _ join13_16Opt join16_20Opt
def join21_23Opt:ExactChecked known21 join21_23 known23 0:=ExactChecked.append _ _ _ _ _ _ _ opt21 opt22
def join20_23Opt:ExactChecked known20 join20_23 known23 0:=ExactChecked.append _ _ _ _ _ _ _ opt20 join21_23Opt
def join23_25Opt:ExactChecked known23 join23_25 known25 0:=ExactChecked.append _ _ _ _ _ _ _ opt23 opt24
def join25_27Opt:ExactChecked known25 join25_27 known27 0:=ExactChecked.append _ _ _ _ _ _ _ opt25 opt26
def join23_27Opt:ExactChecked known23 join23_27 known27 0:=ExactChecked.append _ _ _ _ _ _ _ join23_25Opt join25_27Opt
def join20_27Opt:ExactChecked known20 join20_27 known27 0:=ExactChecked.append _ _ _ _ _ _ _ join20_23Opt join23_27Opt
def join13_27Opt:ExactChecked known13 join13_27 known27 0:=ExactChecked.append _ _ _ _ _ _ _ join13_20Opt join20_27Opt
def join0_27Opt:ExactChecked known0 join0_27 known27 4:=ExactChecked.append _ _ _ _ _ _ _ join0_13Opt join13_27Opt
def join28_30Opt:ExactChecked known28 join28_30 known30 0:=ExactChecked.append _ _ _ _ _ _ _ opt28 opt29
def join27_30Opt:ExactChecked known27 join27_30 known30 0:=ExactChecked.append _ _ _ _ _ _ _ opt27 join28_30Opt
def join31_33Opt:ExactChecked known31 join31_33 known33 0:=ExactChecked.append _ _ _ _ _ _ _ opt31 opt32
def join30_33Opt:ExactChecked known30 join30_33 known33 0:=ExactChecked.append _ _ _ _ _ _ _ opt30 join31_33Opt
def join27_33Opt:ExactChecked known27 join27_33 known33 0:=ExactChecked.append _ _ _ _ _ _ _ join27_30Opt join30_33Opt
def join34_36Opt:ExactChecked known34 join34_36 known36 4:=ExactChecked.append _ _ _ _ _ _ _ opt34 opt35
def join33_36Opt:ExactChecked known33 join33_36 known36 4:=ExactChecked.append _ _ _ _ _ _ _ opt33 join34_36Opt
def join36_38Opt:ExactChecked known36 join36_38 known38 0:=ExactChecked.append _ _ _ _ _ _ _ opt36 opt37
def join38_40Opt:ExactChecked known38 join38_40 known40 0:=ExactChecked.append _ _ _ _ _ _ _ opt38 opt39
def join36_40Opt:ExactChecked known36 join36_40 known40 0:=ExactChecked.append _ _ _ _ _ _ _ join36_38Opt join38_40Opt
def join33_40Opt:ExactChecked known33 join33_40 known40 4:=ExactChecked.append _ _ _ _ _ _ _ join33_36Opt join36_40Opt
def join27_40Opt:ExactChecked known27 join27_40 known40 4:=ExactChecked.append _ _ _ _ _ _ _ join27_33Opt join33_40Opt
def join41_43Opt:ExactChecked known41 join41_43 known43 0:=ExactChecked.append _ _ _ _ _ _ _ opt41 opt42
def join40_43Opt:ExactChecked known40 join40_43 known43 0:=ExactChecked.append _ _ _ _ _ _ _ opt40 join41_43Opt
def join43_45Opt:ExactChecked known43 join43_45 known45 0:=ExactChecked.append _ _ _ _ _ _ _ opt43 opt44
def join45_47Opt:ExactChecked known45 join45_47 known47 0:=ExactChecked.append _ _ _ _ _ _ _ opt45 opt46
def join43_47Opt:ExactChecked known43 join43_47 known47 0:=ExactChecked.append _ _ _ _ _ _ _ join43_45Opt join45_47Opt
def join40_47Opt:ExactChecked known40 join40_47 known47 0:=ExactChecked.append _ _ _ _ _ _ _ join40_43Opt join43_47Opt
def join48_50Opt:ExactChecked known48 join48_50 known50 0:=ExactChecked.append _ _ _ _ _ _ _ opt48 opt49
def join47_50Opt:ExactChecked known47 join47_50 known50 0:=ExactChecked.append _ _ _ _ _ _ _ opt47 join48_50Opt
def join50_52Opt:ExactChecked known50 join50_52 known52 0:=ExactChecked.append _ _ _ _ _ _ _ opt50 opt51
def join52_54Opt:ExactChecked known52 join52_54 known54 0:=ExactChecked.append _ _ _ _ _ _ _ opt52 opt53
def join50_54Opt:ExactChecked known50 join50_54 known54 0:=ExactChecked.append _ _ _ _ _ _ _ join50_52Opt join52_54Opt
def join47_54Opt:ExactChecked known47 join47_54 known54 0:=ExactChecked.append _ _ _ _ _ _ _ join47_50Opt join50_54Opt
def join40_54Opt:ExactChecked known40 join40_54 known54 0:=ExactChecked.append _ _ _ _ _ _ _ join40_47Opt join47_54Opt
def join27_54Opt:ExactChecked known27 join27_54 known54 4:=ExactChecked.append _ _ _ _ _ _ _ join27_40Opt join40_54Opt
def join0_54Opt:ExactChecked known0 join0_54 known54 8:=ExactChecked.append _ _ _ _ _ _ _ join0_27Opt join27_54Opt
def body:Program:=join0_54Opt.out
-- D1 (gate margin): the compiler output is stated once, in FullLogic (`match99`).
theorem literal_verified:ParkAProgramBool.programEq literal (A161Low4FixedFold.checked.out)=true:=by
 unfold A161Low4FixedFold.checked
 exact ECDSAAdd.Entrant.D1Opt.get_of_elim A161Low4Facts.match99 A161Low4Facts.compiled99
theorem literal_eq:literal=A161Low4FixedFold.checked.out:=ParkAProgramBool.programEq_sound _ _ literal_verified
theorem cert:Cert known0 (A161Low4FixedFold.checked.out) body known54 8:=
 Eq.mp (congrArg (fun P:Program=>Cert known0 P body known54 8) literal_eq) join0_54Opt.proof

end ECDSAAdd.Entrant.KnownAMidStaged

end

-- Verified component ReorderedAccMod
section
open ECDSAAdd ECDSAAdd.Entrant
namespace ECDSAAdd.Entrant.ReorderedAcc
open Arithmetic Acc
set_option autoImplicit false

set_option maxRecDepth 100000
set_option maxHeartbeats 50000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
structure FitsLen (Z bank : List Wire) (w : Nat) (f : MeasuredSquareFold) : Prop where
  len : f.src.length+f.shift≤w
  shiftLt : f.shift<w
  zpad : w-f.shift-f.src.length≤Z.length
  bankLen : w-f.shift-1≤bank.length

structure Fits (acc Z bank : List Wire) (cin : Wire) (w : Nat) (f : MeasuredSquareFold) : Prop
    extends FitsLen Z bank w f where
  nd : (cin::(f.src++acc++Z++bank)).Nodup

theorem fits_lengths (acc Z bank : List Wire) (cin : Wire) (w : Nat) (f : MeasuredSquareFold)
    (hacc : acc.length=w) (hf : FitsLen Z bank w f) :
    (tx Z w f).length=(ty acc f).length ∧ (tc bank w f).length+1=(ty acc f).length ∧
      (ty acc f).length=w-f.shift := by
  have sl := hf.shiftLt; have l := hf.len; have z := hf.zpad; have b := hf.bankLen
  simp only [tx,ty,tc,List.length_append,List.length_take,List.length_drop,hacc]
  rw [Nat.min_eq_left z,Nat.min_eq_left b]
  refine ⟨?_,?_,?_⟩
  · generalize f.src.length=k at l ⊢
    generalize f.shift=j at l sl ⊢
    omega
  · generalize f.shift=j at l sl ⊢
    omega
  · trivial

theorem fits_nodup (acc Z bank : List Wire) (cin : Wire) (w : Nat) (f : MeasuredSquareFold)
    (hf : Fits acc Z bank cin w f) :
    (cin::(tx Z w f++ty acc f++tc bank w f)).Nodup := by
  apply List.nodup_iff_count_le_one.mpr
  intro q
  have h := List.nodup_iff_count_le_one.mp hf.nd q
  have a := (List.take_sublist (w-f.shift-f.src.length) Z).count_le q
  have b := (List.drop_sublist f.shift acc).count_le q
  have c := (List.take_sublist (w-f.shift-1) bank).count_le q
  simp only [tx,ty,tc,List.count_cons,List.count_append] at h a b c ⊢
  omega

theorem op_wires (acc Z bank : List Wire) (cin : Wire) (w : Nat) (neg : Bool) (f : MeasuredSquareFold)
    (hacc : acc.length=w) (hf : Fits acc Z bank cin w f) :
    wires (op acc Z bank cin w neg f)=(cin::(tx Z w f++ty acc f++tc bank w f)).toFinset := by
  have L := fits_lengths acc Z bank cin w f hacc hf.toFitsLen
  cases neg
  · simp only [op,Bool.false_eq_true,if_false]
    exact addInPlace_wires _ _ _ _ L.1 L.2.1
  · simp only [op,if_true,subInPlace,wires_append,notRegister_wires,addInPlace_wires _ _ _ _ L.1 L.2.1]
    ext q
    simp only [Finset.mem_union,List.mem_toFinset,List.mem_cons,List.mem_append]
    tauto


def valueMod(V H w sh:Nat)(neg:Bool):Nat:=
 V%2^sh+2^sh*((if neg then V/2^sh+2^(w-sh)-H else H+V/2^sh)%2^(w-sh))

theorem op_mod_triple (acc Z bank : List Wire) (cin : Wire) (w : Nat) (f : MeasuredSquareFold)
    (hacc : acc.length=w) (hf : Fits acc Z bank cin w f) (base : BasisState)
    (hz : ∀q∈Z,base q=false) (hb : ∀q∈bank,base q=false) (hi : base cin=false)
    (neg : Bool) (V : Nat)
    :
    Triple (SquareFrame acc base V) (op acc Z bank cin w neg f)
      (SquareFrame acc base (valueMod V (regValue f.src base) w f.shift neg)) := by
  intro s m hs
  have L := fits_lengths acc Z bank cin w f hacc hf.toFitsLen
  have nd := fits_nodup acc Z bank cin w f hf
  have hnd := List.nodup_iff_count_le_one.mp hf.nd
  have away (q : Wire) (hq : q∈f.src++Z++bank ∨ q=cin) : q∉acc := by
    intro bad
    have h := hnd q
    have a := List.count_pos_iff.mpr bad
    rcases hq with hq|rfl
    · have b := List.count_pos_iff.mpr hq
      simp only [List.count_cons,List.count_append] at h b
      split at h <;> omega
    · simp only [List.count_cons,List.count_append,beq_self_eq_true,if_true] at h
      omega
  have same (q : Wire) (hq : q∈f.src++Z++bank ∨ q=cin) : s.basis q=base q := hs.2 q (away q hq)
  let T := regValue f.src base
  let x := tx Z w f
  let y := ty acc f
  let c := tc bank w f
  have xv : regValue x s.basis=T := by
    have zero : regValue (Z.take (w-f.shift-f.src.length)) s.basis=0 := by
      apply (regValue_zero _ _).mpr
      intro q hq
      have hq' := List.mem_of_mem_take hq
      exact (same q (Or.inl (by simp [hq']))).trans (hz q hq')
    have src : regValue f.src s.basis=T :=
      regValue_congr _ _ _ (fun q hq => same q (Or.inl (by simp [hq])))
    simp only [x,tx,regValue_append,zero,src,Nat.mul_zero,Nat.add_zero]
  have cv : regValue c s.basis=0 := by
    apply (regValue_zero _ _).mpr
    intro q hq
    have hq' := List.mem_of_mem_take hq
    exact (same q (Or.inl (by simp [hq']))).trans (hb q hq')
  have iv : s.basis cin=false := (same cin (Or.inr rfl)).trans hi
  have accNd : acc.Nodup := by
    apply List.nodup_iff_count_le_one.mpr; intro q
    have h := hnd q
    simp only [List.count_cons,List.count_append] at h
    split at h <;> omega
  have dis := List.disjoint_take_drop accNd (show f.shift≤f.shift by omega)
  have shiftLe : f.shift≤acc.length := by have := hf.len; omega
  have split (t : BasisState) : regValue acc t=regValue (acc.take f.shift) t+2^f.shift*regValue y t := by
    have h := regValue_append (acc.take f.shift) (acc.drop f.shift) t
    rw [List.take_append_drop,List.length_take,Nat.min_eq_left shiftLe] at h
    exact h
  have lowLt : regValue (acc.take f.shift) s.basis<2^f.shift := by
    have h := regValue_lt (acc.take f.shift) s.basis
    rwa [List.length_take,Nat.min_eq_left shiftLe] at h
  have yLt : regValue y s.basis<2^(w-f.shift) := by
    have h := regValue_lt y s.basis; rwa [L.2.2] at h
  have vsplit := split s.basis
  rw [hs.1] at vsplit
  -- the operation's own spec: values of x, y, cin, carry
  have post : (run (op acc Z bank cin w neg f) m s).phase=s.phase ∧
      regValue x (run (op acc Z bank cin w neg f) m s).basis=T ∧
      regValue y (run (op acc Z bank cin w neg f) m s).basis=
        (if neg then (regValue y s.basis+2^y.length-T)%2^y.length
          else (T+regValue y s.basis)%2^y.length) ∧
      (run (op acc Z bank cin w neg f) m s).basis cin=false ∧
      regValue c (run (op acc Z bank cin w neg f) m s).basis=0 := by
    cases neg
    · have h := addInPlace_spec x y c cin nd L.1 L.2.1 T (regValue y s.basis) false s m
        ⟨⟨⟨xv,rfl⟩,iv⟩,cv⟩
      simp only [Holds.holds,Bool.toNat_false,Nat.add_zero] at h
      simp only [op,Bool.false_eq_true,if_false]
      exact ⟨h.1,h.2.1.1.1,h.2.1.1.2,h.2.1.2,h.2.2⟩
    · have h := subInPlace_spec x y c cin nd L.1 L.2.1 T (regValue y s.basis) s m
        ⟨⟨⟨xv,rfl⟩,iv⟩,cv⟩
      simp only [Holds.holds] at h
      simp only [op,if_true]
      exact ⟨h.1,h.2.1.1.1,h.2.1.1.2,h.2.1.2,h.2.2⟩
  let r := run (op acc Z bank cin w neg f) m s
  have frame (q : Wire) (hq : q∉y) : r.basis q=s.basis q := by
    by_cases hx : q∈x
    · exact (regValue_eq_iff x r.basis s.basis).mp (post.2.1.trans xv.symm) q hx
    by_cases hc : q∈c
    · exact ((regValue_zero _ _).mp post.2.2.2.2 q hc).trans ((regValue_zero _ _).mp cv q hc).symm
    by_cases hi' : q=cin
    · subst q; exact post.2.2.2.1.trans iv.symm
    apply run_preserves_outside
    rw [op_wires acc Z bank cin w neg f hacc hf]
    simp only [List.mem_toFinset,List.mem_cons,List.mem_append]
    tauto
  have lowSame : regValue (acc.take f.shift) r.basis=regValue (acc.take f.shift) s.basis :=
    regValue_congr _ _ _ (fun q hq => frame q (fun hy => List.disjoint_left.mp dis hq hy))
  refine ⟨post.1,?_,?_⟩
  · rw [split r.basis,lowSame,post.2.2.1,L.2.2]
    have vl:regValue (acc.take f.shift) s.basis=V%2^f.shift:=by
      rw [vsplit,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt lowLt]
    have vy:regValue y s.basis=V/2^f.shift:=by
      rw [vsplit,Nat.add_mul_div_left _ _ (by positivity),Nat.div_eq_of_lt lowLt,zero_add]
    simp only [valueMod,T,vl,vy]
    cases neg <;> rfl
  · intro q hq
    have hy : q∉y := fun h => hq (List.mem_of_mem_drop h)
    exact (frame q hy).trans (hs.2 q hq)



end ECDSAAdd.Entrant.ReorderedAcc

end

-- Verified component ReorderedAccPrefix
section
open ECDSAAdd ECDSAAdd.Entrant
namespace ECDSAAdd.Entrant.ReorderedAcc
open Arithmetic Acc
set_option autoImplicit false

set_option maxRecDepth 100000
set_option maxHeartbeats 50000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
theorem fits_prefix (acc Z bank : List Wire) (cin : Wire) (w n : Nat)
    (f : MeasuredSquareFold) (hn : n≤w) (hf : Acc.Fits acc Z bank cin w f)
    (hlen : f.src.length+f.shift≤n) (hsh:f.shift<n) : Fits (acc.take n) Z bank cin n f := by
  refine ⟨⟨hlen,hsh,?_,?_⟩,?_⟩
  · have h := hf.zpad
    omega
  · have h := hf.bankLen
    omega
  · apply List.nodup_iff_count_le_one.mpr
    intro q
    have h := List.nodup_iff_count_le_one.mp hf.nd q
    have take := (List.take_sublist n acc).count_le q
    simp only [List.count_cons,List.count_append] at h ⊢
    omega

/-- Run a short operation inside a full accumulator frame. The high bits
stay zero; the original frame base may have arbitrary accumulator bits. -/
theorem op_mod_prefix_triple (acc Z bank : List Wire) (cin : Wire) (w n : Nat)
    (f : MeasuredSquareFold) (hacc : acc.length=w) (hn : n≤w)
    (hf : Acc.Fits acc Z bank cin w f) (hlen : f.src.length+f.shift≤n) (hsh:f.shift<n)
    (base : BasisState) (hz : ∀q∈Z,base q=false) (hb : ∀q∈bank,base q=false)
    (hi : base cin=false) (neg : Bool) (V : Nat) (hV : V<2^n)
    :
    Triple (SquareFrame acc base V) (op (acc.take n) Z bank cin n neg f)
      (SquareFrame acc base (valueMod V (regValue f.src base) n f.shift neg)) := by
  intro s m hs
  have hnd := List.nodup_iff_count_le_one.mp hf.nd
  have away (q : Wire) (hq : q∈f.src++Z++bank ∨ q=cin) : q∉acc := by
    intro bad
    have h := hnd q
    have a := List.count_pos_iff.mpr bad
    rcases hq with hq|rfl
    · have b := List.count_pos_iff.mpr hq
      simp only [List.count_cons,List.count_append] at h b
      split at h <;> omega
    · simp only [List.count_cons,List.count_append,beq_self_eq_true,if_true] at h
      omega
  have same (q : Wire) (hq : q∈f.src++Z++bank ∨ q=cin) : s.basis q=base q :=
    hs.2 q (away q hq)
  have source : regValue f.src s.basis=regValue f.src base :=
    regValue_congr _ _ _ (fun q hq => same q (Or.inl (by simp [hq])))
  have pref := regValue_take_drop_of_lt acc n V s.basis (by omega) hs.1 hV
  have len : (acc.take n).length=n := by simp [List.length_take,hacc,Nat.min_eq_left hn]
  have small := op_mod_triple (acc.take n) Z bank cin n f len
    (fits_prefix acc Z bank cin w n f hn hf hlen hsh) s.basis
    (fun q hq => (same q (Or.inl (by simp [hq]))).trans (hz q hq))
    (fun q hq => (same q (Or.inl (by simp [hq]))).trans (hb q hq))
    ((same cin (Or.inr rfl)).trans hi) neg V
    s m ⟨pref.1,fun _ _ => rfl⟩
  have value:valueMod V (regValue f.src s.basis) n f.shift neg=
      valueMod V (regValue f.src base) n f.shift neg:=by rw [source]
  rw [value] at small
  have ndacc : acc.Nodup := by
    apply List.nodup_iff_count_le_one.mpr
    intro q
    have h := hnd q
    simp only [List.count_cons,List.count_append] at h
    split at h <;> omega
  have dis := List.disjoint_take_drop ndacc (show n≤n by omega)
  have high : regValue (acc.drop n)
      (run (op (acc.take n) Z bank cin n neg f) m s).basis=0 := by
    apply Eq.trans (regValue_congr _ _ _ ?_) pref.2
    intro q hq
    exact small.2.2 q (fun low => List.disjoint_left.mp dis low hq)
  refine ⟨small.1,?_,?_⟩
  · have split := regValue_append (acc.take n) (acc.drop n)
      (run (op (acc.take n) Z bank cin n neg f) m s).basis
    rw [List.take_append_drop,small.2.1,high,Nat.mul_zero,Nat.add_zero] at split
    exact split
  · intro q hq
    exact (small.2.2 q (fun h => hq (List.mem_of_mem_take h))).trans (hs.2 q hq)












end ECDSAAdd.Entrant.ReorderedAcc

end

-- Verified component ReorderedCPre
section
open ECDSAAdd ECDSAAdd.Entrant
namespace ECDSAAdd.Entrant.ReorderedCPre
open Arithmetic
set_option autoImplicit false

set_option maxRecDepth 100000
set_option maxHeartbeats 50000000
set_option linter.unusedSimpArgs false

theorem sub_value(H:Nat)(hH:H<2^130):
 ReorderedAcc.valueMod (16*H) H 140 6 true=(2^140-48*H)%2^140:=by
 simp only [ReorderedAcc.valueMod,if_true]
 norm_num at hH ⊢
 omega

theorem add_value(H:Nat)(hH:H<2^130):
 ReorderedAcc.valueMod ((2^140-48*H)%2^140) H 140 10 false=976*H:=by
 by_cases hz:H=0
 · subst H
   norm_num [ReorderedAcc.valueMod]
 have ht:2^140-48*H<2^140:=by omega
 rw [Nat.mod_eq_of_lt ht]
 simp only [ReorderedAcc.valueMod,Bool.false_eq_true,if_false]
 norm_num at hH ⊢
 omega

def pre(acc Z bank:List Wire)(cin:Wire)(src:List Wire):Program:=
 Acc.seedOp acc Z 163 (Acc.earlyTerm src false 4)++
 Acc.op (acc.take 140) Z bank cin 140 true (Acc.earlyTerm src true 6)++
 Acc.op (acc.take 140) Z bank cin 140 false (Acc.earlyTerm src false 10)

theorem pre_triple(acc Z bank:List Wire)(cin:Wire)(src:List Wire)
 (hacc:acc.length=163)(hsrc:src.length≤130)
 (hf:∀f∈earlyHTerms src,Acc.Fits acc Z bank cin 163 f)
 (base:BasisState)(hz:∀q∈Z,base q=false)(hb:∀q∈bank,base q=false)(hi:base cin=false):
 Triple (SquareFrame acc base 0) (pre acc Z bank cin src)
  (SquareFrame acc base (976*regValue src base)):=by
 have tm:=C163NarrowAcc.terms_mem src
 have hf4:=hf _ tm.1
 have hf6:=hf _ tm.2.2.1
 have hf10:=hf _ tm.2.1
 let H:=regValue src base
 have hH:H<2^130:=lt_of_lt_of_le (regValue_lt src base) (Nat.pow_le_pow_right (by norm_num) hsrc)
 have seed:=Acc.seed_triple acc Z bank cin 163 (Acc.earlyTerm src false 4) hacc hf4 base hz
  0 (16*H) (Or.inl (by simp [Acc.earlyTerm,H,Nat.mul_comm]))
 have sub:=ReorderedAcc.op_mod_prefix_triple acc Z bank cin 163 140 (Acc.earlyTerm src true 6)
  hacc (by decide) hf6 (by simp only [Acc.earlyTerm];omega) (by norm_num [Acc.earlyTerm]) base hz hb hi true (16*H)
  (by norm_num at hH ⊢;omega)
 change Triple _ _ (SquareFrame acc base (ReorderedAcc.valueMod (16*H) H 140 6 true)) at sub
 rw [sub_value H hH] at sub
 have add:=ReorderedAcc.op_mod_prefix_triple acc Z bank cin 163 140 (Acc.earlyTerm src false 10)
  hacc (by decide) hf10 (by simp only [Acc.earlyTerm];omega) (by norm_num [Acc.earlyTerm]) base hz hb hi false ((2^140-48*H)%2^140)
  (Nat.mod_lt _ (by positivity))
 change Triple _ _ (SquareFrame acc base (ReorderedAcc.valueMod ((2^140-48*H)%2^140) H 140 10 false)) at add
 rw [add_value H hH] at add
 exact (seed.seq sub).seq add

end ECDSAAdd.Entrant.ReorderedCPre

end

-- Verified component ReorderedCHead
section
open ECDSAAdd ECDSAAdd.Entrant
namespace ECDSAAdd.Entrant.ReorderedCHead
open Arithmetic ReorderedCPre
set_option autoImplicit false

set_option maxRecDepth 100000
set_option maxHeartbeats 50000000
set_option linter.unusedSimpArgs false
def head(acc Z bank:List Wire)(cin:Wire)(src:List Wire):Program:=
 Acc.seedOp acc Z 163 (Acc.earlyTerm src false 4)++
 Acc.op (acc.take 140) Z bank cin 140 true (Acc.earlyTerm src true 6)

theorem head_triple(acc Z bank:List Wire)(cin:Wire)(src:List Wire)
 (hacc:acc.length=163)(hsrc:src.length≤130)
 (hf:∀f∈earlyHTerms src,Acc.Fits acc Z bank cin 163 f)
 (base:BasisState)(hz:∀q∈Z,base q=false)(hb:∀q∈bank,base q=false)(hi:base cin=false):
 Triple (SquareFrame acc base 0) (head acc Z bank cin src)
  (SquareFrame acc base ((2^140-48*regValue src base)%2^140)):=by
 have tm:=C163NarrowAcc.terms_mem src
 have hf4:=hf _ tm.1
 have hf6:=hf _ tm.2.2.1
 have hf10:=hf _ tm.2.1
 let H:=regValue src base
 have hH:H<2^130:=lt_of_lt_of_le (regValue_lt src base) (Nat.pow_le_pow_right (by norm_num) hsrc)
 have seed:=Acc.seed_triple acc Z bank cin 163 (Acc.earlyTerm src false 4) hacc hf4 base hz
  0 (16*H) (Or.inl (by simp [Acc.earlyTerm,H,Nat.mul_comm]))
 have sub:=ReorderedAcc.op_mod_prefix_triple acc Z bank cin 163 140 (Acc.earlyTerm src true 6)
  hacc (by decide) hf6 (by simp only [Acc.earlyTerm];omega) (by norm_num [Acc.earlyTerm]) base hz hb hi true (16*H)
  (by norm_num at hH ⊢;omega)
 change Triple _ _ (SquareFrame acc base (ReorderedAcc.valueMod (16*H) H 140 6 true)) at sub
 rw [sub_value H hH] at sub
 exact seed.seq sub

end ECDSAAdd.Entrant.ReorderedCHead

end

-- Verified component ReorderedCClear
section
open ECDSAAdd ECDSAAdd.Entrant
namespace ECDSAAdd.Entrant.ReorderedCClear
open Arithmetic
set_option autoImplicit false

set_option maxRecDepth 100000
set_option maxHeartbeats 50000000
set_option linter.unusedSimpArgs false

theorem sub_value(H:Nat)(hH:H<2^130):
 ReorderedAcc.valueMod (976*H) H 140 10 true=(2^140-48*H)%2^140:=by
 simp only [ReorderedAcc.valueMod,if_true]
 norm_num at hH ⊢
 omega

theorem add_value(H:Nat)(hH:H<2^130):
 ReorderedAcc.valueMod ((2^140-48*H)%2^140) H 140 6 false=16*H:=by
 by_cases hz:H=0
 · subst H
   norm_num [ReorderedAcc.valueMod]
 have ht:2^140-48*H<2^140:=by omega
 rw [Nat.mod_eq_of_lt ht]
 simp only [ReorderedAcc.valueMod,Bool.false_eq_true,if_false]
 norm_num at hH ⊢
 omega
































end ECDSAAdd.Entrant.ReorderedCClear

end

-- Verified component ReorderedKnownTail
section
open ECDSAAdd ECDSAAdd.Entrant
namespace ECDSAAdd.Entrant.ReorderedKnownTail
open Arithmetic Arithmetic.KnownOutputAdder MixedLiteralAdderDevelop
set_option autoImplicit false

set_option maxRecDepth 100000
set_option maxHeartbeats 50000000
set_option linter.unusedSimpArgs false

def zero:MappedBit:=⟨none,false⟩
def desired(src:List Wire):List MappedBit:=mappedRead (src.drop 2) false++List.replicate 6 zero
def program(src Z ys carry:List Wire)(cin:Wire):Program:=
 KnownOutputAdder.program (mappedRead (src++Z.take 4) false) ys (desired src) carry cin

theorem arithmeticN(N H:Nat)(hN:0<N)(hH:H<N):
 (H+((1024*N-48*H)%(1024*N))/64)%(16*N)=H/4:=by
 by_cases hz:H=0
 · subst H
   simp
 have ht:1024*N-48*H<1024*N:=by omega
 rw [Nat.mod_eq_of_lt ht]
 have he:H+(1024*N-48*H)/64=16*N+H/4:=by omega
 rw [he]
 have hi:H/4<16*N:=by omega
 simp only [Nat.add_mod,Nat.mod_self,Nat.zero_add,Nat.mod_eq_of_lt hi]

theorem arithmetic(n H:Nat)(hH:H<2^n):
 (H+((2^(n+10)-48*H)%2^(n+10))/64)%2^(n+4)=H/4:=by
 have h:=arithmeticN (2^n) H (by positivity) hH
 simpa only [Nat.pow_add,show 2^10=1024 by decide,show 2^4=16 by decide,Nat.mul_comm] using h

theorem desired_length(src:List Wire)(hs:2≤src.length):(desired src).length=src.length+4:=by
 simp only [desired,List.length_append,mappedRead,List.length_map,List.length_drop,List.length_replicate]
 omega

theorem desired_value(src:List Wire)(hs:2≤src.length)(s:BasisState):mappedValue (desired src) s=regValue src s/4:=by
 rw [desired,mappedValue_append,mappedRead_value,CuccaroStreamedSquareWideLayout.regValue_drop_div src 2 hs]
 norm_num [List.replicate_succ,mappedValue,zero,MappedBit.value]

theorem desired_wires(src:List Wire):mappedWires (desired src)=src.drop 2:=by
 simp only [desired,mappedWires,List.flatMap_append]
 rw [show (mappedRead (src.drop 2) false).flatMap (fun b=>b.wire.toList)=src.drop 2 from mappedRead_wires _ _]
 simp [zero,List.flatMap_replicate]

theorem run_eq_add(src Z ys carry:List Wire)(cin:Wire)(hs:2≤src.length)(hzl:4≤Z.length)
 (hy:ys.length=src.length+4)(hc:carry.length+1=ys.length)
 (hn:(cin::((src++Z.take 4)++ys++carry)).Nodup)(s:State)(m:List Bool)
 (hz:∀q∈Z,s.basis q=false)(hcarry:∀q∈carry,s.basis q=false)(hcin:s.basis cin=false)
 (H:Nat)(hH:H<2^src.length)(hsrc:regValue src s.basis=H)
 (hys:regValue ys s.basis=((2^(src.length+10)-48*H)%2^(src.length+10))/64):
 run (program src Z ys carry cin) m s=run (addInPlace (src++Z.take 4) ys carry cin) m s:=by
 have geo:=read_geometry (src++Z.take 4) ys carry cin hn
 have zv:regValue (Z.take 4) s.basis=0:=(regValue_zero _ _).mpr (fun q hq=>hz q (List.mem_of_mem_take hq))
 have sv:mappedValue (mappedRead (src++Z.take 4) false) s.basis=H:=by
  rw [mappedRead_value,regValue_append,hsrc,zv,Nat.mul_zero,Nat.add_zero]
 have hl:(mappedRead (src++Z.take 4) false).length=ys.length:=by simp only [mappedRead,List.length_map,List.length_append,List.length_take,hy,Nat.min_eq_left hzl]
 have hd:(desired src).length=ys.length:=(desired_length src hs).trans hy.symm
 have dv:mappedValue (desired src) s.basis=H/4:=(desired_value src hs s.basis).trans (congrArg (fun x:Nat=>x/4) hsrc)
 have ready:Ready (mappedRead (src++Z.take 4) false) (desired src) ys (s.basis cin) s.basis:=by
  apply ready_of_value _ _ _ _ _ hl hd
  rw [dv,sv,hys,hcin,Bool.toNat_false,Nat.add_zero,hy]
  exact (arithmetic src.length H hH).symm
 have eq:=program_eq_mappedAdd (mappedRead (src++Z.take 4) false) (desired src) ys carry cin geo.1
  (by rw [mappedRead_wires];exact geo.2)
  (by rw [desired_wires];intro q hq;exact geo.2 q (List.mem_append_left _ (List.mem_of_mem_drop hq)))
  hl hd hc s m hcarry ready
 unfold program
 rw [eq,read_add_eq]

theorem counts(src Z ys carry:List Wire)(cin:Wire)(hs:2≤src.length)(hzl:4≤Z.length)
 (hy:ys.length=src.length+4)(hc:carry.length+1=ys.length):
 toffoliCount (program src Z ys carry cin)=0 ∧ measurementCount (program src Z ys carry cin)=ys.length-1:=by
 apply KnownOutputAdder.program_counts
 · simp only [mappedRead,List.length_map,List.length_append,List.length_take,hy,Nat.min_eq_left hzl]
 · exact (desired_length src hs).trans hy.symm
 · exact hc

end ECDSAAdd.Entrant.ReorderedKnownTail

end

-- Verified component ReorderedCarryDual
section
open ECDSAAdd ECDSAAdd.Entrant
namespace ECDSAAdd.Entrant.ReorderedCarryDual
set_option autoImplicit false

set_option maxRecDepth 100000
set_option maxHeartbeats 50000000















end ECDSAAdd.Entrant.ReorderedCarryDual

end

-- Verified component ReorderedGenericCache
section
open ECDSAAdd ECDSAAdd.Arithmetic ECDSAAdd.Entrant
namespace ECDSAAdd.Entrant.ReorderedGenericCache
open InverseCarryDevelop ThirdSavedCarryDevelop ManyACarryDevelop MixedLiteralAdderDevelop
set_option autoImplicit false

set_option maxHeartbeats 10000000
set_option maxRecDepth 100000

def cachedAdd (k : Nat) (xs ys cs hs : List Wire) (cin : Wire) : Program :=
 carryPrefix (4+k) xs ys cs cin ++ copyMany ((cs.drop 4).take k) hs ++
 mappedSuffix (4+k) xs ys cs cin

theorem cachedAdd_frame (k : Nat) (xs ys cs hs : List Wire) (cin : Wire)
 (hx : k+6≤xs.length) (hy : k+6≤ys.length) (hc : k+4≤cs.length)
 (nd : hs.Nodup) (fresh : ∀h∈hs,h∉cs)
 (off : ∀h∈hs,h∉wires (mappedAdd (mappedRead xs false) ys cs cin))
 (s : State) (m : List Bool) (zero : ∀h∈hs,s.basis h=false) :
 run (cachedAdd k xs ys cs hs cin) m s =
 scatterState hs (((cs.drop 4).take k).map
   (run (carryPrefix (4+k) xs ys cs cin) [] s).basis)
   (run (mappedAdd (mappedRead xs false) ys cs cin) m s) := by
 have split := mappedAdd_split (4+k) xs ys cs cin (by omega) (by omega) (by omega)
 have op : ∀h∈hs,h∉wires (carryPrefix (4+k) xs ys cs cin) := by
  intro h hh bad
  apply off h hh
  rw [split,wires_append]
  exact Finset.mem_union_left _ bad
 have ot : ∀h∈hs,h∉wires (mappedSuffix (4+k) xs ys cs cin) := by
  intro h hh bad
  apply off h hh
  rw [split,wires_append]
  exact Finset.mem_union_right _ bad
 have ft : ∀h∈hs,h∉(cs.drop 4).take k := by
  intro h hh bad
  exact fresh h hh (List.mem_of_mem_drop (List.mem_of_mem_take bad))
 have eq := insertMany_frame (carryPrefix (4+k) xs ys cs cin)
  (mappedSuffix (4+k) xs ys cs cin) ((cs.drop 4).take k) hs s m nd ft op ot zero
 simpa only [cachedAdd,carryPrefix_measurements,List.take_zero,←split,List.append_assoc] using eq

def consumedAdd (k : Nat) (xs ys cs hs : List Wire) (cin : Wire) : Program :=
 carryPrefix 4 xs ys cs cin ++ moveMany ((cs.drop 4).take k) hs ++
 mappedSuffix (4+k) xs ys cs cin

theorem consumedAdd_frame (k : Nat) (xs ys cs hs : List Wire) (cin : Wire)
 (hx : k+6≤xs.length) (hy : k+6≤ys.length) (hc : k+4≤cs.length)
 (hn : (cin::(xs++ys++cs)).Nodup) (nd : hs.Nodup) (len : hs.length=k)
 (fresh : ∀h∈hs,h∉(cs.drop 4).take k)
 (off : ∀h∈hs,h∉wires (mappedSuffix (4+k) xs ys cs cin))
 (s : State) (m : List Bool)
 (zero : ∀x∈(cs.drop 4).take k,(run (carryPrefix 4 xs ys cs cin) [] s).basis x=false)
 (saved : hs.map (run (carryPrefix 4 xs ys cs cin) [] s).basis =
  ((cs.drop 4).take k).map (run (prefixAfter 4 k xs ys cs cin) []
    (run (carryPrefix 4 xs ys cs cin) [] s)).basis) :
 run (consumedAdd k xs ys cs hs cin) m s =
 scatterState hs (List.replicate hs.length false)
   (run (mappedAdd (mappedRead xs false) ys cs cin) m s) := by
 have layout := layout_after 4 xs ys cs cin (by omega) (by omega) (by omega) hn
 have mv := moveMany_prefix k (xs.drop 4) (ys.drop 4) (cs.drop 4) hs
  (lastCarry 4 cs cin) (run (carryPrefix 4 xs ys cs cin) [] s) []
  (by simp only [List.length_drop];omega) len layout nd fresh zero saved
 have split := mappedAdd_split (4+k) xs ys cs cin (by omega) (by omega) (by omega)
 rw [prefix_compose 4 k xs ys cs cin (by omega) (by omega) (by omega)] at split
 simp only [consumedAdd,split,List.append_assoc,run_append,carryPrefix_measurements,
  (moveMany_counts ((cs.drop 4).take k) hs).2.1,List.take_zero,List.drop_zero]
 rw [mv,run_scatter _ hs _ _ _ off]

theorem cached_context_frame (pre post : Program) (k : Nat) (xs ys cs hs : List Wire) (cin : Wire)
 (hx : k+6≤xs.length) (hy : k+6≤ys.length) (hc : k+4≤cs.length)
 (nd : hs.Nodup) (fresh : ∀h∈hs,h∉cs)
 (off : ∀h∈hs,h∉wires (pre++mappedAdd (mappedRead xs false) ys cs cin++post))
 (s : State) (m : List Bool) (zero : ∀h∈hs,s.basis h=false) :
 run (pre++cachedAdd k xs ys cs hs cin++post) m s =
 scatterState hs (((cs.drop 4).take k).map
   (run (pre++carryPrefix (4+k) xs ys cs cin)
     (m.take (measurementCount (pre++carryPrefix (4+k) xs ys cs cin))) s).basis)
   (run (pre++mappedAdd (mappedRead xs false) ys cs cin++post) m s) := by
 have split := mappedAdd_split (4+k) xs ys cs cin (by omega) (by omega) (by omega)
 have eq : pre++mappedAdd (mappedRead xs false) ys cs cin++post =
   (pre++carryPrefix (4+k) xs ys cs cin)++(mappedSuffix (4+k) xs ys cs cin++post) := by
  rw [split]
  simp only [List.append_assoc]
 have op : ∀h∈hs,h∉wires (pre++carryPrefix (4+k) xs ys cs cin) := by
  intro h hh bad
  apply off h hh
  rw [eq,wires_append]
  exact Finset.mem_union_left _ bad
 have ot : ∀h∈hs,h∉wires (mappedSuffix (4+k) xs ys cs cin++post) := by
  intro h hh bad
  apply off h hh
  rw [eq,wires_append]
  exact Finset.mem_union_right _ bad
 have ft : ∀h∈hs,h∉(cs.drop 4).take k := by
  intro h hh bad
  exact fresh h hh (List.mem_of_mem_drop (List.mem_of_mem_take bad))
 have frame := insertMany_frame (pre++carryPrefix (4+k) xs ys cs cin)
  (mappedSuffix (4+k) xs ys cs cin++post) ((cs.drop 4).take k) hs s m nd ft op ot zero
 simpa only [cachedAdd,eq,List.append_assoc] using frame

theorem count_balance (k : Nat) (xs ys cs hs : List Wire) (cin : Wire)
 (hx : k+6≤xs.length) (hy : k+6≤ys.length) (hc : k+4≤cs.length) :
 toffoliCount (cachedAdd k xs ys cs hs cin) =
   toffoliCount (mappedAdd (mappedRead xs false) ys cs cin) ∧
 measurementCount (cachedAdd k xs ys cs hs cin) =
   measurementCount (mappedAdd (mappedRead xs false) ys cs cin) ∧
 toffoliCount (consumedAdd k xs ys cs hs cin)+k =
   toffoliCount (mappedAdd (mappedRead xs false) ys cs cin) ∧
 measurementCount (consumedAdd k xs ys cs hs cin) =
   measurementCount (mappedAdd (mappedRead xs false) ys cs cin) := by
 have split := mappedAdd_split (4+k) xs ys cs cin (by omega) (by omega) (by omega)
 have tf := carryPrefix_T (4+k) xs ys cs cin (by omega) (by omega) (by omega)
 have t4 := carryPrefix_T 4 xs ys cs cin (by omega) (by omega) (by omega)
 have cp := copyMany_counts ((cs.drop 4).take k) hs
 have mv := moveMany_counts ((cs.drop 4).take k) hs
 simp only [cachedAdd,consumedAdd,split,toffoliCount_append,measurementCount_append,
  tf,t4,cp.1,cp.2,mv.1,mv.2.1,carryPrefix_measurements]
 simp [Nat.add_assoc,Nat.add_comm]





end ECDSAAdd.Entrant.ReorderedGenericCache

end

-- Verified component ReorderedCarryValues
section
open ECDSAAdd ECDSAAdd.Arithmetic ECDSAAdd.Entrant
namespace ECDSAAdd.Entrant.ReorderedCarryValues
open InverseCarryDevelop ThirdSavedCarryDevelop ManyACarryDevelop
set_option autoImplicit false

set_option maxHeartbeats 10000000
set_option maxRecDepth 100000



























































end ECDSAAdd.Entrant.ReorderedCarryValues

end

-- Verified component ReorderedCacheArithmetic
section
open ECDSAAdd ECDSAAdd.Entrant
namespace ECDSAAdd.Entrant.ReorderedCacheArithmetic
set_option autoImplicit false

set_option maxHeartbeats 10000000

theorem high_add (M H : Nat) (hM : 0<M) (hH : H<M) :
 (H+((1024*M-48*H)%(1024*M))/1024)%M=976*H/1024 := by
 by_cases hz:H=0
 · subst H
   simp
 have ht:1024*M-48*H<1024*M := by omega
 rw [Nat.mod_eq_of_lt ht]
 have he:H+(1024*M-48*H)/1024=M+976*H/1024 := by omega
 rw [he]
 have hi:976*H/1024<M := by omega
 simp only [Nat.add_mod,Nat.mod_self,Nat.zero_add,Nat.mod_eq_of_lt hi]

theorem high_add_low (n j H : Nat) (hj : j≤n) (hH : H<2^n) :
 (H+((2^(n+10)-48*H)%2^(n+10))/1024)%2^j = (976*H/1024)%2^j := by
 have h:=high_add (2^n) H (by positivity) hH
 have hd:2^j∣2^n:=Nat.pow_dvd_pow 2 hj
 have eq:=congrArg (fun x:Nat=>x%2^j) h
 dsimp only at eq
 rw [Nat.mod_mod_of_dvd _ hd] at eq
 simpa only [Nat.pow_add,show 2^10=1024 by decide,Nat.mul_comm] using eq



end ECDSAAdd.Entrant.ReorderedCacheArithmetic

end

-- Verified component ReorderedCacheBits
section
open ECDSAAdd ECDSAAdd.Arithmetic ECDSAAdd.Entrant
namespace ECDSAAdd.Entrant.ReorderedCacheBits
open InverseCarryDevelop ThirdSavedCarryDevelop ManyACarryDevelop CuccaroStreamedSquareWideLayout
set_option autoImplicit false

set_option maxHeartbeats 10000000
set_option maxRecDepth 100000

def bit (n H C : Nat) : Bool := decide (C%2^n<H%2^n)

theorem bit_value (n H C : Nat) :
 (bit n H C).toNat=if C%2^n<H%2^n then 1 else 0 := by
 unfold bit
 split_ifs with h <;> simp [h]

theorem forward_known (j total : Nat) (xs ys cs : List Wire) (cin : Wire) (s : State)
 (hj : j+1≤total) (hx : total≤xs.length) (hy : total≤ys.length) (hc : total≤cs.length)
 (hn : (cin::(xs++ys++cs)).Nodup) (hz : ∀q∈cs,s.basis q=false) (hi : s.basis cin=false)
 (H Y C : Nat) (source : regValue xs s.basis=H) (target : regValue ys s.basis=Y)
 (hsum : (H+Y)%2^(j+1)=C%2^(j+1)) :
 (run (carryPrefix total xs ys cs cin) [] s).basis (cs.getD j 0)=bit (j+1) H C := by
 rw [prefix_earlier j total xs ys cs cin s hj hx hy hc hn]
 apply bool_nat_injective
 rw [prefix_value_reg j xs ys cs cin s [] (by omega) (by omega) (by omega) hn hz,
  regValue_take_mod xs (j+1) (by omega) s.basis,
  regValue_take_mod ys (j+1) (by omega) s.basis,source,target,hi,Bool.toNat_false,Nat.add_zero]
 have hm : 0<2^(j+1) := by positivity
 rw [←carry_same_mod (2^(j+1)) H Y (H+Y) hm rfl,hsum,
  borrow_value _ _ _ hm (Nat.mod_lt _ hm) (Nat.mod_lt _ hm),bit_value]

theorem inverse_known (j total : Nat) (xs ys cs : List Wire) (cin : Wire) (s : State)
 (hj : j+1≤total) (hx : total≤xs.length) (hy : total≤ys.length) (hc : total≤cs.length)
 (hn : (cin::(xs++ys++cs)).Nodup) (hz : ∀q∈cs,s.basis q=false) (hi : s.basis cin=false)
 (H C : Nat) (source : regValue xs s.basis=H) (target : regValue ys s.basis=C) :
 (run (subPreN total xs ys cs cin) [] s).basis (cs.getD j 0)=bit (j+1) H C := by
 rw [sub_earlier j total xs ys cs cin s hj hx hy hc hn]
 apply bool_nat_injective
 rw [subPre_value j xs ys cs cin (by omega) (by omega) (by omega) hn s hz hi,
  regValue_take_mod xs (j+1) (by omega) s.basis,
  regValue_take_mod ys (j+1) (by omega) s.basis,source,target]
 have hm : 0<2^(j+1) := by positivity
 rw [borrow_value _ _ _ hm (Nat.mod_lt _ hm) (Nat.mod_lt _ hm),bit_value]

def values (n k H C:Nat):List Bool:=(List.range k).map (fun i=>bit (n+i+1) H C)

theorem values_map (n k H C:Nat) (cs:List Wire) (f:Wire→Bool)
 (hc:n+k≤cs.length) (known:∀j,j<k→f (cs.getD (n+j) 0)=bit (n+j+1) H C):
 ((cs.drop n).take k).map f=values n k H C:=by
 apply List.ext_getElem
 · simp only[List.length_map,List.length_take,List.length_drop,values,List.length_range]
   omega
 · intro i _ h2
   have hi:i<k:=by simpa only[values,List.length_map,List.length_range]using h2
   have h:=known i hi
   rw[List.getD_eq_getElem cs 0 (by omega)]at h
   simpa only[List.getElem_map,List.getElem_take,List.getElem_drop,values,List.getElem_range]using h

theorem forward_values (n k H Y C:Nat) (xs ys cs:List Wire) (cin:Wire) (s:State)
 (hx:n+k≤xs.length) (hy:n+k≤ys.length) (hc:n+k≤cs.length)
 (hn:(cin::(xs++ys++cs)).Nodup) (hz:∀q∈cs,s.basis q=false) (hi:s.basis cin=false)
 (source:regValue xs s.basis=H) (target:regValue ys s.basis=Y)
 (hsum:∀j,j<k→(H+Y)%2^(n+j+1)=C%2^(n+j+1)):
 ((cs.drop n).take k).map (run (carryPrefix (n+k) xs ys cs cin) [] s).basis=values n k H C:=by
 apply values_map n k H C cs _ hc
 intro j hj
 exact forward_known (n+j) (n+k) xs ys cs cin s (by omega) hx hy hc hn hz hi H Y C source target (hsum j hj)

theorem inverse_values (n k H C:Nat) (xs ys cs:List Wire) (cin:Wire) (s:State)
 (hx:n+k≤xs.length) (hy:n+k≤ys.length) (hc:n+k≤cs.length)
 (hn:(cin::(xs++ys++cs)).Nodup) (hz:∀q∈cs,s.basis q=false) (hi:s.basis cin=false)
 (source:regValue xs s.basis=H) (target:regValue ys s.basis=C):
 ((cs.drop n).take k).map (run (subPreN (n+k) xs ys cs cin) [] s).basis=values n k H C:=by
 apply values_map n k H C cs _ hc
 intro j hj
 exact inverse_known (n+j) (n+k) xs ys cs cin s (by omega) hx hy hc hn hz hi H C source target





end ECDSAAdd.Entrant.ReorderedCacheBits

end

-- Verified component ReorderedCTail
section
open ECDSAAdd ECDSAAdd.Entrant
set_option autoImplicit false

set_option maxHeartbeats 10000000
set_option maxRecDepth 30000
set_option linter.unusedSimpArgs false
namespace ECDSAAdd.Entrant.ReorderedCTail
open ReorderedKnownTail
open Arithmetic

def tail (acc Z bank : List Wire) (cin : Wire) (src : List Wire) : Program :=
  program src Z ((acc.take 140).drop 6) (bank.take 133) cin

theorem tail_triple (acc Z bank : List Wire) (cin : Wire) (src : List Wire)
    (hacc : acc.length=163) (hsrc : src.length=130)
    (hf : Acc.Fits acc Z bank cin 163 (Acc.earlyTerm src true 6))
    (base : BasisState) (hz : ∀q∈Z,base q=false) (hb : ∀q∈bank,base q=false)
    (hi : base cin=false) :
    Triple (SquareFrame acc base ((2^140-48*regValue src base)%2^140)) (tail acc Z bank cin src)
      (SquareFrame acc base (16*regValue src base)) := by
  let f:=Acc.earlyTerm src true 6
  let H:=regValue src base
  have hH : H<2^130 := by have h:=regValue_lt src base;rw [hsrc] at h;exact h
  have old:=ReorderedAcc.op_mod_prefix_triple acc Z bank cin 163 140 f hacc (by decide) hf
    (by simp only [f,Acc.earlyTerm];omega) (by norm_num [f,Acc.earlyTerm]) base hz hb hi false ((2^140-48*H)%2^140)
    (Nat.mod_lt _ (by positivity))
  change Triple _ _ (SquareFrame acc base (ReorderedAcc.valueMod ((2^140-48*H)%2^140) H 140 6 false)) at old
  rw [ReorderedCClear.add_value H hH] at old
  have fit:=Acc.fits_prefix acc Z bank cin 163 140 f (by decide) hf (by simp [f,Acc.earlyTerm,hsrc])
  have len : (acc.take 140).length=140 := by simp [hacc]
  have rawEq : Acc.op (acc.take 140) Z bank cin 140 false f=
      addInPlace (src++Z.take 4) ((acc.take 140).drop 6) (bank.take 133) cin := by
    simp [Acc.op,Acc.tx,Acc.ty,Acc.tc,f,Acc.earlyTerm,hsrc]
  intro s m hs
  have away (q : Wire) (hq : q∈src++Z++bank ∨ q=cin) : q∉acc := by
    intro bad
    have h:=List.nodup_iff_count.mp hf.nd q
    have a:=List.count_pos_iff.mpr bad
    rcases hq with hq|rfl
    · have b:=List.count_pos_iff.mpr hq
      simp only [List.count_cons,List.count_append,Acc.earlyTerm] at h b
      split at h <;> omega
    · simp only [List.count_cons,List.count_append,beq_self_eq_true,if_true,Acc.earlyTerm] at h
      omega
  have same (q : Wire) (hq : q∈src++Z++bank ∨ q=cin) : s.basis q=base q := hs.2 q (away q hq)
  have pref:=regValue_take_drop_of_lt acc 140 ((2^140-48*H)%2^140) s.basis (by omega) hs.1 (Nat.mod_lt _ (by positivity))
  have sy : regValue ((acc.take 140).drop 6) s.basis=((2^140-48*H)%2^140)/64 := by
    rw [CuccaroStreamedSquareWideLayout.regValue_drop_div _ _ (by rw [len];decide),pref.1]
    rfl
  have sh : regValue src s.basis=H := regValue_congr src _ base (fun q hq=>same q (Or.inl (by simp [hq])))
  have sz (q : Wire) (hq : q∈Z) : s.basis q=false :=
    (same q (Or.inl (by simp [hq]))).trans (hz q hq)
  have sb (q : Wire) (hq : q∈bank.take 133) : s.basis q=false :=
    (same q (Or.inl (by simp [List.mem_of_mem_take hq]))).trans (hb q (List.mem_of_mem_take hq))
  have si : s.basis cin=false := (same cin (Or.inr rfl)).trans hi
  have nd:=Acc.fits_nodup (acc.take 140) Z bank cin 140 f fit
  have nd' : (cin::((src++Z.take 4)++(acc.take 140).drop 6++bank.take 133)).Nodup := by
    simpa [Acc.tx,Acc.ty,Acc.tc,f,Acc.earlyTerm,hsrc] using nd
  have zl : 4≤Z.length := by
    have h:=fit.zpad
    simpa [f,Acc.earlyTerm,hsrc] using h
  have bl : (bank.take 133).length=133 := by
    have h:=fit.bankLen
    simp only [f,Acc.earlyTerm] at h
    simp only [List.length_take]
    omega
  have e:=run_eq_add src Z ((acc.take 140).drop 6) (bank.take 133) cin (by omega) zl
    (by simp [len,hsrc]) (by simp [bl,len]) nd' s m sz sb si H (by simpa only [hsrc] using hH) sh (by simpa only [hsrc] using sy)
  change run (tail acc Z bank cin src) m s=_ at e
  rw [e,←rawEq]
  exact old s m hs

end ECDSAAdd.Entrant.ReorderedCTail

end

-- Verified component ReorderedCPlain
section
open ECDSAAdd ECDSAAdd.Entrant
namespace ECDSAAdd.Entrant.ReorderedCPlain
open Arithmetic
set_option autoImplicit false

set_option maxHeartbeats 10000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

def build (acc Z bank:List Wire)(cin:Wire)(src:List Wire):Program:=
 ReorderedCPre.pre acc Z bank cin src++C163Carry.buildPost acc Z bank cin src

def unbuild (acc Z bank:List Wire)(cin:Wire)(src:List Wire):Program:=
 C163Carry.unbuildPre acc Z bank cin src++
 Acc.op (acc.take 140) Z bank cin 140 true (Acc.earlyTerm src false 10)++
 ReorderedCTail.tail acc Z bank cin src++Acc.seedOp acc Z 163 (Acc.earlyTerm src false 4)

theorem build_triple(acc Z bank:List Wire)(cin:Wire)(src:List Wire)
 (hacc:acc.length=163)(hsrc:src.length=130)
 (hf:∀f∈earlyHTerms src,Acc.Fits acc Z bank cin 163 f)
 (base:BasisState)(hz:∀q∈Z,base q=false)(hb:∀q∈bank,base q=false)(hi:base cin=false):
 Triple (SquareFrame acc base 0) (build acc Z bank cin src)
  (SquareFrame acc base (4294968272*regValue src base)):=by
 let H:=regValue src base
 have hH:H<2^130:=by simpa only [H,hsrc] using regValue_lt src base
 have hf32:=hf _ (C163NarrowAcc.terms_mem src).2.2.2
 have pre:=ReorderedCPre.pre_triple acc Z bank cin src hacc (by omega) hf base hz hb hi
 have top : Triple (SquareFrame acc base (976*H))
     (Acc.op (acc.take 163) Z bank cin 163 false (Acc.earlyTerm src false 32))
     (SquareFrame acc base (4294968272*H)) := by
   have h := Acc.op_prefix_triple acc Z bank cin 163 163 (Acc.earlyTerm src false 32) hacc
     (by norm_num [Acc.earlyTerm]) hf32 (by simp only [Acc.earlyTerm]; omega) base hz hb hi false (976*H)
     (by norm_num at hH ⊢;omega) (by norm_num [Acc.earlyTerm] at hH ⊢;dsimp [H] at *;omega)
   have value : Acc.step base false (976*H) (Acc.earlyTerm src false 32)=4294968272*H := by
     norm_num [Acc.step,Acc.earlyTerm]
     dsimp [H]
     omega
   rw [value] at h
   exact h
 exact pre.seq top

theorem unbuild_triple(acc Z bank:List Wire)(cin:Wire)(src:List Wire)
 (hacc:acc.length=163)(hsrc:src.length=130)
 (hf:∀f∈earlyHTerms src,Acc.Fits acc Z bank cin 163 f)
 (base:BasisState)(hz:∀q∈Z,base q=false)(hb:∀q∈bank,base q=false)(hi:base cin=false):
 Triple (SquareFrame acc base (4294968272*regValue src base)) (unbuild acc Z bank cin src)
  (SquareFrame acc base 0):=by
 let H:=regValue src base
 have hH:H<2^130:=by simpa only [H,hsrc] using regValue_lt src base
 have tm:=C163NarrowAcc.terms_mem src
 have top:=C163Carry.unbuildPre_triple acc Z bank cin src hacc hsrc hf base hz hb hi
 have sub:=ReorderedAcc.op_mod_prefix_triple acc Z bank cin 163 140 (Acc.earlyTerm src false 10)
  hacc (by decide) (hf _ tm.2.1) (by simp only [Acc.earlyTerm];omega) (by norm_num [Acc.earlyTerm]) base hz hb hi true (976*H)
  (by norm_num at hH ⊢;omega)
 change Triple _ _ (SquareFrame acc base (ReorderedAcc.valueMod (976*H) H 140 10 true)) at sub
 rw [ReorderedCClear.sub_value H hH] at sub
 have tail:=ReorderedCTail.tail_triple acc Z bank cin src hacc hsrc (hf _ tm.2.2.1) base hz hb hi
 have seed:=Acc.seed_triple acc Z bank cin 163 (Acc.earlyTerm src false 4) hacc (hf _ tm.1) base hz
  (16*H) 0 (Or.inr (by simp [Acc.earlyTerm,H,Nat.mul_comm]))
 exact ((top.seq sub).seq tail).seq seed



end ECDSAAdd.Entrant.ReorderedCPlain

end

-- Verified component ReorderedCBuild
section
open ECDSAAdd ECDSAAdd.Entrant
namespace ECDSAAdd.Entrant.ReorderedCBuild
open Arithmetic InverseCarryDevelop ThirdSavedCarryDevelop ManyACarryDevelop
set_option autoImplicit false

set_option maxHeartbeats 10000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

def build (k:Nat)(acc Z bank:List Wire)(cin:Wire)(src hs:List Wire):Program:=
 ReorderedCHead.head acc Z bank cin src++
 ReorderedGenericCache.cachedAdd k src ((acc.take 140).drop 10) (bank.take 129) hs cin++
 C163Carry.buildPost acc Z bank cin src

theorem plain_split(acc Z bank:List Wire)(cin:Wire)(src:List Wire)(hsrc:src.length=130):
 ReorderedCPlain.build acc Z bank cin src=
 ReorderedCHead.head acc Z bank cin src++
 mappedAdd (mappedRead src false) ((acc.take 140).drop 10) (bank.take 129) cin++
 C163Carry.buildPost acc Z bank cin src:=by
 simp [ReorderedCPlain.build,ReorderedCPre.pre,ReorderedCHead.head,Acc.op,
  Acc.tx,Acc.ty,Acc.tc,Acc.earlyTerm,hsrc,MixedLiteralAdderDevelop.read_add_eq,List.append_assoc]

theorem build_frame (k:Nat)(acc Z bank:List Wire)(cin:Wire)(src hs:List Wire)
 (hacc:acc.length=163)(hsrc:src.length=130)
 (hf:∀f∈earlyHTerms src,Acc.Fits acc Z bank cin 163 f)
 (s:State)(m:List Bool)(hz:∀q∈Z,s.basis q=false)(hb:∀q∈bank,s.basis q=false)
 (hi:s.basis cin=false)(ha:regValue acc s.basis=0)
 (hk:k≤124)(ndhs:hs.Nodup)(fresh:∀h∈hs,h∉bank)
 (off:∀h∈hs,h∉wires (ReorderedCPlain.build acc Z bank cin src))
 (zero:∀h∈hs,s.basis h=false):
 run (build k acc Z bank cin src hs) m s=
 scatterState hs (ReorderedCacheBits.values 4 k (regValue src s.basis) (976*regValue src s.basis/1024))
  (run (ReorderedCPlain.build acc Z bank cin src) m s):=by
 let H:=regValue src s.basis
 let head:=ReorderedCHead.head acc Z bank cin src
 let t:=run head (m.take (measurementCount head)) s
 have hH:H<2^130:=by simpa only [H,hsrc] using regValue_lt src s.basis
 have hf10:=hf _ (C163NarrowAcc.terms_mem src).2.1
 have preFrame:=ReorderedCHead.head_triple acc Z bank cin src hacc (by omega) hf s.basis hz hb hi s
  (m.take (measurementCount head)) ⟨ha,fun _ _=>rfl⟩
 have away(q:Wire)(hq:q∈src++Z++bank ∨ q=cin):q∉acc:=by
  intro bad
  have h:=List.nodup_iff_count_le_one.mp hf10.nd q
  have a:=List.count_pos_iff.mpr bad
  rcases hq with hq|rfl
  · have b:=List.count_pos_iff.mpr hq
    simp only [List.count_cons,List.count_append,Acc.earlyTerm] at h b
    split at h <;> omega
  · simp only [List.count_cons,List.count_append,beq_self_eq_true,if_true,Acc.earlyTerm] at h
    omega
 have same(q:Wire)(hq:q∈src++Z++bank ∨ q=cin):t.basis q=s.basis q:=preFrame.2.2 q (away q hq)
 have fit:=ReorderedAcc.fits_prefix acc Z bank cin 163 140 (Acc.earlyTerm src false 10)
  (by decide) hf10 (by simp [Acc.earlyTerm,hsrc]) (by norm_num [Acc.earlyTerm])
 have nd:(cin::(src++(acc.take 140).drop 10++bank.take 129)).Nodup:=by
  simpa [Acc.tx,Acc.ty,Acc.tc,Acc.earlyTerm,hsrc] using
   ReorderedAcc.fits_nodup (acc.take 140) Z bank cin 140 (Acc.earlyTerm src false 10) fit
 have len:(acc.take 140).length=140:=by simp [hacc]
 have bl:(bank.take 129).length=129:=by
  have h:=fit.bankLen
  simp only [Acc.earlyTerm] at h
  simp only [List.length_take]
  omega
 have pref:=regValue_take_drop_of_lt acc 140 ((2^140-48*H)%2^140) t.basis
  (by omega) preFrame.2.1 (Nat.mod_lt _ (by positivity))
 have sy:regValue ((acc.take 140).drop 10) t.basis=((2^140-48*H)%2^140)/1024:=by
  rw [CuccaroStreamedSquareWideLayout.regValue_drop_div _ _ (by rw [len];decide),pref.1]
  rfl
 have sh:regValue src t.basis=H:=regValue_congr _ _ _ (fun q hq=>same q (Or.inl (by simp [hq])))
 have sb:∀q∈bank.take 129,t.basis q=false:=by
  intro q hq
  exact (same q (Or.inl (by simp [List.mem_of_mem_take hq]))).trans (hb q (List.mem_of_mem_take hq))
 have si:t.basis cin=false:=(same cin (Or.inr rfl)).trans hi
 have vals:=ReorderedCacheBits.forward_values 4 k H (((2^140-48*H)%2^140)/1024) (976*H/1024)
  src ((acc.take 140).drop 10) (bank.take 129) cin t
  (by omega) (by simp only [List.length_drop,len];omega) (by rw [bl];omega)
  nd sb si sh sy (fun j hj=>by
   simpa only [show 130+10=140 by decide] using
    ReorderedCacheArithmetic.high_add_low 130 (4+j+1) H (by omega) hH)
 have frame:=ReorderedGenericCache.cached_context_frame head (C163Carry.buildPost acc Z bank cin src)
  k src ((acc.take 140).drop 10) (bank.take 129) hs cin
  (by omega) (by simp only [List.length_drop,len];omega) (by rw [bl];omega) ndhs
  (fun h hh bad=>fresh h hh (List.mem_of_mem_take bad))
  (by simpa only [head,←plain_split acc Z bank cin src hsrc] using off) s m zero
 have valEq:(((bank.take 129).drop 4).take k).map
  (run (head++carryPrefix (4+k) src ((acc.take 140).drop 10) (bank.take 129) cin)
    (m.take (measurementCount (head++carryPrefix (4+k) src ((acc.take 140).drop 10) (bank.take 129) cin))) s).basis
  =ReorderedCacheBits.values 4 k H (976*H/1024):=by
  simpa only [run_append,measurementCount_append,carryPrefix_measurements,Nat.add_zero,
   List.take_take,Nat.min_self,List.drop_take_self,t] using vals
 rw [valEq] at frame
 simpa only [build,head,←plain_split acc Z bank cin src hsrc,H] using frame

theorem measurement_eq(k:Nat)(acc Z bank:List Wire)(cin:Wire)(src hs:List Wire)
 (hacc:acc.length=163)(hsrc:src.length=130)(hbank:129≤bank.length)(hk:k≤124):
 measurementCount (build k acc Z bank cin src hs)=measurementCount (ReorderedCPlain.build acc Z bank cin src):=by
 have len:(acc.take 140).length=140:=by simp [hacc]
 have bl:(bank.take 129).length=129:=by simp [Nat.min_eq_left hbank]
 have counts:=ReorderedGenericCache.count_balance k src ((acc.take 140).drop 10) (bank.take 129) hs cin
  (by omega) (by simp only [List.length_drop,len];omega) (by rw [bl];omega)
 rw [plain_split acc Z bank cin src hsrc]
 simp only [build,measurementCount_append,counts.2.1]



end ECDSAAdd.Entrant.ReorderedCBuild

end

-- Verified component ReorderedConsumedSub
section
open ECDSAAdd ECDSAAdd.Arithmetic ECDSAAdd.Entrant
namespace ECDSAAdd.Entrant.ReorderedConsumedSub
open InverseCarryDevelop ThirdSavedCarryDevelop ManyACarryDevelop
set_option autoImplicit false

set_option maxHeartbeats 10000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

def plain (xs ys cs:List Wire)(cin:Wire):Program:=
 notRegister ys++mappedAdd (mappedRead xs false) ys cs cin++notRegister ys
def consumed (k:Nat)(xs ys cs hs:List Wire)(cin:Wire):Program:=
 notRegister ys++ReorderedGenericCache.consumedAdd k xs ys cs hs cin++notRegister ys

theorem frame(k:Nat)(xs ys cs hs:List Wire)(cin:Wire)
 (hx:k+6≤xs.length)(hy:k+6≤ys.length)(hc:k+4≤cs.length)
 (hxy:xs.length=ys.length)(hcs:cs.length+1=ys.length)
 (hn:(cin::(xs++ys++cs)).Nodup)(nd:hs.Nodup)(len:hs.length=k)
 (fresh:∀h∈hs,h∉cin::(xs++ys++cs))
 (s:State)(m:List Bool)(hz:∀q∈cs,s.basis q=false)(hi:s.basis cin=false)
 (H C:Nat)(source:regValue xs s.basis=H)(target:regValue ys s.basis=C)
 (saved:hs.map s.basis=ReorderedCacheBits.values 4 k H C):
 run (consumed k xs ys cs hs cin) m s=
 scatterState hs (List.replicate hs.length false) (run (plain xs ys cs cin) m s):=by
 let u:=run (notRegister ys) [] s
 let v:=run (carryPrefix 4 xs ys cs cin) [] u
 have notM:measurementCount (notRegister ys)=0:=(notRegister_counts ys).2
 have offNot:∀h∈hs,h∉wires (notRegister ys):=by
  intro h hh bad
  rw [notRegister_wires] at bad
  exact fresh h hh (by simp only [List.mem_cons,List.mem_append];exact Or.inr (Or.inl (Or.inr (List.mem_toFinset.mp bad))))
 have untouched(h:Wire)(hh:h∈hs):v.basis h=s.basis h:=by
  have bankOff:h∉cs.take 4:=by
   intro bad
   exact fresh h hh (by simp only [List.mem_cons,List.mem_append];exact Or.inr (Or.inr (List.mem_of_mem_take bad)))
  exact (carryPrefix_preserves 4 xs ys cs cin hn u [] h bankOff).trans
   (run_preserves_outside (notRegister ys) [] s h (offNot h hh))
 have ndc:cs.Nodup:=(List.nodup_append'.mp (List.nodup_cons.mp hn).2).2.1
 have dis:=List.disjoint_take_drop ndc (show 4≤4 by omega)
 have cys:∀q∈cs,q∉ys:=by
  intro q hq bad
  exact List.disjoint_left.mp (List.nodup_append'.mp (List.nodup_cons.mp hn).2).2.2
   (List.mem_append_right _ bad) hq
 have zero:∀q∈(cs.drop 4).take k,v.basis q=false:=by
  intro q hq
  have hdrop:=List.mem_of_mem_take hq
  have b:=List.mem_of_mem_drop hdrop
  have outside:q∉cs.take 4:=fun bad=>List.disjoint_left.mp dis bad hdrop
  change (run (carryPrefix 4 xs ys cs cin) [] u).basis q=false
  rw [carryPrefix_preserves 4 xs ys cs cin hn u [] q outside]
  change (run (notRegister ys) [] s).basis q=false
  rw [run_preserves_outside (notRegister ys) [] s q (by simpa only [notRegister_wires,List.mem_toFinset] using cys q b)]
  exact hz q b
 have vals:=ReorderedCacheBits.inverse_values 4 k H C xs ys cs cin s (by omega) (by omega) (by omega) hn hz hi source target
 have split:=prefix_compose 4 k xs ys cs cin (by omega) (by omega) (by omega)
 have valsAfter:((cs.drop 4).take k).map (run (prefixAfter 4 k xs ys cs cin) [] v).basis=
  ReorderedCacheBits.values 4 k H C:=by
  simpa only [subPreN,split,run_append,notM,carryPrefix_measurements,List.take_zero,List.drop_zero,u,v,prefixAfter] using vals
 have savedV:hs.map v.basis=((cs.drop 4).take k).map (run (prefixAfter 4 k xs ys cs cin) [] v).basis:=by
  have unchanged:hs.map v.basis=hs.map s.basis:=List.map_congr_left untouched
  exact unchanged.trans (saved.trans valsAfter.symm)
 have splitAdd:=mappedAdd_split (4+k) xs ys cs cin (by omega) (by omega) (by omega)
 have suffixOff:∀h∈hs,h∉wires (mappedSuffix (4+k) xs ys cs cin):=by
  intro h hh bad
  have all: h∉wires (mappedAdd (mappedRead xs false) ys cs cin):=by
   rw [MixedLiteralAdderDevelop.read_add_eq]
   intro hit
   rw [addInPlace_wires xs ys cs cin hxy hcs] at hit
   exact fresh h hh (List.mem_toFinset.mp hit)
  apply all
  rw [splitAdd,wires_append]
  exact Finset.mem_union_right _ bad
 have fr:=ReorderedGenericCache.consumedAdd_frame k xs ys cs hs cin hx hy hc hn nd len
  (fun h hh bad=>fresh h hh (by simp only [List.mem_cons,List.mem_append];exact Or.inr (Or.inr (List.mem_of_mem_drop (List.mem_of_mem_take bad)))))
  suffixOff u (m.take (measurementCount (mappedAdd (mappedRead xs false) ys cs cin))) zero savedV
 have count:=ReorderedGenericCache.count_balance k xs ys cs hs cin hx hy hc
 simp only [consumed,plain,List.append_assoc,run_append,notM,count.2.2.2,List.take_zero,List.drop_zero]
 rw [fr,run_scatter _ hs _ _ _ offNot]

theorem measurement_eq(k:Nat)(xs ys cs hs:List Wire)(cin:Wire)
 (hx:k+6≤xs.length)(hy:k+6≤ys.length)(hc:k+4≤cs.length):
 measurementCount (consumed k xs ys cs hs cin)=measurementCount (plain xs ys cs cin):=by
 have h:=ReorderedGenericCache.count_balance k xs ys cs hs cin hx hy hc
 simp only [consumed,plain,measurementCount_append,h.2.2.2]

theorem replace_middle (before after old new:Program)(hs:List Wire)(values:List Bool)
 (s:State)(m:List Bool)(count:measurementCount new=measurementCount old)
 (off:∀h∈hs,h∉wires after)
 (eq:run new ((m.drop (measurementCount before)).take (measurementCount old))
   (run before (m.take (measurementCount before)) s)=
  scatterState hs values (run old ((m.drop (measurementCount before)).take (measurementCount old))
   (run before (m.take (measurementCount before)) s))):
 run (before++new++after) m s=scatterState hs values (run (before++old++after) m s):=by
 simp only [List.append_assoc,run_append,count]
 rw [eq,run_scatter _ hs _ _ _ off]



end ECDSAAdd.Entrant.ReorderedConsumedSub

end

-- Verified component ReorderedCUnbuild
section
open ECDSAAdd ECDSAAdd.Entrant
namespace ECDSAAdd.Entrant.ReorderedCUnbuild
open Arithmetic InverseCarryDevelop ThirdSavedCarryDevelop ManyACarryDevelop
set_option autoImplicit false

set_option maxHeartbeats 10000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

def after(acc Z bank:List Wire)(cin:Wire)(src:List Wire):Program:=
 ReorderedCTail.tail acc Z bank cin src++Acc.seedOp acc Z 163 (Acc.earlyTerm src false 4)
def unbuild(k:Nat)(acc Z bank:List Wire)(cin:Wire)(src hs:List Wire):Program:=
 C163Carry.unbuildPre acc Z bank cin src++
 ReorderedConsumedSub.consumed k src ((acc.take 140).drop 10) (bank.take 129) hs cin++
 after acc Z bank cin src

theorem plain_split(acc Z bank:List Wire)(cin:Wire)(src:List Wire)(hsrc:src.length=130):
 ReorderedCPlain.unbuild acc Z bank cin src=
 C163Carry.unbuildPre acc Z bank cin src++
 ReorderedConsumedSub.plain src ((acc.take 140).drop 10) (bank.take 129) cin++
 after acc Z bank cin src:=by
 simp [ReorderedCPlain.unbuild,ReorderedConsumedSub.plain,after,Acc.op,
  Acc.tx,Acc.ty,Acc.tc,Acc.earlyTerm,hsrc,MixedLiteralAdderDevelop.read_add_eq,subInPlace,List.append_assoc]

theorem unbuild_frame(k:Nat)(acc Z bank:List Wire)(cin:Wire)(src hs:List Wire)
 (hacc:acc.length=163)(hsrc:src.length=130)
 (hf:∀f∈earlyHTerms src,Acc.Fits acc Z bank cin 163 f)
 (s:State)(m:List Bool)(hz:∀q∈Z,s.basis q=false)(hb:∀q∈bank,s.basis q=false)
 (hi:s.basis cin=false)(ha:regValue acc s.basis=4294968272*regValue src s.basis)
 (hk:k≤124)(ndhs:hs.Nodup)(lenhs:hs.length=k)
 (fresh:∀h∈hs,h∉cin::(src++acc++Z++bank))
 (off:∀h∈hs,h∉wires (ReorderedCPlain.unbuild acc Z bank cin src))
 (saved:hs.map s.basis=ReorderedCacheBits.values 4 k (regValue src s.basis) (976*regValue src s.basis/1024)):
 run (unbuild k acc Z bank cin src hs) m s=
 scatterState hs (List.replicate hs.length false) (run (ReorderedCPlain.unbuild acc Z bank cin src) m s):=by
 let H:=regValue src s.basis
 let pre:=C163Carry.unbuildPre acc Z bank cin src
 let t:=run pre (m.take (measurementCount pre)) s
 have hH:H<2^130:=by simpa only [H,hsrc] using regValue_lt src s.basis
 have hf10:=hf _ (C163NarrowAcc.terms_mem src).2.1
 have preFrame:=C163Carry.unbuildPre_triple acc Z bank cin src hacc hsrc hf s.basis hz hb hi s
  (m.take (measurementCount pre)) ⟨ha,fun _ _=>rfl⟩
 have away(q:Wire)(hq:q∈src++Z++bank ∨ q=cin):q∉acc:=by
  intro bad
  have h:=List.nodup_iff_count_le_one.mp hf10.nd q
  have a:=List.count_pos_iff.mpr bad
  rcases hq with hq|rfl
  · have b:=List.count_pos_iff.mpr hq
    simp only [List.count_cons,List.count_append,Acc.earlyTerm] at h b
    split at h <;> omega
  · simp only [List.count_cons,List.count_append,beq_self_eq_true,if_true,Acc.earlyTerm] at h
    omega
 have same(q:Wire)(hq:q∈src++Z++bank ∨ q=cin):t.basis q=s.basis q:=preFrame.2.2 q (away q hq)
 have fit:=ReorderedAcc.fits_prefix acc Z bank cin 163 140 (Acc.earlyTerm src false 10)
  (by decide) hf10 (by simp [Acc.earlyTerm,hsrc]) (by norm_num [Acc.earlyTerm])
 have nd:(cin::(src++(acc.take 140).drop 10++bank.take 129)).Nodup:=by
  simpa [Acc.tx,Acc.ty,Acc.tc,Acc.earlyTerm,hsrc] using
   ReorderedAcc.fits_nodup (acc.take 140) Z bank cin 140 (Acc.earlyTerm src false 10) fit
 have alen:(acc.take 140).length=140:=by simp [hacc]
 have bl:(bank.take 129).length=129:=by
  have h:=fit.bankLen
  simp only [Acc.earlyTerm] at h
  simp only [List.length_take]
  omega
 have pref:=regValue_take_drop_of_lt acc 140 (976*H) t.basis
  (by omega) preFrame.2.1 (by norm_num at hH ⊢;omega)
 have sy:regValue ((acc.take 140).drop 10) t.basis=976*H/1024:=by
  rw [CuccaroStreamedSquareWideLayout.regValue_drop_div _ _ (by rw [alen];decide),pref.1]
  rfl
 have sh:regValue src t.basis=H:=regValue_congr _ _ _ (fun q hq=>same q (Or.inl (by simp [hq])))
 have sb:∀q∈bank.take 129,t.basis q=false:=by
  intro q hq
  exact (same q (Or.inl (by simp [List.mem_of_mem_take hq]))).trans (hb q (List.mem_of_mem_take hq))
 have si:t.basis cin=false:=(same cin (Or.inr rfl)).trans hi
 have savedT:hs.map t.basis=ReorderedCacheBits.values 4 k H (976*H/1024):=by
  rw [List.map_congr_left (fun h hh=>preFrame.2.2 h (by
   intro bad
   exact fresh h hh (by simp [bad])))]
  exact saved
 have freshSmall:∀h∈hs,h∉cin::(src++(acc.take 140).drop 10++bank.take 129):=by
  intro h hh bad
  apply fresh h hh
  simp only [List.mem_cons,List.mem_append] at bad ⊢
  rcases bad with a|((a|a)|a)
  · exact Or.inl a
  · exact Or.inr (Or.inl (Or.inl (Or.inl a)))
  · exact Or.inr (Or.inl (Or.inl (Or.inr (List.mem_of_mem_take (List.mem_of_mem_drop a)))))
  · exact Or.inr (Or.inr (List.mem_of_mem_take a))
 have fr:=ReorderedConsumedSub.frame k src ((acc.take 140).drop 10) (bank.take 129) hs cin
  (by omega) (by simp only [List.length_drop,alen];omega) (by rw [bl];omega)
  (by simp [hsrc,alen]) (by simp [bl,alen]) nd ndhs lenhs freshSmall t
  ((m.drop (measurementCount pre)).take (measurementCount
    (ReorderedConsumedSub.plain src ((acc.take 140).drop 10) (bank.take 129) cin)))
  sb si H (976*H/1024) sh sy savedT
 have count:=ReorderedConsumedSub.measurement_eq k src ((acc.take 140).drop 10) (bank.take 129) hs cin
  (by omega) (by simp only [List.length_drop,alen];omega) (by rw [bl];omega)
 have offAfter:∀h∈hs,h∉wires (after acc Z bank cin src):=by
  intro h hh bad
  apply off h hh
  rw [plain_split acc Z bank cin src hsrc,wires_append,wires_append]
  exact Finset.mem_union_right _ bad
 have result:=ReorderedConsumedSub.replace_middle pre (after acc Z bank cin src)
  (ReorderedConsumedSub.plain src ((acc.take 140).drop 10) (bank.take 129) cin)
  (ReorderedConsumedSub.consumed k src ((acc.take 140).drop 10) (bank.take 129) hs cin)
  hs (List.replicate hs.length false) s m count offAfter fr
 simpa only [unbuild,pre,←plain_split acc Z bank cin src hsrc] using result


end ECDSAAdd.Entrant.ReorderedCUnbuild

end

-- Verified component ReorderedCLoop
section
open ECDSAAdd ECDSAAdd.Entrant
namespace ECDSAAdd.Entrant.ReorderedCLoop
open Arithmetic InverseCarryDevelop ThirdSavedCarryDevelop ManyACarryDevelop
set_option autoImplicit false

set_option maxHeartbeats 10000000
set_option maxRecDepth 100000

theorem loop_eq(k:Nat)(acc Z bank:List Wire)(cin:Wire)(src hs:List Wire)(middle:Program)
 (hacc:acc.length=163)(hsrc:src.length=130)
 (hf:∀f∈earlyHTerms src,Acc.Fits acc Z bank cin 163 f)
 (s:State)(m:List Bool)(hz:∀q∈Z,s.basis q=false)(hb:∀q∈bank,s.basis q=false)
 (hi:s.basis cin=false)(ha:regValue acc s.basis=0)
 (hk:k≤124)(nd:hs.Nodup)(len:hs.length=k)
 (fresh:∀h∈hs,h∉cin::(src++acc++Z++bank))
 (offF:∀h∈hs,h∉wires (ReorderedCPlain.build acc Z bank cin src))
 (offI:∀h∈hs,h∉wires (ReorderedCPlain.unbuild acc Z bank cin src))
 (offM:∀h∈hs,h∉wires middle)(zero:∀h∈hs,s.basis h=false)
 (good:WReady acc Z bank cin src (regValue src s.basis)
   (middleState (ReorderedCPlain.build acc Z bank cin src) middle s m)):
 run (ReorderedCBuild.build k acc Z bank cin src hs++middle++ReorderedCUnbuild.unbuild k acc Z bank cin src hs) m s=
 run (ReorderedCPlain.build acc Z bank cin src++middle++ReorderedCPlain.unbuild acc Z bank cin src) m s:=by
 let H:=regValue src s.basis
 let vs:=ReorderedCacheBits.values 4 k H (976*H/1024)
 let u:=middleState (ReorderedCPlain.build acc Z bank cin src) middle s m
 let t:=scatterState hs vs u
 have ready:WReady acc Z bank cin src H t:=WReady_scatter acc Z bank cin src H hs vs u fresh good
 have saved:hs.map t.basis=ReorderedCacheBits.values 4 k (regValue src t.basis) (976*regValue src t.basis/1024):=by
  rw [ready.2.1]
  exact scatter_saved_map hs vs u nd (by simp [vs,ReorderedCacheBits.values,len])
 have av:regValue acc t.basis=4294968272*regValue src t.basis:=by
  rw [ready.2.1]
  exact ready.1
 have forward:=ReorderedCBuild.build_frame k acc Z bank cin src hs hacc hsrc hf s
  (m.take (measurementCount (ReorderedCPlain.build acc Z bank cin src))) hz hb hi ha hk nd
  (fun h hh bad=>fresh h hh (by simp [bad])) offF zero
 have inverse:=ReorderedCUnbuild.unbuild_frame k acc Z bank cin src hs hacc hsrc hf t
  (m.drop (measurementCount (ReorderedCPlain.build acc Z bank cin src)+measurementCount middle))
  ready.2.2.1 ready.2.2.2.1 ready.2.2.2.2 av hk nd len fresh offI saved
 have hb129:129≤bank.length:=by
  have h:=(hf _ (C163NarrowAcc.terms_mem src).2.1).bankLen
  norm_num [Acc.earlyTerm] at h
  omega
 have count:=ReorderedCBuild.measurement_eq k acc Z bank cin src hs hacc hsrc hb129 hk
 exact cached_pair_many_eq (ReorderedCPlain.build acc Z bank cin src) (ReorderedCBuild.build k acc Z bank cin src hs)
  middle (ReorderedCPlain.unbuild acc Z bank cin src) (ReorderedCUnbuild.unbuild k acc Z bank cin src hs)
  hs vs count offF offM offI nd s m zero forward inverse


end ECDSAAdd.Entrant.ReorderedCLoop

end

-- Verified component ReorderedFrameUnique
section
open ECDSAAdd ECDSAAdd.Arithmetic ECDSAAdd.Entrant
namespace ECDSAAdd.Entrant.ReorderedFrameUnique
set_option autoImplicit false


theorem unique(acc:List Wire)(base:BasisState)(V:Nat)(s t:BasisState)
 (hs:SquareFrame acc base V s)(ht:SquareFrame acc base V t):s=t:=by
 funext q
 by_cases hq:q∈acc
 · exact regValue_equal_bits acc s t (hs.1.trans ht.1.symm) q hq
 · exact (hs.2 q hq).trans (ht.2 q hq).symm

theorem program_eq(acc:List Wire)(base:BasisState)(I V:Nat)(p q:Program)
 (hp:Triple (SquareFrame acc base I) p (SquareFrame acc base V))
 (hq:Triple (SquareFrame acc base I) q (SquareFrame acc base V))
 (s:State)(mp mq:List Bool)(h:SquareFrame acc base I s.basis):run p mp s=run q mq s:=by
 have a:=hp s mp h
 have b:=hq s mq h
 apply State.extensionality
 · exact a.1.trans b.1.symm
 · exact unique acc base V _ _ a.2 b.2

theorem c_build_eq(acc Z bank:List Wire)(cin:Wire)(src:List Wire)
 (hacc:acc.length=163)(hsrc:src.length=130)
 (hf:∀f∈earlyHTerms src,Acc.Fits acc Z bank cin 163 f)
 (s:State)(mp mq:List Bool)(hz:∀q∈Z,s.basis q=false)(hb:∀q∈bank,s.basis q=false)
 (hi:s.basis cin=false)(ha:regValue acc s.basis=0):
 run (ReorderedCPlain.build acc Z bank cin src) mp s=run (C163NarrowAcc.build8 acc Z bank cin src) mq s:=by
 exact program_eq acc s.basis 0 (4294968272*regValue src s.basis) _ _
  (ReorderedCPlain.build_triple acc Z bank cin src hacc hsrc hf s.basis hz hb hi)
  (C163NarrowAcc.build8_triple acc Z bank cin src hacc (by omega) hf s.basis hz hb hi)
  s mp mq ⟨ha,fun _ _=>rfl⟩

theorem c_unbuild_eq(acc Z bank:List Wire)(cin:Wire)(src:List Wire)
 (hacc:acc.length=163)(hsrc:src.length=130)
 (hf:∀f∈earlyHTerms src,Acc.Fits acc Z bank cin 163 f)
 (s:State)(mp mq:List Bool)(hz:∀q∈Z,s.basis q=false)(hb:∀q∈bank,s.basis q=false)
 (hi:s.basis cin=false)(ha:regValue acc s.basis=4294968272*regValue src s.basis):
 run (ReorderedCPlain.unbuild acc Z bank cin src) mp s=run (C163SourceAdd.unbuild acc Z bank cin src) mq s:=by
 exact program_eq acc s.basis (4294968272*regValue src s.basis) 0 _ _
  (ReorderedCPlain.unbuild_triple acc Z bank cin src hacc hsrc hf s.basis hz hb hi)
  (C163SourceAdd.unbuild_triple acc Z bank cin src hacc hsrc hf s.basis hz hb hi)
  s mp mq ⟨ha,fun _ _=>rfl⟩



end ECDSAAdd.Entrant.ReorderedFrameUnique

end

-- Verified component ReorderedRetape
section
open ECDSAAdd ECDSAAdd.Arithmetic ECDSAAdd.Entrant
namespace ECDSAAdd.Entrant.ReorderedRetape
open InverseCarryDevelop ThirdSavedCarryDevelop ManyACarryDevelop
set_option autoImplicit false

set_option maxHeartbeats 10000000
set_option maxRecDepth 100000

def tape(oldCount newCount:Nat)(m:List Bool):List Bool:=List.replicate oldCount false++m.drop newCount
theorem drop_tape(oldCount newCount:Nat)(m:List Bool):
 (tape oldCount newCount m).drop oldCount=m.drop newCount:=by simp [tape]

theorem c_middle_eq(acc Z bank:List Wire)(cin:Wire)(src:List Wire)(middle:Program)
 (hacc:acc.length=163)(hsrc:src.length=130)
 (hf:∀f∈earlyHTerms src,Acc.Fits acc Z bank cin 163 f)
 (s:State)(m:List Bool)(hz:∀q∈Z,s.basis q=false)(hb:∀q∈bank,s.basis q=false)
 (hi:s.basis cin=false)(ha:regValue acc s.basis=0):
 middleState (ReorderedCPlain.build acc Z bank cin src) middle s m=
 middleState (C163NarrowAcc.build8 acc Z bank cin src) middle s
  (tape (measurementCount (C163NarrowAcc.build8 acc Z bank cin src))
    (measurementCount (ReorderedCPlain.build acc Z bank cin src)) m):=by
 unfold middleState
 rw [drop_tape]
 rw [ReorderedFrameUnique.c_build_eq acc Z bank cin src hacc hsrc hf s _ _ hz hb hi ha]

theorem c_loop_eq(acc Z bank:List Wire)(cin:Wire)(src:List Wire)(middle:Program)
 (hacc:acc.length=163)(hsrc:src.length=130)
 (hf:∀f∈earlyHTerms src,Acc.Fits acc Z bank cin 163 f)
 (s:State)(m:List Bool)(hz:∀q∈Z,s.basis q=false)(hb:∀q∈bank,s.basis q=false)
 (hi:s.basis cin=false)(ha:regValue acc s.basis=0)
 (good:∀record:List Bool,WReady acc Z bank cin src (regValue src s.basis)
   (middleState (C163NarrowAcc.build8 acc Z bank cin src) middle s record)):
 run (ReorderedCPlain.build acc Z bank cin src++middle++ReorderedCPlain.unbuild acc Z bank cin src) m s=
 run (C163NarrowAcc.build8 acc Z bank cin src++middle++C163SourceAdd.unbuild acc Z bank cin src)
  (tape (measurementCount (C163NarrowAcc.build8 acc Z bank cin src))
    (measurementCount (ReorderedCPlain.build acc Z bank cin src)) m) s:=by
 let record:=tape (measurementCount (C163NarrowAcc.build8 acc Z bank cin src))
    (measurementCount (ReorderedCPlain.build acc Z bank cin src)) m
 let u:=middleState (C163NarrowAcc.build8 acc Z bank cin src) middle s record
 have ready:=good record
 have eq:=c_middle_eq acc Z bank cin src middle hacc hsrc hf s m hz hb hi ha
 simp only [run_three]
 change run (ReorderedCPlain.unbuild acc Z bank cin src) _
   (middleState (ReorderedCPlain.build acc Z bank cin src) middle s m)=
  run (C163SourceAdd.unbuild acc Z bank cin src) _ u
 rw [eq]
 apply ReorderedFrameUnique.c_unbuild_eq acc Z bank cin src hacc hsrc hf u _ _
  ready.2.2.1 ready.2.2.2.1 ready.2.2.2.2
 rw [ready.2.1]
 exact ready.1


end ECDSAAdd.Entrant.ReorderedRetape

end

-- Verified component ReorderedCFixedDefs
section
open ECDSAAdd ECDSAAdd.Entrant
namespace ECDSAAdd.Entrant.ReorderedCFixed
open Arithmetic Arithmetic.CuccaroStreamedSquareWideLayout InverseCarryDevelop ThirdSavedCarryDevelop
 ManyACarryDevelop C163Low4Middle
set_option autoImplicit false

set_option maxHeartbeats 100000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false
attribute [local irreducible] ECDSAAdd.run

abbrev p:=C163Low4Middle.p
def hosts:List Wire:=q::r::p::hs
def loop:Program:=ReorderedCBuild.build 99 ga pad bank L.core.cin src hosts++bankChecked.out++
 ReorderedCUnbuild.unbuild 99 ga pad bank L.core.cin src hosts

theorem host_geometry:hosts.Nodup ∧ hosts.length=99 ∧
 (∀h∈hosts,h∉L.core.cin::(src++ga++pad++bank)):=by decide +kernel

end ECDSAAdd.Entrant.ReorderedCFixed

end

-- Verified component ReorderedCFixedSupportList
section
open ECDSAAdd ECDSAAdd.Entrant
namespace ECDSAAdd.Entrant.ReorderedCFixed
open Arithmetic Arithmetic.CuccaroStreamedSquareWideLayout InverseCarryDevelop ThirdSavedCarryDevelop
 ManyACarryDevelop C163Low4Middle
set_option autoImplicit false

set_option maxHeartbeats 100000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

theorem off_plain:∀h∈hosts,h∉wires (ReorderedCPlain.build ga pad bank L.core.cin src) ∧
 h∉wires (ReorderedCPlain.unbuild ga pad bank L.core.cin src):=by
 have f6:=ReorderedAcc.fits_prefix ga pad bank L.core.cin 163 140 (Acc.earlyTerm src true 6)
  (by decide) (fits _ (C163NarrowAcc.terms_mem src).2.2.1) (by decide) (by decide)
 have f10:=ReorderedAcc.fits_prefix ga pad bank L.core.cin 163 140 (Acc.earlyTerm src false 10)
  (by decide) (fits _ (C163NarrowAcc.terms_mem src).2.1) (by decide) (by decide)
 have f32:=Acc.fits_prefix ga pad bank L.core.cin 163 163 (Acc.earlyTerm src false 32)
  (by decide) (fits _ (C163NarrowAcc.terms_mem src).2.2.2) (by decide)
 have w6:=ReorderedAcc.op_wires (ga.take 140) pad bank L.core.cin 140 true (Acc.earlyTerm src true 6) (by decide) f6
 have w10(neg:Bool):=ReorderedAcc.op_wires (ga.take 140) pad bank L.core.cin 140 neg (Acc.earlyTerm src false 10) (by decide) f10
 have w32:=Acc.op_wires (ga.take 163) pad bank L.core.cin 163 false (Acc.earlyTerm src false 32) (by decide) f32
 have small6:∀h∈hosts,h∉(L.core.cin::(Acc.tx pad 140 (Acc.earlyTerm src true 6)++
  Acc.ty (ga.take 140) (Acc.earlyTerm src true 6)++Acc.tc bank 140 (Acc.earlyTerm src true 6))).toFinset:=by
  simp only [List.mem_toFinset]
  decide +kernel
 have small10:∀h∈hosts,h∉(L.core.cin::(Acc.tx pad 140 (Acc.earlyTerm src false 10)++
  Acc.ty (ga.take 140) (Acc.earlyTerm src false 10)++Acc.tc bank 140 (Acc.earlyTerm src false 10))).toFinset:=by
  simp only [List.mem_toFinset]
  decide +kernel
 have small32:∀h∈hosts,h∉(L.core.cin::(Acc.tx pad 163 (Acc.earlyTerm src false 32)++
  Acc.ty (ga.take 163) (Acc.earlyTerm src false 32)++Acc.tc bank 163 (Acc.earlyTerm src false 32))).toFinset:=by
  simp only [List.mem_toFinset]
  decide +kernel
 have seed:=Acc.seed_support ga pad bank L.core.cin 163 (Acc.earlyTerm src false 4)
  lengths.1 (fits _ (C163NarrowAcc.terms_mem src).1)
 have tailSupport:=KnownOutputAdder.program_support (mappedRead (src++pad.take 4) false)
  (ReorderedKnownTail.desired src) ((ga.take 140).drop 6) (bank.take 133) L.core.cin
 rw [mappedRead_wires,ReorderedKnownTail.desired_wires] at tailSupport
 have smallTail:∀h∈hosts,h∉((src++pad.take 4)++src.drop 2++(ga.take 140).drop 6++bank.take 133++[L.core.cin]).toFinset:=by
  simp only [List.mem_toFinset]
  decide +kernel
 intro h hh
 have seedOff:h∉wires (Acc.seedOp ga pad 163 (Acc.earlyTerm src false 4)):=by
  intro bad
  exact host_geometry.2.2 h hh (by simpa only [Acc.earlyTerm,List.mem_toFinset] using seed bad)
 have op6Off:h∉wires (Acc.op (ga.take 140) pad bank L.core.cin 140 true (Acc.earlyTerm src true 6)):=by
  rw [w6];exact small6 h hh
 have op10Off(neg:Bool):h∉wires (Acc.op (ga.take 140) pad bank L.core.cin 140 neg (Acc.earlyTerm src false 10)):=by
  rw [w10 neg];exact small10 h hh
 have op32Off:h∉wires (Acc.op (ga.take 163) pad bank L.core.cin 163 false (Acc.earlyTerm src false 32)):=by
  rw [w32];exact small32 h hh
 have tailOff:h∉wires (ReorderedCTail.tail ga pad bank L.core.cin src):=by
  exact fun bad=>smallTail h hh (tailSupport bad)
 have oldOff: h∉wires (C163SourceAdd.unbuild ga pad bank L.core.cin src):=
  (off_base h (host_geometry.2.2 h hh)).2
 have preOff:h∉wires (C163Carry.unbuildPre ga pad bank L.core.cin src):=by
  have pieces:=oldOff
  simp only [C163SourceAdd.unbuild,wires_append,Finset.mem_union,not_or] at pieces
  exact pieces.1.1.1
 constructor
 · simpa only [ReorderedCPlain.build,ReorderedCPre.pre,C163Carry.buildPost,wires_append,
    Finset.mem_union,not_or,and_assoc] using And.intro seedOff (And.intro op6Off (And.intro (op10Off false) op32Off))
 · simpa only [ReorderedCPlain.unbuild,wires_append,Finset.mem_union,not_or,and_assoc] using
    And.intro preOff (And.intro (op10Off true) (And.intro tailOff seedOff))


end ECDSAAdd.Entrant.ReorderedCFixed

end

-- Verified component ReorderedBankSupport
section
open ECDSAAdd ECDSAAdd.Entrant
namespace ECDSAAdd.Entrant.ReorderedBankSupport
open C163Low4Middle
set_option autoImplicit false

set_option maxRecDepth 100000
set_option maxHeartbeats 50000000
attribute [local irreducible] ECDSAAdd.wires specialChecked bankChecked

theorem subset:wires bankChecked.out⊆wires specialChecked.out:=
 (ZeroSetDevelop.SRewrites.support hs specialChecked.out bankChecked.out bank_cert).1


theorem free:∀h∈hs,h∉wires bankChecked.out:=
 (ZeroSetDevelop.SRewrites.support hs specialChecked.out bankChecked.out bank_cert).2


theorem q_free:C163Low4Middle.q∉wires bankChecked.out:=fun bad=>special_free.1 (subset bad)

theorem r_free:C163Low4Middle.r∉wires bankChecked.out:=fun bad=>special_free.2 (subset bad)

theorem p_free:C163Low4Middle.p∉wires bankChecked.out:=fun bad=>special_p_free (subset bad)

end ECDSAAdd.Entrant.ReorderedBankSupport

end

-- Verified component ReorderedCFixed
section
open ECDSAAdd ECDSAAdd.Entrant
namespace ECDSAAdd.Entrant.ReorderedCFixed
open Arithmetic Arithmetic.CuccaroStreamedSquareWideLayout InverseCarryDevelop ThirdSavedCarryDevelop
 ManyACarryDevelop C163Low4Middle
set_option autoImplicit false

set_option maxHeartbeats 100000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false
attribute [local irreducible] ECDSAAdd.run ECDSAAdd.wires specialChecked bankChecked













theorem off_middle:∀h∈hosts,h∉wires bankChecked.out:=by
 change ∀h∈q::r::C163Low4Middle.p::hs,h∉wires bankChecked.out
 rw [List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_cons]
 exact ⟨ReorderedBankSupport.q_free,ReorderedBankSupport.r_free,ReorderedBankSupport.p_free,ReorderedBankSupport.free⟩



theorem transport(Q:BasisState→Prop)(s a b:State)(e:a=b)(hb:b.phase=s.phase ∧ Q b.basis):
 a.phase=s.phase ∧ Q a.basis:=e.symm ▸ hb

theorem frame(base:BasisState)(hc:L.PairClean base)(hp:base p=false)(hd:base d=false)
 (O:Nat)(hO:O<SquareReduction.p):
 Triple (SquareFrame L.core.out base O) loop
  (SquareFrame L.core.out base
   (((if base g then C163Low4Facts.Klow-C163Fold.payload L base else C163Fold.payload L base)+
    (SquareReduction.p-1-O))%SquareReduction.p)):=by
 intro s m hf
 have len:=lengths
 have fit:=fits
 have clean:=L.squareFrame_clean hn base s.basis O hf hc
 have hz:∀u∈pad,s.basis u=false:=fun u hu=>
  (regValue_zero _ _).mp clean.pad u (List.mem_of_mem_drop (List.mem_of_mem_take hu))
 have hb:∀u∈bank,s.basis u=false:=fun u hu=>
  (regValue_zero _ _).mp clean.pad u (List.mem_of_mem_take hu)
 have ha:regValue ga s.basis=0:=C163Low4Ghost.ghostAcc_zero L s.basis clean
 have qz:s.basis q=false:=(regValue_zero _ _).mp clean.work q (by decide)
 have rz:s.basis r=false:=(regValue_zero _ _).mp clean.work r (by decide)
 have pz:s.basis p=false:=(hf.2 p (by decide)).trans hp
 have dz:s.basis d=false:=(hf.2 d (by decide)).trans hd
 have zeroU:∀u∈hs,s.basis u=false:=by
  intro u hu
  rcases List.mem_append.mp hu with hu|hu
  · rcases List.mem_append.mp hu with hu|hu
    · exact (regValue_zero _ _).mp clean.work u (List.mem_of_mem_drop hu)
    · have e:u=d:=by simpa only [List.mem_singleton] using hu
      subst u
      exact dz
  · exact (regValue_zero _ _).mp clean.work u (List.mem_of_mem_take hu)
 have zero:∀u∈hosts,s.basis u=false:=by
  intro u hu
  simp only [hosts,List.mem_cons] at hu
  rcases hu with rfl|rfl|rfl|hu
  · exact qz
  · exact rz
  · exact pz
  · exact zeroU u hu
 have offHs:∀u∈hs,u∉wires (ReorderedCPlain.build ga pad bank L.core.cin src):=by
  intro u hu
  exact (off_plain u (by simp only [hosts,List.mem_cons];exact Or.inr (Or.inr (Or.inr hu)))).1
 have goodOld:=fun record=>good base hc O hO s record hf
 have goodSpecial:WReady ga pad bank L.core.cin src (regValue src s.basis)
  (middleState (ReorderedCPlain.build ga pad bank L.core.cin src) specialChecked.out s m):=by
  rw [ReorderedRetape.c_middle_eq ga pad bank L.core.cin src specialChecked.out
   len.1 len.2.2.2 fit s m hz hb clean.cin ha]
  exact goodOld _
 have middleEq:=bank_cert.middle_eq hs specialChecked.out bankChecked.out
  (ReorderedCPlain.build ga pad bank L.core.cin src) s m zeroU offHs
 have goodBank:WReady ga pad bank L.core.cin src (regValue src s.basis)
  (middleState (ReorderedCPlain.build ga pad bank L.core.cin src) bankChecked.out s m):=by
  rw [middleEq]
  exact goodSpecial
 have cacheEq:=ReorderedCLoop.loop_eq 99 ga pad bank L.core.cin src hosts bankChecked.out
  len.1 len.2.2.2 fit s m hz hb clean.cin ha (by decide) host_geometry.1 host_geometry.2.1
  host_geometry.2.2 (fun u hu=>(off_plain u hu).1) (fun u hu=>(off_plain u hu).2) off_middle zero goodBank
 have middleReplace:=bank_cert.surround_eq hs specialChecked.out bankChecked.out
  (ReorderedCPlain.build ga pad bank L.core.cin src) (ReorderedCPlain.unbuild ga pad bank L.core.cin src)
  s m zeroU offHs
 have plainEq:=ReorderedRetape.c_loop_eq ga pad bank L.core.cin src specialChecked.out
  len.1 len.2.2.2 fit s m hz hb clean.cin ha goodOld
 let record:=ReorderedRetape.tape (measurementCount (C163NarrowAcc.build8 ga pad bank L.core.cin src))
  (measurementCount (ReorderedCPlain.build ga pad bank L.core.cin src)) m
 have oldFrame:=C163Low4Middle.frame base hc hp hd O hO s record hf
 rw [eq_plain base hc hp hd O hO s record hf] at oldFrame
 have finalEq:run loop m s=run (C163NarrowAcc.build8 ga pad bank L.core.cin src++specialChecked.out++
  C163SourceAdd.unbuild ga pad bank L.core.cin src) record s:=cacheEq.trans (middleReplace.trans plainEq)
 exact transport (SquareFrame L.core.out base
   (((if base g then C163Low4Facts.Klow-C163Fold.payload L base else C163Fold.payload L base)+
    (SquareReduction.p-1-O))%SquareReduction.p)) s _ _ finalEq oldFrame


end ECDSAAdd.Entrant.ReorderedCFixed

end

-- Verified component ReorderedRecordPadding
section
open ECDSAAdd ECDSAAdd.Arithmetic ECDSAAdd.Entrant
namespace ECDSAAdd.Entrant.ReorderedRecordPadding
set_option autoImplicit false


def program(n:Nat)(wire:Wire):Program:=List.replicate n (.measureX wire [] [])

theorem measure_zero(wire:Wire)(s:State)(record:Bool)(hz:s.basis wire=false):
 measureAndCorrect wire [] [] record s=s:=by
 have update:writeBit s.basis wire false=s.basis:=by
  funext q
  by_cases hq:q=wire
  · subst q
    simp [writeBit,hz]
  · simp [writeBit,Function.update_of_ne hq]
 simp [measureAndCorrect,correct,hz,update]

theorem run_zero(n:Nat)(wire:Wire)(s:State)(m:List Bool)(hz:s.basis wire=false):
 run (program n wire) m s=s:=by
 induction n generalizing m with
 | zero=>rfl
 | succ n ih=>
  simp only [program,List.replicate_succ,run]
  rw [measure_zero wire s (m.headD false) hz]
  exact ih m.tail

theorem counts(n:Nat)(wire:Wire):toffoliCount (program n wire)=0 ∧
 measurementCount (program n wire)=n ∧ Challenge.gateSlots (program n wire)=n:=by
 induction n with
 | zero=>simp [program,toffoliCount,measurementCount,Challenge.gateSlots]
 | succ n ih=>
  simp only [program,List.replicate_succ,toffoliCount,measurementCount,Challenge.gateSlots,
   List.map_cons,List.sum_cons,Challenge.instructionSlots,List.length_nil] at ih ⊢
  omega


end ECDSAAdd.Entrant.ReorderedRecordPadding

end

-- Verified component ReorderedKnownC
section
open ECDSAAdd ECDSAAdd.Entrant
namespace ECDSAAdd.Entrant.ReorderedKnownC
open Arithmetic Arithmetic.CuccaroStreamedSquareWideLayout InverseCarryDevelop ThirdSavedCarryDevelop
 ManyACarryDevelop C163Low4Middle KnownSparseFold ZeroReadDevelop
set_option autoImplicit false

set_option maxHeartbeats 50000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
attribute [local irreducible] ECDSAAdd.run ECDSAAdd.wires specialChecked bankChecked

abbrev hosts:=ReorderedCFixed.hosts

theorem guard:∀u∈KnownCMidStaged.known0,u∉hosts ∧ u∉ga ∧ (u∈bank ∨ u=L.core.cin):=by decide +kernel















































def loop:Program:=ReorderedCBuild.build 99 ga pad bank L.core.cin src hosts++KnownCMidStaged.body++
 ReorderedCUnbuild.unbuild 99 ga pad bank L.core.cin src hosts

































def rawBody:Program:=C163Low4Body.bodyProgram L loop



















def body:Program:=rawBody++ReorderedRecordPadding.program 4 L.core.cin















end ECDSAAdd.Entrant.ReorderedKnownC

end

-- Verified component ReorderedPhysical
section
open ECDSAAdd ECDSAAdd.Arithmetic ECDSAAdd.Entrant
namespace ECDSAAdd.Entrant.ReorderedPhysical
open InverseCarryDevelop ThirdSavedCarryDevelop ManyACarryDevelop
set_option autoImplicit false

set_option maxHeartbeats 50000000
set_option maxRecDepth 100000

theorem cached(k:Nat)(xs ys cs hs:List Wire)(cin:Wire)
 (hx:k+6≤xs.length)(hy:k+6≤ys.length)(hc:k+4≤cs.length)
 (hn:(cin::(xs++ys++cs)).Nodup)(fresh:∀h∈hs,h∉cs):
 GatePhysical (ReorderedGenericCache.cachedAdd k xs ys cs hs cin) ∧
 GatePhysical (ReorderedGenericCache.consumedAdd k xs ys cs hs cin):=by
 have whole:GatePhysical (mappedAdd (mappedRead xs false) ys cs cin):=by
  rw [MixedLiteralAdderDevelop.read_add_eq]
  exact addInPlace_physical xs ys cs cin hn
 have high:=whole
 rw [mappedAdd_split (4+k) xs ys cs cin (by omega) (by omega) (by omega),gatePhysical_append] at high
 have low:=whole
 rw [mappedAdd_split 4 xs ys cs cin (by omega) (by omega) (by omega),gatePhysical_append] at low
 have fr:∀h∈hs,h∉(cs.drop 4).take k:=by
  intro h hh bad
  exact fresh h hh (List.mem_of_mem_drop (List.mem_of_mem_take bad))
 have cp:GatePhysical (copyMany ((cs.drop 4).take k) hs):=
  fun i hi=>valid_to_physical i (copyMany_physical _ _ fr i hi)
 have mv:GatePhysical (moveMany ((cs.drop 4).take k) hs):=
  fun i hi=>valid_to_physical i (moveMany_physical _ _ fr i hi)
 simp only [ReorderedGenericCache.cachedAdd,ReorderedGenericCache.consumedAdd,gatePhysical_append]
 exact ⟨⟨⟨high.1,cp⟩,high.2⟩,⟨⟨low.1,mv⟩,high.2⟩⟩

theorem op(acc Z bank:List Wire)(cin:Wire)(w:Nat)(neg:Bool)(f:MeasuredSquareFold)
 (hf:ReorderedAcc.Fits acc Z bank cin w f):GatePhysical (Acc.op acc Z bank cin w neg f):=by
 have nd:=ReorderedAcc.fits_nodup acc Z bank cin w f hf
 cases neg
 · simpa only [Acc.op,Bool.false_eq_true,if_false] using addInPlace_physical _ _ _ _ nd
 · simpa only [Acc.op,if_true] using subInPlace_physical _ _ _ _ nd

theorem padding(n:Nat)(wire:Wire):GatePhysical (ReorderedRecordPadding.program n wire):=by
 intro i hi
 have eq:i=Instr.measureX wire [] []:=(List.mem_replicate.mp hi).2
 subst i
 simp [RecordedQuantum.PhysicalInstr]



end ECDSAAdd.Entrant.ReorderedPhysical

end

-- Verified component ReorderedCPhysical
section
open ECDSAAdd ECDSAAdd.Entrant
namespace ECDSAAdd.Entrant.ReorderedCPhysical
open Arithmetic Arithmetic.CuccaroStreamedSquareWideLayout InverseCarryDevelop ThirdSavedCarryDevelop
 ManyACarryDevelop C163Low4Middle
set_option autoImplicit false

set_option maxHeartbeats 100000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false
attribute [local irreducible] ECDSAAdd.wires specialChecked bankChecked
-- assemble.py: dropped ECDSAAdd.Entrant.ReorderedCPhysical.hosts
end ECDSAAdd.Entrant.ReorderedCPhysical

end

-- Verified component ReorderedCCounts
section
open ECDSAAdd ECDSAAdd.Entrant
namespace ECDSAAdd.Entrant.ReorderedCCounts
open Arithmetic Arithmetic.CuccaroStreamedSquareWideLayout InverseCarryDevelop ThirdSavedCarryDevelop
 ManyACarryDevelop C163Low4Middle ControlLoan1589BFFold
set_option autoImplicit false

set_option maxHeartbeats 50000000
set_option maxRecDepth 100000
attribute [local irreducible] ECDSAAdd.toffoliCount ECDSAAdd.measurementCount
abbrev hosts:=ReorderedCFixed.hosts

theorem cache_counts:
 toffoliCount (ReorderedGenericCache.cachedAdd 99 src ((ga.take 140).drop 10) (bank.take 129) hosts L.core.cin)=129 ∧
 measurementCount (ReorderedGenericCache.cachedAdd 99 src ((ga.take 140).drop 10) (bank.take 129) hosts L.core.cin)=129 ∧
 toffoliCount (ReorderedGenericCache.consumedAdd 99 src ((ga.take 140).drop 10) (bank.take 129) hosts L.core.cin)=30 ∧
 measurementCount (ReorderedGenericCache.consumedAdd 99 src ((ga.take 140).drop 10) (bank.take 129) hosts L.core.cin)=129:=by
 have old:=addInPlace_counts src ((ga.take 140).drop 10) (bank.take 129) L.core.cin (by decide) (by decide)
 rw [←MixedLiteralAdderDevelop.read_add_eq] at old
 have bal:=ReorderedGenericCache.count_balance 99 src ((ga.take 140).drop 10) (bank.take 129) hosts L.core.cin
  (by decide) (by decide) (by decide)
 change toffoliCount (mappedAdd (mappedRead src false) ((ga.take 140).drop 10) (bank.take 129) L.core.cin)=129 ∧
  measurementCount (mappedAdd (mappedRead src false) ((ga.take 140).drop 10) (bank.take 129) L.core.cin)=129 at old
 omega

theorem pieces:
 toffoliCount (ReorderedCBuild.build 99 ga pad bank L.core.cin src hosts)=392 ∧
 measurementCount (ReorderedCBuild.build 99 ga pad bank L.core.cin src hosts)=392 ∧
 toffoliCount (ReorderedCUnbuild.unbuild 99 ga pad bank L.core.cin src hosts)=137 ∧
 measurementCount (ReorderedCUnbuild.unbuild 99 ga pad bank L.core.cin src hosts)=392:=by
 have f6:=Acc.fits_prefix ga pad bank L.core.cin 163 140 (Acc.earlyTerm src true 6)
  (by decide) (fits _ (C163NarrowAcc.terms_mem src).2.2.1) (by decide)
 have f32:=Acc.fits_prefix ga pad bank L.core.cin 163 163 (Acc.earlyTerm src false 32)
  (by decide) (fits _ (C163NarrowAcc.terms_mem src).2.2.2) (by decide)
 have seed:=Acc.seed_counts ga pad bank L.core.cin 163 (Acc.earlyTerm src false 4)
  lengths.1 (fits _ (C163NarrowAcc.terms_mem src).1).toFitsLen
 have sub:=Acc.op_counts (ga.take 140) pad bank L.core.cin 140 true (Acc.earlyTerm src true 6) (by decide) f6.toFitsLen
 have top:=Acc.op_counts (ga.take 163) pad bank L.core.cin 163 false (Acc.earlyTerm src false 32) (by decide) f32.toFitsLen
 have preInv:=CodexNarrowTailResource.accSub_counts 108 (ga.take 163) pad bank L.core.cin 163 (Acc.earlyTerm src false 32)
  (by decide) f32.toFitsLen (by decide)
 have tail:=ReorderedKnownTail.counts src pad ((ga.take 140).drop 6) (bank.take 133) L.core.cin
  (by decide) (by decide) (by decide) (by decide)
 have notC:=notRegister_counts ((ga.take 140).drop 10)
 have cache:=cache_counts
 change toffoliCount (ReorderedCTail.tail ga pad bank L.core.cin src)=0 ∧
  measurementCount (ReorderedCTail.tail ga pad bank L.core.cin src)=133 at tail
 change toffoliCount (Acc.op (ga.take 140) pad bank L.core.cin 140 true (Acc.earlyTerm src true 6))=133 ∧
  measurementCount (Acc.op (ga.take 140) pad bank L.core.cin 140 true (Acc.earlyTerm src true 6))=133 at sub
 change toffoliCount (Acc.op (ga.take 163) pad bank L.core.cin 163 false (Acc.earlyTerm src false 32))=130 ∧
  measurementCount (Acc.op (ga.take 163) pad bank L.core.cin 163 false (Acc.earlyTerm src false 32))=130 at top
 change toffoliCount (CodexKnownOnesTail.accSub 108 (ga.take 163) pad bank L.core.cin 163 (Acc.earlyTerm src false 32))=107 ∧
  measurementCount (CodexKnownOnesTail.accSub 108 (ga.take 163) pad bank L.core.cin 163 (Acc.earlyTerm src false 32))=130 at preInv
 simp only [ReorderedCBuild.build,ReorderedCHead.head,C163Carry.buildPost,
  ReorderedCUnbuild.unbuild,ReorderedCUnbuild.after,ReorderedConsumedSub.consumed,C163Carry.unbuildPre,
  toffoliCount_append,measurementCount_append]
 omega

theorem body_counts:toffoliCount ReorderedKnownC.body≤2121 ∧ measurementCount ReorderedKnownC.body=2390:=by
 have specialT:=special_cert.toffoli [q,r] middle specialChecked.out
 have specialM:=special_cert.measurements [q,r] middle specialChecked.out
 have bankT:=bank_cert.toffoli hs specialChecked.out bankChecked.out
 have bankM:=bank_cert.measurements hs specialChecked.out bankChecked.out
 have certified:=KnownSparseFold.Cert.counts _ _ _ _ _ KnownCMidStaged.cert
 change toffoliCount KnownCMidStaged.body+8=toffoliCount bankChecked.out ∧
  measurementCount KnownCMidStaged.body=measurementCount bankChecked.out at certified
 have mid:=middle_counts
 have pre:=mixFoldsQ_countsTq L hw false [.inl (negRot L)] (OwnDiagAll12Square.bodyC_static L hw).1
 change toffoliCount (mixFoldsQTq L false [.inl (negRot L)])=766 ∧
  measurementCount (mixFoldsQTq L false [.inl (negRot L)])=767 at pre
 have parts:=pieces
 have padding:=ReorderedRecordPadding.counts 4 L.core.cin
 simp only [ReorderedKnownC.body,ReorderedKnownC.rawBody,C163Low4Body.bodyProgram,
  ReorderedKnownC.loop,ReorderedKnownC.hosts,toffoliCount_append,measurementCount_append]
 simp only [hosts] at parts
 omega



end ECDSAAdd.Entrant.ReorderedCCounts

end

-- Verified component ReorderedCStructural
section
open ECDSAAdd ECDSAAdd.Entrant
namespace ECDSAAdd.Entrant.ReorderedCStructural
open Arithmetic Arithmetic.CuccaroStreamedSquareWideLayout C163Low4Ghost C163Low4Structural
set_option autoImplicit false

set_option maxHeartbeats 50000000
set_option maxRecDepth 100000

theorem build_eq(L:CuccaroStreamedSquareWideLayout)(k:Nat)(Z bank src hs:List Wire)(cin:Wire):
 ReorderedCBuild.build k (ghostAcc L) Z bank cin src hs=
 ReorderedCBuild.build k (C163Fold.acc L) Z bank cin src hs:=by
 simp only [ReorderedCBuild.build,ReorderedCHead.head,C163Carry.buildPost,Acc.seedOp,Acc.op]
 rw [ty L src false 4 (by decide),ty_take L src true 140 6 (by decide),
  ghostAcc_take_drop L 140 10 (by decide),ty_take L src false 163 32 (by decide)]
 rfl

theorem unbuild_eq(L:CuccaroStreamedSquareWideLayout)(k:Nat)(Z bank src hs:List Wire)(cin:Wire):
 ReorderedCUnbuild.unbuild k (ghostAcc L) Z bank cin src hs=
 ReorderedCUnbuild.unbuild k (C163Fold.acc L) Z bank cin src hs:=by
 simp only [ReorderedCUnbuild.unbuild,ReorderedCUnbuild.after,C163Carry.unbuildPre,
  CodexKnownOnesTail.accSub,ReorderedCTail.tail,Acc.seedOp]
 rw [ty_take L src false 163 32 (by decide),ghostAcc_take_drop L 140 10 (by decide),
  ghostAcc_take_drop L 140 6 (by decide),ty L src false 4 (by decide)]
 rfl



end ECDSAAdd.Entrant.ReorderedCStructural

end

-- Verified component ReorderedSupport
section
open ECDSAAdd ECDSAAdd.Arithmetic ECDSAAdd.Entrant
namespace ECDSAAdd.Entrant.ReorderedSupport
open InverseCarryDevelop ThirdSavedCarryDevelop ManyACarryDevelop
set_option autoImplicit false

set_option maxHeartbeats 50000000
set_option maxRecDepth 100000
set_option linter.unusedVariables false
attribute [local irreducible] ECDSAAdd.wires

theorem cached(k:Nat)(xs ys cs hs:List Wire)(cin:Wire)
 (hx:k+6≤xs.length)(hy:k+6≤ys.length)(hc:k+4≤cs.length)
 (hxy:xs.length=ys.length)(hcs:cs.length+1=ys.length):
 wires (ReorderedGenericCache.cachedAdd k xs ys cs hs cin)⊆
  (cin::(xs++ys++cs)).toFinset∪hs.toFinset ∧
 wires (ReorderedGenericCache.consumedAdd k xs ys cs hs cin)⊆
  (cin::(xs++ys++cs)).toFinset∪hs.toFinset:=by
 let S:=(cin::(xs++ys++cs)).toFinset
 have full:wires (mappedAdd (mappedRead xs false) ys cs cin)=S:=by
  rw [MixedLiteralAdderDevelop.read_add_eq,addInPlace_wires xs ys cs cin hxy hcs]
 have split:=mappedAdd_split (4+k) xs ys cs cin (by omega) (by omega) (by omega)
 have split4:=mappedAdd_split 4 xs ys cs cin (by omega) (by omega) (by omega)
 have pre:wires (carryPrefix (4+k) xs ys cs cin)⊆S:=by
  intro q hq
  rw [←full,split,wires_append]
  exact Finset.mem_union_left _ hq
 have post:wires (mappedSuffix (4+k) xs ys cs cin)⊆S:=by
  intro q hq
  rw [←full,split,wires_append]
  exact Finset.mem_union_right _ hq
 have pre4:wires (carryPrefix 4 xs ys cs cin)⊆S:=by
  intro q hq
  rw [←full,split4,wires_append]
  exact Finset.mem_union_left _ hq
 have carries:((cs.drop 4).take k).toFinset⊆S:=by
  intro q hq
  have h:=List.mem_of_mem_drop (List.mem_of_mem_take (List.mem_toFinset.mp hq))
  simp only [S,List.mem_toFinset,List.mem_cons,List.mem_append]
  exact Or.inr (Or.inr h)
 have cp: wires (copyMany ((cs.drop 4).take k) hs)⊆S∪hs.toFinset:=
  (copyMany_support _ _).trans (Finset.union_subset_union carries (Finset.Subset.refl _))
 have mv: wires (moveMany ((cs.drop 4).take k) hs)⊆S∪hs.toFinset:=
  (moveMany_support _ _).trans (Finset.union_subset_union carries (Finset.Subset.refl _))
 have left:S⊆S∪hs.toFinset:=Finset.subset_union_left
 simp only [ReorderedGenericCache.cachedAdd,ReorderedGenericCache.consumedAdd,wires_append]
 exact ⟨Finset.union_subset (Finset.union_subset (pre.trans left) cp) (post.trans left),
  Finset.union_subset (Finset.union_subset (pre4.trans left) mv) (post.trans left)⟩

theorem consumed(k:Nat)(xs ys cs hs:List Wire)(cin:Wire)
 (hx:k+6≤xs.length)(hy:k+6≤ys.length)(hc:k+4≤cs.length)
 (hxy:xs.length=ys.length)(hcs:cs.length+1=ys.length):
 wires (ReorderedConsumedSub.consumed k xs ys cs hs cin)⊆
  (cin::(xs++ys++cs)).toFinset∪hs.toFinset:=by
 have core:=(cached k xs ys cs hs cin hx hy hc hxy hcs).2
 have notSub:wires (notRegister ys)⊆(cin::(xs++ys++cs)).toFinset∪hs.toFinset:=by
  rw [notRegister_wires]
  intro q hq
  apply Finset.mem_union_left
  simp only [List.mem_toFinset,List.mem_cons,List.mem_append] at hq ⊢
  exact Or.inr (Or.inl (Or.inr hq))
 simp only [ReorderedConsumedSub.consumed,wires_append]
 exact Finset.union_subset (Finset.union_subset notSub core) notSub



end ECDSAAdd.Entrant.ReorderedSupport

end

-- Verified component ReorderedCFineList
section
open ECDSAAdd ECDSAAdd.Entrant
namespace ECDSAAdd.Entrant.ReorderedCFine
open Arithmetic Arithmetic.CuccaroStreamedSquareWideLayout InverseCarryDevelop ThirdSavedCarryDevelop
 ManyACarryDevelop C163Low4Middle OwnDiagAll12Square
set_option autoImplicit false

set_option maxHeartbeats 100000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false
attribute [local irreducible] ECDSAAdd.wires specialChecked bankChecked List.toFinset






































































end ECDSAAdd.Entrant.ReorderedCFine

end

-- Verified component ReorderedSlots
section
open ECDSAAdd ECDSAAdd.Arithmetic ECDSAAdd.Entrant
namespace ECDSAAdd.Entrant.ReorderedSlots
open InverseCarryDevelop ThirdSavedCarryDevelop ManyACarryDevelop
set_option autoImplicit false

set_option maxHeartbeats 50000000
set_option maxRecDepth 100000
attribute [local irreducible] Challenge.gateSlots

theorem cache(k:Nat)(xs ys cs hs:List Wire)(cin:Wire)
 (hx:k+6≤xs.length)(hy:k+6≤ys.length)(hc:k+4≤cs.length)(len:hs.length=k):
 Challenge.gateSlots (ReorderedGenericCache.cachedAdd k xs ys cs hs cin)=
  Challenge.gateSlots (mappedAdd (mappedRead xs false) ys cs cin)+k ∧
 Challenge.gateSlots (ReorderedGenericCache.consumedAdd k xs ys cs hs cin)+4*k=
  Challenge.gateSlots (mappedAdd (mappedRead xs false) ys cs cin):=by
 have split:=mappedAdd_split (4+k) xs ys cs cin (by omega) (by omega) (by omega)
 have pn:=carryPrefix_slots (4+k) xs ys cs cin (by omega) (by omega) (by omega)
 have p4:=carryPrefix_slots 4 xs ys cs cin (by omega) (by omega) (by omega)
 have cp:=copyMany_slots ((cs.drop 4).take k) hs
 have mv:=(moveMany_counts ((cs.drop 4).take k) hs).2.2
 have banklen:((cs.drop 4).take k).length=k:=by simp only [List.length_take,List.length_drop];omega
 rw [banklen,len,Nat.min_self] at cp mv
 simp only [ReorderedGenericCache.cachedAdd,ReorderedGenericCache.consumedAdd,split,
  Challenge.gateSlots_append,pn,p4,cp,mv]
 constructor <;> omega


end ECDSAAdd.Entrant.ReorderedSlots

end

-- Verified component ReorderedCSlots
section
open ECDSAAdd ECDSAAdd.Entrant
namespace ECDSAAdd.Entrant.ReorderedCSlots
open Arithmetic Arithmetic.CuccaroStreamedSquareWideLayout InverseCarryDevelop ThirdSavedCarryDevelop
 ManyACarryDevelop C163Low4Middle OwnDiagAll12Square
set_option autoImplicit false

set_option maxHeartbeats 50000000
set_option maxRecDepth 100000
attribute [local irreducible] Challenge.gateSlots
abbrev hosts:=ReorderedCFixed.hosts

theorem pieces:
 Challenge.gateSlots (ReorderedCBuild.build 99 ga pad bank L.core.cin src hosts)≤10000 ∧
 Challenge.gateSlots (ReorderedCUnbuild.unbuild 99 ga pad bank L.core.cin src hosts)≤10000:=by
 have seed:Challenge.gateSlots (Acc.seedOp ga pad 163 (Acc.earlyTerm src false 4))≤200:=by
  rw [Acc.seedOp,Baselines.copyRegister_gateSlots]
  decide +kernel
 have sub:=Acc.op_gateSlots (ga.take 140) pad bank L.core.cin 140 true (Acc.earlyTerm src true 6)
 change Challenge.gateSlots (Acc.op (ga.take 140) pad bank L.core.cin 140 true (Acc.earlyTerm src true 6))≤1876 at sub
 have top:=Acc.op_gateSlots (ga.take 163) pad bank L.core.cin 163 false (Acc.earlyTerm src false 32)
 change Challenge.gateSlots (Acc.op (ga.take 163) pad bank L.core.cin 163 false (Acc.earlyTerm src false 32))≤1834 at top
 have old:=Baselines.addInPlace_gateSlots_le src ((ga.take 140).drop 10) (bank.take 129) L.core.cin
 rw [←MixedLiteralAdderDevelop.read_add_eq] at old
 change Challenge.gateSlots (mappedAdd (mappedRead src false) ((ga.take 140).drop 10) (bank.take 129) L.core.cin)≤1560 at old
 have cache:=ReorderedSlots.cache 99 src ((ga.take 140).drop 10) (bank.take 129) hosts L.core.cin
  (by decide) (by decide) (by decide) ReorderedCFixed.host_geometry.2.1
 have cacheBound:Challenge.gateSlots (ReorderedGenericCache.cachedAdd 99 src ((ga.take 140).drop 10) (bank.take 129) hosts L.core.cin)≤1919:=by omega
 have consumeBound:Challenge.gateSlots (ReorderedConsumedSub.consumed 99 src ((ga.take 140).drop 10) (bank.take 129) hosts L.core.cin)≤2080:=by
  have n:=Baselines.notRegister_gateSlots ((ga.take 140).drop 10)
  change Challenge.gateSlots (notRegister ((ga.take 140).drop 10))=130 at n
  simp only [ReorderedConsumedSub.consumed,Challenge.gateSlots_append]
  omega
 have f32:=Acc.fits_prefix ga pad bank L.core.cin 163 163 (Acc.earlyTerm src false 32)
  (by decide) (fits _ (C163NarrowAcc.terms_mem src).2.2.2) (by decide)
 have preInv:=CodexNarrowTailResource.accSub_slots 108 (ga.take 163) pad bank L.core.cin 163 (Acc.earlyTerm src false 32)
  (by decide) f32.toFitsLen (by decide)
 have topInv:=Acc.op_gateSlots (ga.take 163) pad bank L.core.cin 163 true (Acc.earlyTerm src false 32)
 change Challenge.gateSlots (Acc.op (ga.take 163) pad bank L.core.cin 163 true (Acc.earlyTerm src false 32))≤1834 at topInv
 have tail:=Win977Develop.known_slots (mappedRead (src++pad.take 4) false) (ReorderedKnownTail.desired src)
  ((ga.take 140).drop 6) (bank.take 133) L.core.cin
 change Challenge.gateSlots (ReorderedCTail.tail ga pad bank L.core.cin src)≤1876 at tail
 simp only [ReorderedCBuild.build,ReorderedCHead.head,C163Carry.buildPost,
  ReorderedCUnbuild.unbuild,ReorderedCUnbuild.after,C163Carry.unbuildPre,Challenge.gateSlots_append]
 constructor <;> omega

theorem body_slots:Challenge.gateSlots ReorderedKnownC.body≤112000:=by
 have special:=special_cert.slots [q,r] middle specialChecked.out
 have bank:=bank_cert.slots hs specialChecked.out bankChecked.out
 have known:=KRegs.slots_sublist (KnownSparseFold.Cert.sublist _ _ _ _ _ KnownCMidStaged.cert)
 have middle:=middle_slots
 have pre:=measuredFoldQ_gateSlotsTq L hw (negRot L)
 have preBound:Challenge.gateSlots (mixFoldsQTq L false [.inl (negRot L)])≤36000:=by
  rw [prefix_eq L]
  exact pre
 have bounds:=pieces
 have padding:=(ReorderedRecordPadding.counts 4 L.core.cin).2.2
 simp only [hosts] at bounds
 simp only [ReorderedKnownC.body,ReorderedKnownC.rawBody,C163Low4Body.bodyProgram,ReorderedKnownC.loop,
  ReorderedKnownC.hosts,Challenge.gateSlots_append]
 omega


end ECDSAAdd.Entrant.ReorderedCSlots

end

-- Verified component ReorderedCBalance
section
open ECDSAAdd ECDSAAdd.Entrant
namespace ECDSAAdd.Entrant.ReorderedCBalance
open Arithmetic InverseCarryDevelop ThirdSavedCarryDevelop C163Low4Middle
set_option autoImplicit false

set_option maxHeartbeats 50000000
set_option maxRecDepth 100000
attribute [local irreducible] ECDSAAdd.toffoliCount ECDSAAdd.measurementCount
abbrev p:=C163Low4Middle.p

theorem old_pieces:
 toffoliCount (C163Carry.buildMany 96 ga pad bank L.core.cin src hs q r p)=393 ∧
 measurementCount (C163Carry.buildMany 96 ga pad bank L.core.cin src hs q r p)=394 ∧
 toffoliCount (C163Carry.unbuildMany 96 ga pad bank L.core.cin src hs q r p)=138 ∧
 measurementCount (C163Carry.unbuildMany 96 ga pad bank L.core.cin src hs q r p)=394:=by
 have len:=lengths
 have fit:=fits
 have b:=C163KnownTail.build8_counts ga pad bank L.core.cin src len.1 (by decide)
  (fun f h=>(fit f h).toFitsLen)
 rw [C163KnownTail.build8_eq] at b
 have u:=C163SourceAdd.unbuild_resources ga pad bank L.core.cin src len.1 len.2.2.2
  (fun f h=>(fit f h).toFitsLen)
 have bc:=C163Carry.buildCached_counts ga pad bank L.core.cin src q len.1 len.2.2.2 (by decide) (by decide)
 have bd:=C163Carry.buildDual_counts ga pad bank L.core.cin src q r len.1 len.2.2.2 (by decide) (by decide)
 have bt:=C163Carry.buildTriple_counts ga pad bank L.core.cin src q r p len.1 len.2.2.2 (by decide) (by decide)
 have bm:=C163Carry.buildMany_counts 96 ga pad bank L.core.cin src hs q r p len.1 len.2.2.2
  (by decide) (by decide) (by decide) (by decide)
 have uc:=C163Carry.unbuildConsumed_counts ga pad bank L.core.cin src q len.1 len.2.2.2 (by decide)
 have ud:=C163Carry.unbuildDual_counts ga pad bank L.core.cin src q r len.1 len.2.2.2 (by decide)
 have ut:=C163Carry.unbuildTriple_counts ga pad bank L.core.cin src q r p len.1 len.2.2.2 (by decide)
 have um:=C163Carry.unbuildMany_counts 96 ga pad bank L.core.cin src hs q r p len.1 len.2.2.2
  (by decide) (by decide) (by decide)
 omega

theorem balance:toffoliCount ReorderedKnownC.body+10=toffoliCount C163Low4Middle.body ∧
 measurementCount ReorderedKnownC.body=measurementCount C163Low4Middle.body:=by
 have old:=old_pieces
 simp only [p] at old
 have new:=ReorderedCCounts.pieces
 have mid:=KnownSparseFold.Cert.counts _ _ _ _ _ KnownCMidStaged.cert
 change toffoliCount KnownCMidStaged.body+8=toffoliCount bankChecked.out ∧
  measurementCount KnownCMidStaged.body=measurementCount bankChecked.out at mid
 have pad:=ReorderedRecordPadding.counts 4 L.core.cin
 simp only [ReorderedCCounts.hosts] at new
 simp only [ReorderedKnownC.body,ReorderedKnownC.rawBody,ReorderedKnownC.loop,ReorderedKnownC.hosts,
  C163Low4Middle.body,C163Low4Body.bodyProgram,C163Low4Middle.loop,toffoliCount_append,measurementCount_append]
 omega


end ECDSAAdd.Entrant.ReorderedCBalance

end

-- Verified component ReorderedAPre
section
open ECDSAAdd ECDSAAdd.Entrant
namespace ECDSAAdd.Entrant.ReorderedAPre
open Arithmetic
set_option autoImplicit false

set_option maxRecDepth 100000
set_option maxHeartbeats 50000000
set_option linter.unusedSimpArgs false

theorem sub_value(H:Nat)(hH:H<2^128):
 ReorderedAcc.valueMod (16*H) H 138 6 true=(2^138-48*H)%2^138:=by
 simp only [ReorderedAcc.valueMod,if_true]
 norm_num at hH ⊢
 omega

theorem add_value(H:Nat)(hH:H<2^128):
 ReorderedAcc.valueMod ((2^138-48*H)%2^138) H 138 10 false=976*H:=by
 by_cases hz:H=0
 · subst H
   norm_num [ReorderedAcc.valueMod]
 have ht:2^138-48*H<2^138:=by omega
 rw [Nat.mod_eq_of_lt ht]
 simp only [ReorderedAcc.valueMod,Bool.false_eq_true,if_false]
 norm_num at hH ⊢
 omega

def pre(acc Z bank:List Wire)(cin:Wire)(src:List Wire):Program:=
 Acc.seedOp acc Z 161 (Acc.earlyTerm src false 4)++
 Acc.op (acc.take 138) Z bank cin 138 true (Acc.earlyTerm src true 6)++
 Acc.op (acc.take 138) Z bank cin 138 false (Acc.earlyTerm src false 10)

theorem pre_triple(acc Z bank:List Wire)(cin:Wire)(src:List Wire)
 (hacc:acc.length=161)(hsrc:src.length≤128)
 (hf:∀f∈earlyHTerms src,Acc.Fits acc Z bank cin 161 f)
 (base:BasisState)(hz:∀q∈Z,base q=false)(hb:∀q∈bank,base q=false)(hi:base cin=false):
 Triple (SquareFrame acc base 0) (pre acc Z bank cin src)
  (SquareFrame acc base (976*regValue src base)):=by
 have tm:=A161NarrowAcc.terms_mem src
 have hf4:=hf _ tm.1
 have hf6:=hf _ tm.2.2.1
 have hf10:=hf _ tm.2.1
 let H:=regValue src base
 have hH:H<2^128:=lt_of_lt_of_le (regValue_lt src base) (Nat.pow_le_pow_right (by norm_num) hsrc)
 have seed:=Acc.seed_triple acc Z bank cin 161 (Acc.earlyTerm src false 4) hacc hf4 base hz
  0 (16*H) (Or.inl (by simp [Acc.earlyTerm,H,Nat.mul_comm]))
 have sub:=ReorderedAcc.op_mod_prefix_triple acc Z bank cin 161 138 (Acc.earlyTerm src true 6)
  hacc (by decide) hf6 (by simp only [Acc.earlyTerm];omega) (by norm_num [Acc.earlyTerm]) base hz hb hi true (16*H)
  (by norm_num at hH ⊢;omega)
 change Triple _ _ (SquareFrame acc base (ReorderedAcc.valueMod (16*H) H 138 6 true)) at sub
 rw [sub_value H hH] at sub
 have add:=ReorderedAcc.op_mod_prefix_triple acc Z bank cin 161 138 (Acc.earlyTerm src false 10)
  hacc (by decide) hf10 (by simp only [Acc.earlyTerm];omega) (by norm_num [Acc.earlyTerm]) base hz hb hi false ((2^138-48*H)%2^138)
  (Nat.mod_lt _ (by positivity))
 change Triple _ _ (SquareFrame acc base (ReorderedAcc.valueMod ((2^138-48*H)%2^138) H 138 10 false)) at add
 rw [add_value H hH] at add
 exact (seed.seq sub).seq add

end ECDSAAdd.Entrant.ReorderedAPre

end

-- Verified component ReorderedAHead
section
open ECDSAAdd ECDSAAdd.Entrant
namespace ECDSAAdd.Entrant.ReorderedAHead
open Arithmetic ReorderedAPre
set_option autoImplicit false

set_option maxRecDepth 100000
set_option maxHeartbeats 50000000
set_option linter.unusedSimpArgs false
def head(acc Z bank:List Wire)(cin:Wire)(src:List Wire):Program:=
 Acc.seedOp acc Z 161 (Acc.earlyTerm src false 4)++
 Acc.op (acc.take 138) Z bank cin 138 true (Acc.earlyTerm src true 6)

theorem head_triple(acc Z bank:List Wire)(cin:Wire)(src:List Wire)
 (hacc:acc.length=161)(hsrc:src.length≤128)
 (hf:∀f∈earlyHTerms src,Acc.Fits acc Z bank cin 161 f)
 (base:BasisState)(hz:∀q∈Z,base q=false)(hb:∀q∈bank,base q=false)(hi:base cin=false):
 Triple (SquareFrame acc base 0) (head acc Z bank cin src)
  (SquareFrame acc base ((2^138-48*regValue src base)%2^138)):=by
 have tm:=A161NarrowAcc.terms_mem src
 have hf4:=hf _ tm.1
 have hf6:=hf _ tm.2.2.1
 have hf10:=hf _ tm.2.1
 let H:=regValue src base
 have hH:H<2^128:=lt_of_lt_of_le (regValue_lt src base) (Nat.pow_le_pow_right (by norm_num) hsrc)
 have seed:=Acc.seed_triple acc Z bank cin 161 (Acc.earlyTerm src false 4) hacc hf4 base hz
  0 (16*H) (Or.inl (by simp [Acc.earlyTerm,H,Nat.mul_comm]))
 have sub:=ReorderedAcc.op_mod_prefix_triple acc Z bank cin 161 138 (Acc.earlyTerm src true 6)
  hacc (by decide) hf6 (by simp only [Acc.earlyTerm];omega) (by norm_num [Acc.earlyTerm]) base hz hb hi true (16*H)
  (by norm_num at hH ⊢;omega)
 change Triple _ _ (SquareFrame acc base (ReorderedAcc.valueMod (16*H) H 138 6 true)) at sub
 rw [sub_value H hH] at sub
 exact seed.seq sub

end ECDSAAdd.Entrant.ReorderedAHead

end

-- Verified component ReorderedAClear
section
open ECDSAAdd ECDSAAdd.Entrant
namespace ECDSAAdd.Entrant.ReorderedAClear
open Arithmetic
set_option autoImplicit false

set_option maxRecDepth 100000
set_option maxHeartbeats 50000000
set_option linter.unusedSimpArgs false

theorem sub_value(H:Nat)(hH:H<2^128):
 ReorderedAcc.valueMod (976*H) H 138 10 true=(2^138-48*H)%2^138:=by
 simp only [ReorderedAcc.valueMod,if_true]
 norm_num at hH ⊢
 omega

theorem add_value(H:Nat)(hH:H<2^128):
 ReorderedAcc.valueMod ((2^138-48*H)%2^138) H 138 6 false=16*H:=by
 by_cases hz:H=0
 · subst H
   norm_num [ReorderedAcc.valueMod]
 have ht:2^138-48*H<2^138:=by omega
 rw [Nat.mod_eq_of_lt ht]
 simp only [ReorderedAcc.valueMod,Bool.false_eq_true,if_false]
 norm_num at hH ⊢
 omega
































end ECDSAAdd.Entrant.ReorderedAClear

end

-- Verified component ReorderedATail
section
open ECDSAAdd ECDSAAdd.Entrant
set_option autoImplicit false

set_option maxHeartbeats 10000000
set_option maxRecDepth 30000
set_option linter.unusedSimpArgs false
namespace ECDSAAdd.Entrant.ReorderedATail
open ReorderedKnownTail
open Arithmetic

def tail (acc Z bank : List Wire) (cin : Wire) (src : List Wire) : Program :=
  program src Z ((acc.take 138).drop 6) (bank.take 131) cin

theorem tail_triple (acc Z bank : List Wire) (cin : Wire) (src : List Wire)
    (hacc : acc.length=161) (hsrc : src.length=128)
    (hf : Acc.Fits acc Z bank cin 161 (Acc.earlyTerm src true 6))
    (base : BasisState) (hz : ∀q∈Z,base q=false) (hb : ∀q∈bank,base q=false)
    (hi : base cin=false) :
    Triple (SquareFrame acc base ((2^138-48*regValue src base)%2^138)) (tail acc Z bank cin src)
      (SquareFrame acc base (16*regValue src base)) := by
  let f:=Acc.earlyTerm src true 6
  let H:=regValue src base
  have hH : H<2^128 := by have h:=regValue_lt src base;rw [hsrc] at h;exact h
  have old:=ReorderedAcc.op_mod_prefix_triple acc Z bank cin 161 138 f hacc (by decide) hf
    (by simp only [f,Acc.earlyTerm];omega) (by norm_num [f,Acc.earlyTerm]) base hz hb hi false ((2^138-48*H)%2^138)
    (Nat.mod_lt _ (by positivity))
  change Triple _ _ (SquareFrame acc base (ReorderedAcc.valueMod ((2^138-48*H)%2^138) H 138 6 false)) at old
  rw [ReorderedAClear.add_value H hH] at old
  have fit:=Acc.fits_prefix acc Z bank cin 161 138 f (by decide) hf (by simp [f,Acc.earlyTerm,hsrc])
  have len : (acc.take 138).length=138 := by simp [hacc]
  have rawEq : Acc.op (acc.take 138) Z bank cin 138 false f=
      addInPlace (src++Z.take 4) ((acc.take 138).drop 6) (bank.take 131) cin := by
    simp [Acc.op,Acc.tx,Acc.ty,Acc.tc,f,Acc.earlyTerm,hsrc]
  intro s m hs
  have away (q : Wire) (hq : q∈src++Z++bank ∨ q=cin) : q∉acc := by
    intro bad
    have h:=List.nodup_iff_count.mp hf.nd q
    have a:=List.count_pos_iff.mpr bad
    rcases hq with hq|rfl
    · have b:=List.count_pos_iff.mpr hq
      simp only [List.count_cons,List.count_append,Acc.earlyTerm] at h b
      split at h <;> omega
    · simp only [List.count_cons,List.count_append,beq_self_eq_true,if_true,Acc.earlyTerm] at h
      omega
  have same (q : Wire) (hq : q∈src++Z++bank ∨ q=cin) : s.basis q=base q := hs.2 q (away q hq)
  have pref:=regValue_take_drop_of_lt acc 138 ((2^138-48*H)%2^138) s.basis (by omega) hs.1 (Nat.mod_lt _ (by positivity))
  have sy : regValue ((acc.take 138).drop 6) s.basis=((2^138-48*H)%2^138)/64 := by
    rw [CuccaroStreamedSquareWideLayout.regValue_drop_div _ _ (by rw [len];decide),pref.1]
    rfl
  have sh : regValue src s.basis=H := regValue_congr src _ base (fun q hq=>same q (Or.inl (by simp [hq])))
  have sz (q : Wire) (hq : q∈Z) : s.basis q=false :=
    (same q (Or.inl (by simp [hq]))).trans (hz q hq)
  have sb (q : Wire) (hq : q∈bank.take 131) : s.basis q=false :=
    (same q (Or.inl (by simp [List.mem_of_mem_take hq]))).trans (hb q (List.mem_of_mem_take hq))
  have si : s.basis cin=false := (same cin (Or.inr rfl)).trans hi
  have nd:=Acc.fits_nodup (acc.take 138) Z bank cin 138 f fit
  have nd' : (cin::((src++Z.take 4)++(acc.take 138).drop 6++bank.take 131)).Nodup := by
    simpa [Acc.tx,Acc.ty,Acc.tc,f,Acc.earlyTerm,hsrc] using nd
  have zl : 4≤Z.length := by
    have h:=fit.zpad
    simpa [f,Acc.earlyTerm,hsrc] using h
  have bl : (bank.take 131).length=131 := by
    have h:=fit.bankLen
    simp only [f,Acc.earlyTerm] at h
    simp only [List.length_take]
    omega
  have e:=run_eq_add src Z ((acc.take 138).drop 6) (bank.take 131) cin (by omega) zl
    (by simp [len,hsrc]) (by simp [bl,len]) nd' s m sz sb si H (by simpa only [hsrc] using hH) sh (by simpa only [hsrc] using sy)
  change run (tail acc Z bank cin src) m s=_ at e
  rw [e,←rawEq]
  exact old s m hs

end ECDSAAdd.Entrant.ReorderedATail

end

-- Verified component ReorderedAPlain
section
open ECDSAAdd ECDSAAdd.Entrant
namespace ECDSAAdd.Entrant.ReorderedAPlain
open Arithmetic
set_option autoImplicit false

set_option maxHeartbeats 10000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

def build (acc Z bank:List Wire)(cin:Wire)(src:List Wire):Program:=
 ReorderedAPre.pre acc Z bank cin src++A161Carry.buildPost acc Z bank cin src

def unbuild (acc Z bank:List Wire)(cin:Wire)(src:List Wire):Program:=
 A161Carry.unbuildPre acc Z bank cin src++
 Acc.op (acc.take 138) Z bank cin 138 true (Acc.earlyTerm src false 10)++
 ReorderedATail.tail acc Z bank cin src++Acc.seedOp acc Z 161 (Acc.earlyTerm src false 4)

theorem build_triple(acc Z bank:List Wire)(cin:Wire)(src:List Wire)
 (hacc:acc.length=161)(hsrc:src.length=128)
 (hf:∀f∈earlyHTerms src,Acc.Fits acc Z bank cin 161 f)
 (base:BasisState)(hz:∀q∈Z,base q=false)(hb:∀q∈bank,base q=false)(hi:base cin=false):
 Triple (SquareFrame acc base 0) (build acc Z bank cin src)
  (SquareFrame acc base (4294968272*regValue src base)):=by
 let H:=regValue src base
 have hH:H<2^128:=by simpa only [H,hsrc] using regValue_lt src base
 have hf32:=hf _ (A161NarrowAcc.terms_mem src).2.2.2
 have pre:=ReorderedAPre.pre_triple acc Z bank cin src hacc (by omega) hf base hz hb hi
 have top : Triple (SquareFrame acc base (976*H))
     (Acc.op (acc.take 161) Z bank cin 161 false (Acc.earlyTerm src false 32))
     (SquareFrame acc base (4294968272*H)) := by
   have h := Acc.op_prefix_triple acc Z bank cin 161 161 (Acc.earlyTerm src false 32) hacc
     (by norm_num [Acc.earlyTerm]) hf32 (by simp only [Acc.earlyTerm]; omega) base hz hb hi false (976*H)
     (by norm_num at hH ⊢;omega) (by norm_num [Acc.earlyTerm] at hH ⊢;dsimp [H] at *;omega)
   have value : Acc.step base false (976*H) (Acc.earlyTerm src false 32)=4294968272*H := by
     norm_num [Acc.step,Acc.earlyTerm]
     dsimp [H]
     omega
   rw [value] at h
   exact h
 exact pre.seq top

theorem unbuild_triple(acc Z bank:List Wire)(cin:Wire)(src:List Wire)
 (hacc:acc.length=161)(hsrc:src.length=128)
 (hf:∀f∈earlyHTerms src,Acc.Fits acc Z bank cin 161 f)
 (base:BasisState)(hz:∀q∈Z,base q=false)(hb:∀q∈bank,base q=false)(hi:base cin=false):
 Triple (SquareFrame acc base (4294968272*regValue src base)) (unbuild acc Z bank cin src)
  (SquareFrame acc base 0):=by
 let H:=regValue src base
 have hH:H<2^128:=by simpa only [H,hsrc] using regValue_lt src base
 have tm:=A161NarrowAcc.terms_mem src
 have top:=A161Carry.unbuildPre_triple acc Z bank cin src hacc hsrc hf base hz hb hi
 have sub:=ReorderedAcc.op_mod_prefix_triple acc Z bank cin 161 138 (Acc.earlyTerm src false 10)
  hacc (by decide) (hf _ tm.2.1) (by simp only [Acc.earlyTerm];omega) (by norm_num [Acc.earlyTerm]) base hz hb hi true (976*H)
  (by norm_num at hH ⊢;omega)
 change Triple _ _ (SquareFrame acc base (ReorderedAcc.valueMod (976*H) H 138 10 true)) at sub
 rw [ReorderedAClear.sub_value H hH] at sub
 have tail:=ReorderedATail.tail_triple acc Z bank cin src hacc hsrc (hf _ tm.2.2.1) base hz hb hi
 have seed:=Acc.seed_triple acc Z bank cin 161 (Acc.earlyTerm src false 4) hacc (hf _ tm.1) base hz
  (16*H) 0 (Or.inr (by simp [Acc.earlyTerm,H,Nat.mul_comm]))
 exact ((top.seq sub).seq tail).seq seed



end ECDSAAdd.Entrant.ReorderedAPlain

end

-- Verified component ReorderedABuild
section
open ECDSAAdd ECDSAAdd.Entrant
namespace ECDSAAdd.Entrant.ReorderedABuild
open Arithmetic InverseCarryDevelop ThirdSavedCarryDevelop ManyACarryDevelop
set_option autoImplicit false

set_option maxHeartbeats 10000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

def build (k:Nat)(acc Z bank:List Wire)(cin:Wire)(src hs:List Wire):Program:=
 ReorderedAHead.head acc Z bank cin src++
 ReorderedGenericCache.cachedAdd k src ((acc.take 138).drop 10) (bank.take 127) hs cin++
 A161Carry.buildPost acc Z bank cin src

theorem plain_split(acc Z bank:List Wire)(cin:Wire)(src:List Wire)(hsrc:src.length=128):
 ReorderedAPlain.build acc Z bank cin src=
 ReorderedAHead.head acc Z bank cin src++
 mappedAdd (mappedRead src false) ((acc.take 138).drop 10) (bank.take 127) cin++
 A161Carry.buildPost acc Z bank cin src:=by
 simp [ReorderedAPlain.build,ReorderedAPre.pre,ReorderedAHead.head,Acc.op,
  Acc.tx,Acc.ty,Acc.tc,Acc.earlyTerm,hsrc,MixedLiteralAdderDevelop.read_add_eq,List.append_assoc]

theorem build_frame (k:Nat)(acc Z bank:List Wire)(cin:Wire)(src hs:List Wire)
 (hacc:acc.length=161)(hsrc:src.length=128)
 (hf:∀f∈earlyHTerms src,Acc.Fits acc Z bank cin 161 f)
 (s:State)(m:List Bool)(hz:∀q∈Z,s.basis q=false)(hb:∀q∈bank,s.basis q=false)
 (hi:s.basis cin=false)(ha:regValue acc s.basis=0)
 (hk:k≤122)(ndhs:hs.Nodup)(fresh:∀h∈hs,h∉bank)
 (off:∀h∈hs,h∉wires (ReorderedAPlain.build acc Z bank cin src))
 (zero:∀h∈hs,s.basis h=false):
 run (build k acc Z bank cin src hs) m s=
 scatterState hs (ReorderedCacheBits.values 4 k (regValue src s.basis) (976*regValue src s.basis/1024))
  (run (ReorderedAPlain.build acc Z bank cin src) m s):=by
 let H:=regValue src s.basis
 let head:=ReorderedAHead.head acc Z bank cin src
 let t:=run head (m.take (measurementCount head)) s
 have hH:H<2^128:=by simpa only [H,hsrc] using regValue_lt src s.basis
 have hf10:=hf _ (A161NarrowAcc.terms_mem src).2.1
 have preFrame:=ReorderedAHead.head_triple acc Z bank cin src hacc (by omega) hf s.basis hz hb hi s
  (m.take (measurementCount head)) ⟨ha,fun _ _=>rfl⟩
 have away(q:Wire)(hq:q∈src++Z++bank ∨ q=cin):q∉acc:=by
  intro bad
  have h:=List.nodup_iff_count_le_one.mp hf10.nd q
  have a:=List.count_pos_iff.mpr bad
  rcases hq with hq|rfl
  · have b:=List.count_pos_iff.mpr hq
    simp only [List.count_cons,List.count_append,Acc.earlyTerm] at h b
    split at h <;> omega
  · simp only [List.count_cons,List.count_append,beq_self_eq_true,if_true,Acc.earlyTerm] at h
    omega
 have same(q:Wire)(hq:q∈src++Z++bank ∨ q=cin):t.basis q=s.basis q:=preFrame.2.2 q (away q hq)
 have fit:=ReorderedAcc.fits_prefix acc Z bank cin 161 138 (Acc.earlyTerm src false 10)
  (by decide) hf10 (by simp [Acc.earlyTerm,hsrc]) (by norm_num [Acc.earlyTerm])
 have nd:(cin::(src++(acc.take 138).drop 10++bank.take 127)).Nodup:=by
  simpa [Acc.tx,Acc.ty,Acc.tc,Acc.earlyTerm,hsrc] using
   ReorderedAcc.fits_nodup (acc.take 138) Z bank cin 138 (Acc.earlyTerm src false 10) fit
 have len:(acc.take 138).length=138:=by simp [hacc]
 have bl:(bank.take 127).length=127:=by
  have h:=fit.bankLen
  simp only [Acc.earlyTerm] at h
  simp only [List.length_take]
  omega
 have pref:=regValue_take_drop_of_lt acc 138 ((2^138-48*H)%2^138) t.basis
  (by omega) preFrame.2.1 (Nat.mod_lt _ (by positivity))
 have sy:regValue ((acc.take 138).drop 10) t.basis=((2^138-48*H)%2^138)/1024:=by
  rw [CuccaroStreamedSquareWideLayout.regValue_drop_div _ _ (by rw [len];decide),pref.1]
  rfl
 have sh:regValue src t.basis=H:=regValue_congr _ _ _ (fun q hq=>same q (Or.inl (by simp [hq])))
 have sb:∀q∈bank.take 127,t.basis q=false:=by
  intro q hq
  exact (same q (Or.inl (by simp [List.mem_of_mem_take hq]))).trans (hb q (List.mem_of_mem_take hq))
 have si:t.basis cin=false:=(same cin (Or.inr rfl)).trans hi
 have vals:=ReorderedCacheBits.forward_values 4 k H (((2^138-48*H)%2^138)/1024) (976*H/1024)
  src ((acc.take 138).drop 10) (bank.take 127) cin t
  (by omega) (by simp only [List.length_drop,len];omega) (by rw [bl];omega)
  nd sb si sh sy (fun j hj=>by
   simpa only [show 128+10=138 by decide] using
    ReorderedCacheArithmetic.high_add_low 128 (4+j+1) H (by omega) hH)
 have frame:=ReorderedGenericCache.cached_context_frame head (A161Carry.buildPost acc Z bank cin src)
  k src ((acc.take 138).drop 10) (bank.take 127) hs cin
  (by omega) (by simp only [List.length_drop,len];omega) (by rw [bl];omega) ndhs
  (fun h hh bad=>fresh h hh (List.mem_of_mem_take bad))
  (by simpa only [head,←plain_split acc Z bank cin src hsrc] using off) s m zero
 have valEq:(((bank.take 127).drop 4).take k).map
  (run (head++carryPrefix (4+k) src ((acc.take 138).drop 10) (bank.take 127) cin)
    (m.take (measurementCount (head++carryPrefix (4+k) src ((acc.take 138).drop 10) (bank.take 127) cin))) s).basis
  =ReorderedCacheBits.values 4 k H (976*H/1024):=by
  simpa only [run_append,measurementCount_append,carryPrefix_measurements,Nat.add_zero,
   List.take_take,Nat.min_self,List.drop_take_self,t] using vals
 rw [valEq] at frame
 simpa only [build,head,←plain_split acc Z bank cin src hsrc,H] using frame

theorem measurement_eq(k:Nat)(acc Z bank:List Wire)(cin:Wire)(src hs:List Wire)
 (hacc:acc.length=161)(hsrc:src.length=128)(hbank:127≤bank.length)(hk:k≤122):
 measurementCount (build k acc Z bank cin src hs)=measurementCount (ReorderedAPlain.build acc Z bank cin src):=by
 have len:(acc.take 138).length=138:=by simp [hacc]
 have bl:(bank.take 127).length=127:=by simp [Nat.min_eq_left hbank]
 have counts:=ReorderedGenericCache.count_balance k src ((acc.take 138).drop 10) (bank.take 127) hs cin
  (by omega) (by simp only [List.length_drop,len];omega) (by rw [bl];omega)
 rw [plain_split acc Z bank cin src hsrc]
 simp only [build,measurementCount_append,counts.2.1]



end ECDSAAdd.Entrant.ReorderedABuild

end

-- Verified component ReorderedAUnbuild
section
open ECDSAAdd ECDSAAdd.Entrant
namespace ECDSAAdd.Entrant.ReorderedAUnbuild
open Arithmetic InverseCarryDevelop ThirdSavedCarryDevelop ManyACarryDevelop
set_option autoImplicit false

set_option maxHeartbeats 10000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

def after(acc Z bank:List Wire)(cin:Wire)(src:List Wire):Program:=
 ReorderedATail.tail acc Z bank cin src++Acc.seedOp acc Z 161 (Acc.earlyTerm src false 4)
def unbuild(k:Nat)(acc Z bank:List Wire)(cin:Wire)(src hs:List Wire):Program:=
 A161Carry.unbuildPre acc Z bank cin src++
 ReorderedConsumedSub.consumed k src ((acc.take 138).drop 10) (bank.take 127) hs cin++
 after acc Z bank cin src

theorem plain_split(acc Z bank:List Wire)(cin:Wire)(src:List Wire)(hsrc:src.length=128):
 ReorderedAPlain.unbuild acc Z bank cin src=
 A161Carry.unbuildPre acc Z bank cin src++
 ReorderedConsumedSub.plain src ((acc.take 138).drop 10) (bank.take 127) cin++
 after acc Z bank cin src:=by
 simp [ReorderedAPlain.unbuild,ReorderedConsumedSub.plain,after,Acc.op,
  Acc.tx,Acc.ty,Acc.tc,Acc.earlyTerm,hsrc,MixedLiteralAdderDevelop.read_add_eq,subInPlace,List.append_assoc]

theorem unbuild_frame(k:Nat)(acc Z bank:List Wire)(cin:Wire)(src hs:List Wire)
 (hacc:acc.length=161)(hsrc:src.length=128)
 (hf:∀f∈earlyHTerms src,Acc.Fits acc Z bank cin 161 f)
 (s:State)(m:List Bool)(hz:∀q∈Z,s.basis q=false)(hb:∀q∈bank,s.basis q=false)
 (hi:s.basis cin=false)(ha:regValue acc s.basis=4294968272*regValue src s.basis)
 (hk:k≤122)(ndhs:hs.Nodup)(lenhs:hs.length=k)
 (fresh:∀h∈hs,h∉cin::(src++acc++Z++bank))
 (off:∀h∈hs,h∉wires (ReorderedAPlain.unbuild acc Z bank cin src))
 (saved:hs.map s.basis=ReorderedCacheBits.values 4 k (regValue src s.basis) (976*regValue src s.basis/1024)):
 run (unbuild k acc Z bank cin src hs) m s=
 scatterState hs (List.replicate hs.length false) (run (ReorderedAPlain.unbuild acc Z bank cin src) m s):=by
 let H:=regValue src s.basis
 let pre:=A161Carry.unbuildPre acc Z bank cin src
 let t:=run pre (m.take (measurementCount pre)) s
 have hH:H<2^128:=by simpa only [H,hsrc] using regValue_lt src s.basis
 have hf10:=hf _ (A161NarrowAcc.terms_mem src).2.1
 have preFrame:=A161Carry.unbuildPre_triple acc Z bank cin src hacc hsrc hf s.basis hz hb hi s
  (m.take (measurementCount pre)) ⟨ha,fun _ _=>rfl⟩
 have away(q:Wire)(hq:q∈src++Z++bank ∨ q=cin):q∉acc:=by
  intro bad
  have h:=List.nodup_iff_count_le_one.mp hf10.nd q
  have a:=List.count_pos_iff.mpr bad
  rcases hq with hq|rfl
  · have b:=List.count_pos_iff.mpr hq
    simp only [List.count_cons,List.count_append,Acc.earlyTerm] at h b
    split at h <;> omega
  · simp only [List.count_cons,List.count_append,beq_self_eq_true,if_true,Acc.earlyTerm] at h
    omega
 have same(q:Wire)(hq:q∈src++Z++bank ∨ q=cin):t.basis q=s.basis q:=preFrame.2.2 q (away q hq)
 have fit:=ReorderedAcc.fits_prefix acc Z bank cin 161 138 (Acc.earlyTerm src false 10)
  (by decide) hf10 (by simp [Acc.earlyTerm,hsrc]) (by norm_num [Acc.earlyTerm])
 have nd:(cin::(src++(acc.take 138).drop 10++bank.take 127)).Nodup:=by
  simpa [Acc.tx,Acc.ty,Acc.tc,Acc.earlyTerm,hsrc] using
   ReorderedAcc.fits_nodup (acc.take 138) Z bank cin 138 (Acc.earlyTerm src false 10) fit
 have alen:(acc.take 138).length=138:=by simp [hacc]
 have bl:(bank.take 127).length=127:=by
  have h:=fit.bankLen
  simp only [Acc.earlyTerm] at h
  simp only [List.length_take]
  omega
 have pref:=regValue_take_drop_of_lt acc 138 (976*H) t.basis
  (by omega) preFrame.2.1 (by norm_num at hH ⊢;omega)
 have sy:regValue ((acc.take 138).drop 10) t.basis=976*H/1024:=by
  rw [CuccaroStreamedSquareWideLayout.regValue_drop_div _ _ (by rw [alen];decide),pref.1]
  rfl
 have sh:regValue src t.basis=H:=regValue_congr _ _ _ (fun q hq=>same q (Or.inl (by simp [hq])))
 have sb:∀q∈bank.take 127,t.basis q=false:=by
  intro q hq
  exact (same q (Or.inl (by simp [List.mem_of_mem_take hq]))).trans (hb q (List.mem_of_mem_take hq))
 have si:t.basis cin=false:=(same cin (Or.inr rfl)).trans hi
 have savedT:hs.map t.basis=ReorderedCacheBits.values 4 k H (976*H/1024):=by
  rw [List.map_congr_left (fun h hh=>preFrame.2.2 h (by
   intro bad
   exact fresh h hh (by simp [bad])))]
  exact saved
 have freshSmall:∀h∈hs,h∉cin::(src++(acc.take 138).drop 10++bank.take 127):=by
  intro h hh bad
  apply fresh h hh
  simp only [List.mem_cons,List.mem_append] at bad ⊢
  rcases bad with a|((a|a)|a)
  · exact Or.inl a
  · exact Or.inr (Or.inl (Or.inl (Or.inl a)))
  · exact Or.inr (Or.inl (Or.inl (Or.inr (List.mem_of_mem_take (List.mem_of_mem_drop a)))))
  · exact Or.inr (Or.inr (List.mem_of_mem_take a))
 have fr:=ReorderedConsumedSub.frame k src ((acc.take 138).drop 10) (bank.take 127) hs cin
  (by omega) (by simp only [List.length_drop,alen];omega) (by rw [bl];omega)
  (by simp [hsrc,alen]) (by simp [bl,alen]) nd ndhs lenhs freshSmall t
  ((m.drop (measurementCount pre)).take (measurementCount
    (ReorderedConsumedSub.plain src ((acc.take 138).drop 10) (bank.take 127) cin)))
  sb si H (976*H/1024) sh sy savedT
 have count:=ReorderedConsumedSub.measurement_eq k src ((acc.take 138).drop 10) (bank.take 127) hs cin
  (by omega) (by simp only [List.length_drop,alen];omega) (by rw [bl];omega)
 have offAfter:∀h∈hs,h∉wires (after acc Z bank cin src):=by
  intro h hh bad
  apply off h hh
  rw [plain_split acc Z bank cin src hsrc,wires_append,wires_append]
  exact Finset.mem_union_right _ bad
 have result:=ReorderedConsumedSub.replace_middle pre (after acc Z bank cin src)
  (ReorderedConsumedSub.plain src ((acc.take 138).drop 10) (bank.take 127) cin)
  (ReorderedConsumedSub.consumed k src ((acc.take 138).drop 10) (bank.take 127) hs cin)
  hs (List.replicate hs.length false) s m count offAfter fr
 simpa only [unbuild,pre,←plain_split acc Z bank cin src hsrc] using result


end ECDSAAdd.Entrant.ReorderedAUnbuild

end

-- Verified component ReorderedALoop
section
open ECDSAAdd ECDSAAdd.Entrant
namespace ECDSAAdd.Entrant.ReorderedALoop
open Arithmetic InverseCarryDevelop ThirdSavedCarryDevelop ManyACarryDevelop
set_option autoImplicit false

set_option maxHeartbeats 10000000
set_option maxRecDepth 100000

theorem loop_eq(k:Nat)(acc Z bank:List Wire)(cin:Wire)(src hs:List Wire)(middle:Program)
 (hacc:acc.length=161)(hsrc:src.length=128)
 (hf:∀f∈earlyHTerms src,Acc.Fits acc Z bank cin 161 f)
 (s:State)(m:List Bool)(hz:∀q∈Z,s.basis q=false)(hb:∀q∈bank,s.basis q=false)
 (hi:s.basis cin=false)(ha:regValue acc s.basis=0)
 (hk:k≤122)(nd:hs.Nodup)(len:hs.length=k)
 (fresh:∀h∈hs,h∉cin::(src++acc++Z++bank))
 (offF:∀h∈hs,h∉wires (ReorderedAPlain.build acc Z bank cin src))
 (offI:∀h∈hs,h∉wires (ReorderedAPlain.unbuild acc Z bank cin src))
 (offM:∀h∈hs,h∉wires middle)(zero:∀h∈hs,s.basis h=false)
 (good:WReady acc Z bank cin src (regValue src s.basis)
   (middleState (ReorderedAPlain.build acc Z bank cin src) middle s m)):
 run (ReorderedABuild.build k acc Z bank cin src hs++middle++ReorderedAUnbuild.unbuild k acc Z bank cin src hs) m s=
 run (ReorderedAPlain.build acc Z bank cin src++middle++ReorderedAPlain.unbuild acc Z bank cin src) m s:=by
 let H:=regValue src s.basis
 let vs:=ReorderedCacheBits.values 4 k H (976*H/1024)
 let u:=middleState (ReorderedAPlain.build acc Z bank cin src) middle s m
 let t:=scatterState hs vs u
 have ready:WReady acc Z bank cin src H t:=WReady_scatter acc Z bank cin src H hs vs u fresh good
 have saved:hs.map t.basis=ReorderedCacheBits.values 4 k (regValue src t.basis) (976*regValue src t.basis/1024):=by
  rw [ready.2.1]
  exact scatter_saved_map hs vs u nd (by simp [vs,ReorderedCacheBits.values,len])
 have av:regValue acc t.basis=4294968272*regValue src t.basis:=by
  rw [ready.2.1]
  exact ready.1
 have forward:=ReorderedABuild.build_frame k acc Z bank cin src hs hacc hsrc hf s
  (m.take (measurementCount (ReorderedAPlain.build acc Z bank cin src))) hz hb hi ha hk nd
  (fun h hh bad=>fresh h hh (by simp [bad])) offF zero
 have inverse:=ReorderedAUnbuild.unbuild_frame k acc Z bank cin src hs hacc hsrc hf t
  (m.drop (measurementCount (ReorderedAPlain.build acc Z bank cin src)+measurementCount middle))
  ready.2.2.1 ready.2.2.2.1 ready.2.2.2.2 av hk nd len fresh offI saved
 have hb127:127≤bank.length:=by
  have h:=(hf _ (A161NarrowAcc.terms_mem src).2.1).bankLen
  norm_num [Acc.earlyTerm] at h
  omega
 have count:=ReorderedABuild.measurement_eq k acc Z bank cin src hs hacc hsrc hb127 hk
 exact cached_pair_many_eq (ReorderedAPlain.build acc Z bank cin src) (ReorderedABuild.build k acc Z bank cin src hs)
  middle (ReorderedAPlain.unbuild acc Z bank cin src) (ReorderedAUnbuild.unbuild k acc Z bank cin src hs)
  hs vs count offF offM offI nd s m zero forward inverse


end ECDSAAdd.Entrant.ReorderedALoop

end

-- Verified component ReorderedAFrame
section
open ECDSAAdd ECDSAAdd.Arithmetic ECDSAAdd.Entrant
namespace ECDSAAdd.Entrant.ReorderedAFrame
open ReorderedFrameUnique
set_option autoImplicit false

theorem a_build_eq(acc Z bank:List Wire)(cin:Wire)(src:List Wire)
 (hacc:acc.length=161)(hsrc:src.length=128)
 (hf:∀f∈earlyHTerms src,Acc.Fits acc Z bank cin 161 f)
 (s:State)(mp mq:List Bool)(hz:∀q∈Z,s.basis q=false)(hb:∀q∈bank,s.basis q=false)
 (hi:s.basis cin=false)(ha:regValue acc s.basis=0):
 run (ReorderedAPlain.build acc Z bank cin src) mp s=run (A161NarrowAcc.build8 acc Z bank cin src) mq s:=by
 exact program_eq acc s.basis 0 (4294968272*regValue src s.basis) _ _
  (ReorderedAPlain.build_triple acc Z bank cin src hacc hsrc hf s.basis hz hb hi)
  (A161NarrowAcc.build8_triple acc Z bank cin src hacc (by omega) hf s.basis hz hb hi)
  s mp mq ⟨ha,fun _ _=>rfl⟩

theorem a_unbuild_eq(acc Z bank:List Wire)(cin:Wire)(src:List Wire)
 (hacc:acc.length=161)(hsrc:src.length=128)
 (hf:∀f∈earlyHTerms src,Acc.Fits acc Z bank cin 161 f)
 (s:State)(mp mq:List Bool)(hz:∀q∈Z,s.basis q=false)(hb:∀q∈bank,s.basis q=false)
 (hi:s.basis cin=false)(ha:regValue acc s.basis=4294968272*regValue src s.basis):
 run (ReorderedAPlain.unbuild acc Z bank cin src) mp s=run (A161SourceAdd.unbuild acc Z bank cin src) mq s:=by
 exact program_eq acc s.basis (4294968272*regValue src s.basis) 0 _ _
  (ReorderedAPlain.unbuild_triple acc Z bank cin src hacc hsrc hf s.basis hz hb hi)
  (A161SourceAdd.unbuild_triple acc Z bank cin src hacc hsrc hf s.basis hz hb hi)
  s mp mq ⟨ha,fun _ _=>rfl⟩



end ECDSAAdd.Entrant.ReorderedAFrame

end

-- Verified component ReorderedARetape
section
open ECDSAAdd ECDSAAdd.Arithmetic ECDSAAdd.Entrant
namespace ECDSAAdd.Entrant.ReorderedARetape
open InverseCarryDevelop ThirdSavedCarryDevelop ManyACarryDevelop ReorderedRetape
set_option autoImplicit false

set_option maxHeartbeats 10000000
set_option maxRecDepth 100000
theorem a_middle_eq(acc Z bank:List Wire)(cin:Wire)(src:List Wire)(middle:Program)
 (hacc:acc.length=161)(hsrc:src.length=128)
 (hf:∀f∈earlyHTerms src,Acc.Fits acc Z bank cin 161 f)
 (s:State)(m:List Bool)(hz:∀q∈Z,s.basis q=false)(hb:∀q∈bank,s.basis q=false)
 (hi:s.basis cin=false)(ha:regValue acc s.basis=0):
 middleState (ReorderedAPlain.build acc Z bank cin src) middle s m=
 middleState (A161NarrowAcc.build8 acc Z bank cin src) middle s
  (tape (measurementCount (A161NarrowAcc.build8 acc Z bank cin src))
    (measurementCount (ReorderedAPlain.build acc Z bank cin src)) m):=by
 unfold middleState
 rw [drop_tape]
 rw [ReorderedAFrame.a_build_eq acc Z bank cin src hacc hsrc hf s _ _ hz hb hi ha]

theorem a_loop_eq(acc Z bank:List Wire)(cin:Wire)(src:List Wire)(middle:Program)
 (hacc:acc.length=161)(hsrc:src.length=128)
 (hf:∀f∈earlyHTerms src,Acc.Fits acc Z bank cin 161 f)
 (s:State)(m:List Bool)(hz:∀q∈Z,s.basis q=false)(hb:∀q∈bank,s.basis q=false)
 (hi:s.basis cin=false)(ha:regValue acc s.basis=0)
 (good:∀record:List Bool,WReady acc Z bank cin src (regValue src s.basis)
   (middleState (A161NarrowAcc.build8 acc Z bank cin src) middle s record)):
 run (ReorderedAPlain.build acc Z bank cin src++middle++ReorderedAPlain.unbuild acc Z bank cin src) m s=
 run (A161NarrowAcc.build8 acc Z bank cin src++middle++A161SourceAdd.unbuild acc Z bank cin src)
  (tape (measurementCount (A161NarrowAcc.build8 acc Z bank cin src))
    (measurementCount (ReorderedAPlain.build acc Z bank cin src)) m) s:=by
 let record:=tape (measurementCount (A161NarrowAcc.build8 acc Z bank cin src))
    (measurementCount (ReorderedAPlain.build acc Z bank cin src)) m
 let u:=middleState (A161NarrowAcc.build8 acc Z bank cin src) middle s record
 have ready:=good record
 have eq:=a_middle_eq acc Z bank cin src middle hacc hsrc hf s m hz hb hi ha
 simp only [run_three]
 change run (ReorderedAPlain.unbuild acc Z bank cin src) _
   (middleState (ReorderedAPlain.build acc Z bank cin src) middle s m)=
  run (A161SourceAdd.unbuild acc Z bank cin src) _ u
 rw [eq]
 apply ReorderedAFrame.a_unbuild_eq acc Z bank cin src hacc hsrc hf u _ _
  ready.2.2.1 ready.2.2.2.1 ready.2.2.2.2
 rw [ready.2.1]
 exact ready.1


end ECDSAAdd.Entrant.ReorderedARetape

end

-- Verified component ReorderedAFixedPrelude
section
open ECDSAAdd ECDSAAdd.Entrant
namespace ECDSAAdd.Entrant.ReorderedAFixed
open Arithmetic Arithmetic.CuccaroStreamedSquareWideLayout ControlLoan1589BFFold
 ThirdSavedCarryDevelop InverseCarryDevelop ManyACarryDevelop A161Low4Ghost
set_option autoImplicit false

set_option maxRecDepth 100000
set_option maxHeartbeats 50000000
attribute [local irreducible] ECDSAAdd.run ECDSAAdd.wires A161Low4FixedFold.checked
abbrev L:=A161Low4FixedFold.L
abbrev g:=A161Low4FixedFold.g
abbrev d:=A161Low4FixedFold.d
abbrev q:=A161Low4FixedFold.q
abbrev r:=A161Low4FixedFold.r
abbrev p:=A161Low4FixedFold.p
abbrev hs:=A161Low4FixedFold.hs100
abbrev acc:=ghostAcc L
abbrev pad:=FullPadDevelop.pad L
abbrev bank:=accBank L
abbrev src:=hiReg L
abbrev hw:=A161Low4FixedFold.hw
abbrev hn:=A161Low4FixedFold.hn
def hosts:List Wire:=q::r::p::hs
def loop:Program:=ReorderedABuild.build 103 acc pad bank L.core.cin src hosts++A161Low4FixedFold.checked.out++
 ReorderedAUnbuild.unbuild 103 acc pad bank L.core.cin src hosts

theorem host_geometry:hosts.Nodup ∧ hosts.length=103 ∧
 (∀h∈hosts,h∉L.core.cin::(src++acc++pad++bank)):=by decide +kernel

theorem good_old(base:BasisState)(hc:L.PairClean base)(O:Nat)(hO:O<SquareReduction.p)
 (s:State)(m:List Bool)(hf:SquareFrame L.core.out base O s.basis):
 WReady acc pad bank L.core.cin src (regValue src s.basis)
  (middleState (A161NarrowAcc.build8 acc pad bank L.core.cin src) (A161Low4Fold.aMiddle L g) s m):=by
 have fitSmall:=A161Low4GenericFold.smallFit L hw hn
 have fitFull:=A161Low4GenericFold.fullFit L hw hn
 have haLen:acc.length=161:=ghostAcc_length L hw
 have hsrc:=hiReg_length L hw
 have clean:=L.squareFrame_clean hn base s.basis O hf hc
 have hzFull:∀u∈accZ L,s.basis u=false:=by
  intro u hu
  rcases accZ_mem L u hu with hu|hu
  · exact (regValue_zero _ _).mp clean.pad u hu
  · exact (regValue_zero _ _).mp clean.work u (List.mem_of_mem_drop hu)
 have hz:∀u∈pad,s.basis u=false:=fun u hu=>hzFull u ((FullPadDevelop.pad_sublist L).subset hu)
 have hb:∀u∈bank,s.basis u=false:=fun u hu=>(regValue_zero _ _).mp clean.pad u (List.mem_of_mem_take hu)
 have ha:regValue acc s.basis=0:=ghostAcc_zero L s.basis clean
 have old:=A161Low4Fold.ghost_middle_good L hw hn g A161Low4FixedFold.ready.1 base hc O hO s m hf
 simp only [A161Fold.wBuild] at old
 rw [←A161Low4Structural.build_eq L] at old
 have eq:=A161Repad.middle_repad acc (accZ L) pad bank L.core.cin src (A161Low4Fold.aMiddle L g)
  haLen hsrc fitFull fitSmall s m hzFull hz hb clean.cin ha
 rw [←eq]
 exact ⟨old.1,old.2.1,(fun u hu=>old.2.2.1 u ((FullPadDevelop.pad_sublist L).subset hu)),old.2.2.2⟩


end ECDSAAdd.Entrant.ReorderedAFixed

end

-- Verified component ReorderedAFixedSupport
section
open ECDSAAdd ECDSAAdd.Entrant
namespace ECDSAAdd.Entrant.ReorderedAFixed
open Arithmetic Arithmetic.CuccaroStreamedSquareWideLayout InverseCarryDevelop ThirdSavedCarryDevelop
 ManyACarryDevelop ReorderedAFixed
set_option autoImplicit false

set_option maxHeartbeats 100000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

theorem lengths:acc.length=161 ∧ pad.length=31 ∧ bank.length=160 ∧ src.length=128:=by decide +kernel
theorem fits:∀f∈earlyHTerms src,Acc.Fits acc pad bank L.core.cin 161 f:=
 A161Low4GenericFold.smallFit L hw hn

theorem off_plain:∀h∈hosts,h∉wires (ReorderedAPlain.build acc pad bank L.core.cin src) ∧
 h∉wires (ReorderedAPlain.unbuild acc pad bank L.core.cin src):=by
 have f6:=ReorderedAcc.fits_prefix acc pad bank L.core.cin 161 138 (Acc.earlyTerm src true 6)
  (by decide) (fits _ (A161NarrowAcc.terms_mem src).2.2.1) (by decide) (by decide)
 have f10:=ReorderedAcc.fits_prefix acc pad bank L.core.cin 161 138 (Acc.earlyTerm src false 10)
  (by decide) (fits _ (A161NarrowAcc.terms_mem src).2.1) (by decide) (by decide)
 have f32:=Acc.fits_prefix acc pad bank L.core.cin 161 161 (Acc.earlyTerm src false 32)
  (by decide) (fits _ (A161NarrowAcc.terms_mem src).2.2.2) (by decide)
 have w6:=ReorderedAcc.op_wires (acc.take 138) pad bank L.core.cin 138 true (Acc.earlyTerm src true 6) (by decide) f6
 have w10(neg:Bool):=ReorderedAcc.op_wires (acc.take 138) pad bank L.core.cin 138 neg (Acc.earlyTerm src false 10) (by decide) f10
 have w32:=Acc.op_wires (acc.take 161) pad bank L.core.cin 161 false (Acc.earlyTerm src false 32) (by decide) f32
 have small6:∀h∈hosts,h∉(L.core.cin::(Acc.tx pad 138 (Acc.earlyTerm src true 6)++
  Acc.ty (acc.take 138) (Acc.earlyTerm src true 6)++Acc.tc bank 138 (Acc.earlyTerm src true 6))).toFinset:=by
  simp only [List.mem_toFinset]
  decide +kernel
 have small10:∀h∈hosts,h∉(L.core.cin::(Acc.tx pad 138 (Acc.earlyTerm src false 10)++
  Acc.ty (acc.take 138) (Acc.earlyTerm src false 10)++Acc.tc bank 138 (Acc.earlyTerm src false 10))).toFinset:=by
  simp only [List.mem_toFinset]
  decide +kernel
 have small32:∀h∈hosts,h∉(L.core.cin::(Acc.tx pad 161 (Acc.earlyTerm src false 32)++
  Acc.ty (acc.take 161) (Acc.earlyTerm src false 32)++Acc.tc bank 161 (Acc.earlyTerm src false 32))).toFinset:=by
  simp only [List.mem_toFinset]
  decide +kernel
 have seed:=Acc.seed_support acc pad bank L.core.cin 161 (Acc.earlyTerm src false 4)
  lengths.1 (fits _ (A161NarrowAcc.terms_mem src).1)
 have tailSupport:=KnownOutputAdder.program_support (mappedRead (src++pad.take 4) false)
  (ReorderedKnownTail.desired src) ((acc.take 138).drop 6) (bank.take 131) L.core.cin
 rw [mappedRead_wires,ReorderedKnownTail.desired_wires] at tailSupport
 have smallTail:∀h∈hosts,h∉((src++pad.take 4)++src.drop 2++(acc.take 138).drop 6++bank.take 131++[L.core.cin]).toFinset:=by
  simp only [List.mem_toFinset]
  decide +kernel
 intro h hh
 have seedOff:h∉wires (Acc.seedOp acc pad 161 (Acc.earlyTerm src false 4)):=by
  intro bad
  exact host_geometry.2.2 h hh (by simpa only [Acc.earlyTerm,List.mem_toFinset] using seed bad)
 have op6Off:h∉wires (Acc.op (acc.take 138) pad bank L.core.cin 138 true (Acc.earlyTerm src true 6)):=by
  rw [w6];exact small6 h hh
 have op10Off(neg:Bool):h∉wires (Acc.op (acc.take 138) pad bank L.core.cin 138 neg (Acc.earlyTerm src false 10)):=by
  rw [w10 neg];exact small10 h hh
 have op32Off:h∉wires (Acc.op (acc.take 161) pad bank L.core.cin 161 false (Acc.earlyTerm src false 32)):=by
  rw [w32];exact small32 h hh
 have tailOff:h∉wires (ReorderedATail.tail acc pad bank L.core.cin src):=by
  exact fun bad=>smallTail h hh (tailSupport bad)
 have oldOff: h∉wires (A161SourceAdd.unbuild acc pad bank L.core.cin src):=
  (A161Carry.wloop_original_off acc pad bank L.core.cin src h lengths.1 lengths.2.2.2 fits
   (host_geometry.2.2 h hh)).2
 have preOff:h∉wires (A161Carry.unbuildPre acc pad bank L.core.cin src):=by
  have pieces:=oldOff
  simp only [A161SourceAdd.unbuild,wires_append,Finset.mem_union,not_or] at pieces
  exact pieces.1.1.1
 constructor
 · simpa only [ReorderedAPlain.build,ReorderedAPre.pre,A161Carry.buildPost,wires_append,
    Finset.mem_union,not_or,and_assoc] using And.intro seedOff (And.intro op6Off (And.intro (op10Off false) op32Off))
 · simpa only [ReorderedAPlain.unbuild,wires_append,Finset.mem_union,not_or,and_assoc] using
    And.intro preOff (And.intro (op10Off true) (And.intro tailOff seedOff))


end ECDSAAdd.Entrant.ReorderedAFixed

end

-- Verified component ReorderedAPlainFrame
section
open ECDSAAdd ECDSAAdd.Entrant
namespace ECDSAAdd.Entrant.ReorderedAFixed
open Arithmetic Arithmetic.CuccaroStreamedSquareWideLayout ControlLoan1589BFFold
 ThirdSavedCarryDevelop InverseCarryDevelop ManyACarryDevelop A161Low4Ghost
set_option autoImplicit false

set_option maxHeartbeats 50000000
set_option maxRecDepth 100000
attribute [local irreducible] ECDSAAdd.run ECDSAAdd.wires

theorem transport(Q:BasisState→Prop)(s a b:State)(e:a=b)(hb:b.phase=s.phase ∧ Q b.basis):
 a.phase=s.phase ∧ Q a.basis:=e.symm ▸ hb

theorem plain_frame(base:BasisState)(hc:L.PairClean base)(O:Nat)(hO:O<SquareReduction.p):
 Triple (SquareFrame L.core.out base O)
  (ReorderedAPlain.build acc pad bank L.core.cin src++A161Low4Fold.aMiddle L g++ReorderedAPlain.unbuild acc pad bank L.core.cin src)
  (SquareFrame L.core.out base
   (((if base g then A161Low4Facts.Klow-4294968272*regValue src base else 4294968272*regValue src base)+
    (SquareReduction.p-1-O))%SquareReduction.p)):=by
 intro s m hf
 have clean:=L.squareFrame_clean hn base s.basis O hf hc
 have hzFull:∀u∈accZ L,s.basis u=false:=by
  intro u hu
  rcases accZ_mem L u hu with hu|hu
  · exact (regValue_zero _ _).mp clean.pad u hu
  · exact (regValue_zero _ _).mp clean.work u (List.mem_of_mem_drop hu)
 have hz:∀u∈pad,s.basis u=false:=fun u hu=>hzFull u ((FullPadDevelop.pad_sublist L).subset hu)
 have hb:∀u∈bank,s.basis u=false:=fun u hu=>(regValue_zero _ _).mp clean.pad u (List.mem_of_mem_take hu)
 have ha:regValue acc s.basis=0:=ghostAcc_zero L s.basis clean
 have ready:=fun record=>good_old base hc O hO s record hf
 have eq:=ReorderedARetape.a_loop_eq acc pad bank L.core.cin src (A161Low4Fold.aMiddle L g)
  lengths.1 lengths.2.2.2 fits s m hz hb clean.cin ha ready
 let record:=ReorderedRetape.tape (measurementCount (A161NarrowAcc.build8 acc pad bank L.core.cin src))
  (measurementCount (ReorderedAPlain.build acc pad bank L.core.cin src)) m
 have fullfit:=A161Low4GenericFold.fullFit L hw hn
 have oldGood:=A161Low4Fold.ghost_middle_good L hw hn g A161Low4FixedFold.ready.1 base hc O hO s record hf
 simp only [A161Fold.wBuild] at oldGood
 rw [←A161Low4Structural.build_eq L] at oldGood
 have repad:=A161Repad.plain_loop_repad acc (accZ L) pad bank L.core.cin src (A161Low4Fold.aMiddle L g)
  lengths.1 lengths.2.2.2 fullfit fits (FullPadDevelop.pad_sublist L).subset s record hzFull hb clean.cin ha
  (regValue src s.basis) (by simpa only [middleState,run_take] using oldGood)
 have assoc:((A161Fold.wBuild L++A161Low4Fold.aMiddle L g)++A161Fold.wUnbuild L)=
  (A161NarrowAcc.build8 acc (accZ L) bank L.core.cin src++A161Low4Fold.aMiddle L g++A161SourceAdd.unbuild acc (accZ L) bank L.core.cin src):=by
  dsimp only [acc,bank,src]
  rw [A161Low4Structural.build_eq,A161Low4Structural.unbuild_eq]
  all_goals rfl
 have finalEq:=eq.trans (repad.symm.trans (congrArg (fun P:Program=>run P record s) assoc.symm))
 have old:=A161Low4Fold.plain_frame L hw hn g A161Low4FixedFold.ready.1 base hc O hO s record hf
 simp only [A161Low4Fold.wBuild,A161Low4Fold.wUnbuild,A161Low4Fold.cFlipK] at old
 dsimp only at finalEq
 exact transport (SquareFrame L.core.out base
   (((if base g then A161Low4Facts.Klow-4294968272*regValue src base else 4294968272*regValue src base)+
    (SquareReduction.p-1-O))%SquareReduction.p)) s _ _ finalEq old


end ECDSAAdd.Entrant.ReorderedAFixed

end

-- Verified component ReorderedAFixedFrame
section
open ECDSAAdd ECDSAAdd.Entrant
namespace ECDSAAdd.Entrant.ReorderedAFixed
open Arithmetic Arithmetic.CuccaroStreamedSquareWideLayout ControlLoan1589BFFold
 ThirdSavedCarryDevelop InverseCarryDevelop ManyACarryDevelop A161Low4Ghost
set_option autoImplicit false

set_option maxHeartbeats 50000000
set_option maxRecDepth 100000
attribute [local irreducible] ECDSAAdd.run ECDSAAdd.wires A161Low4FixedFold.checked

theorem off_middle:∀h∈hosts,h∉wires A161Low4FixedFold.checked.out:=by
 have rd:=A161Low4FixedFold.ready
 rcases rd with ⟨hg,hl,hnd,hfresh,hne,fq,fr,fp,rq,pq,pr,fmid⟩
 have sub:=(A161Low4FixedFold.cert100.support hs (A161Low4Fold.aMiddle L g) A161Low4FixedFold.checked.out).1
 have free:=(A161Low4FixedFold.cert100.support hs (A161Low4Fold.aMiddle L g) A161Low4FixedFold.checked.out).2
 have orig(u:Wire)(hu:u∈[q,r,p]):u∉wires (A161Low4Fold.aMiddle L g):=
  A161Low4GenericFold.free_middle L g u (fmid u hu).1 (fmid u hu).2.1
 change ∀h∈q::r::p::hs,h∉wires A161Low4FixedFold.checked.out
 rw [List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_cons]
 exact ⟨(fun bad=>orig q (by simp) (sub bad)),(fun bad=>orig r (by simp) (sub bad)),
  (fun bad=>orig p (by simp) (sub bad)),free⟩

theorem frame(base:BasisState)(hc:L.PairClean base)(hsum:base q=false)(hV:base r=false)(hP:base p=false)
 (hd:base d=false)(O:Nat)(hO:O<SquareReduction.p):
 Triple (SquareFrame L.core.out base O) loop
  (SquareFrame L.core.out base
   (((if base g then A161Low4Facts.Klow-4294968272*regValue src base else 4294968272*regValue src base)+
    (SquareReduction.p-1-O))%SquareReduction.p)):=by
 intro s m hf
 have clean:=L.squareFrame_clean hn base s.basis O hf hc
 have hzFull:∀u∈accZ L,s.basis u=false:=by
  intro u hu
  rcases accZ_mem L u hu with hu|hu
  · exact (regValue_zero _ _).mp clean.pad u hu
  · exact (regValue_zero _ _).mp clean.work u (List.mem_of_mem_drop hu)
 have hz:∀u∈pad,s.basis u=false:=fun u hu=>hzFull u ((FullPadDevelop.pad_sublist L).subset hu)
 have hb:∀u∈bank,s.basis u=false:=fun u hu=>(regValue_zero _ _).mp clean.pad u (List.mem_of_mem_take hu)
 have ha:regValue acc s.basis=0:=ghostAcc_zero L s.basis clean
 have qz:s.basis q=false:=(hf.2 q (by decide)).trans hsum
 have rz:s.basis r=false:=(hf.2 r (by decide)).trans hV
 have pz:s.basis p=false:=(hf.2 p (by decide)).trans hP
 have zeroU:∀u∈hs,s.basis u=false:=fun u hu=>
  (hf.2 u (A161Low4FixedFold.hostClean base hc hd u hu).1).trans (A161Low4FixedFold.hostClean base hc hd u hu).2
 have zero:∀u∈hosts,s.basis u=false:=by
  change ∀u∈q::r::p::hs,s.basis u=false
  rw [List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_cons]
  exact ⟨qz,rz,pz,zeroU⟩
 have offHs:∀u∈hs,u∉wires (ReorderedAPlain.build acc pad bank L.core.cin src):=by
  intro u hu
  exact (off_plain u (by change u∈q::r::p::hs;simp only [List.mem_cons];exact Or.inr (Or.inr (Or.inr hu)))).1
 have goodOriginal:WReady acc pad bank L.core.cin src (regValue src s.basis)
  (middleState (ReorderedAPlain.build acc pad bank L.core.cin src) (A161Low4Fold.aMiddle L g) s m):=by
  rw [ReorderedARetape.a_middle_eq acc pad bank L.core.cin src (A161Low4Fold.aMiddle L g)
   lengths.1 lengths.2.2.2 fits s m hz hb clean.cin ha]
  exact good_old base hc O hO s _ hf
 have middleEq:=A161Low4FixedFold.cert100.middle_eq hs (A161Low4Fold.aMiddle L g) A161Low4FixedFold.checked.out
  (ReorderedAPlain.build acc pad bank L.core.cin src) s m zeroU offHs
 have good:WReady acc pad bank L.core.cin src (regValue src s.basis)
  (middleState (ReorderedAPlain.build acc pad bank L.core.cin src) A161Low4FixedFold.checked.out s m):=by
  rw [middleEq]
  exact goodOriginal
 have cached:=ReorderedALoop.loop_eq 103 acc pad bank L.core.cin src hosts A161Low4FixedFold.checked.out
  lengths.1 lengths.2.2.2 fits s m hz hb clean.cin ha (by decide) host_geometry.1 host_geometry.2.1 host_geometry.2.2
  (fun u hu=>(off_plain u hu).1) (fun u hu=>(off_plain u hu).2) off_middle zero good
 have middleReplace:=A161Low4FixedFold.cert100.surround_eq hs (A161Low4Fold.aMiddle L g) A161Low4FixedFold.checked.out
  (ReorderedAPlain.build acc pad bank L.core.cin src) (ReorderedAPlain.unbuild acc pad bank L.core.cin src) s m zeroU offHs
 have eq:run loop m s=run (ReorderedAPlain.build acc pad bank L.core.cin src++A161Low4Fold.aMiddle L g++
  ReorderedAPlain.unbuild acc pad bank L.core.cin src) m s:=cached.trans middleReplace
 exact transport _ s _ _ eq (plain_frame base hc O hO s m hf)



end ECDSAAdd.Entrant.ReorderedAFixed

end

-- Verified component ReorderedKnownA
section
open ECDSAAdd ECDSAAdd.Entrant
namespace ECDSAAdd.Entrant.ReorderedKnownA
open Arithmetic Arithmetic.CuccaroStreamedSquareWideLayout ControlLoan1589BFFold InverseCarryDevelop ThirdSavedCarryDevelop
 ManyACarryDevelop ReorderedAFixed KnownSparseFold ZeroReadDevelop A161Low4Ghost
set_option autoImplicit false

set_option maxHeartbeats 50000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
attribute [local irreducible] ECDSAAdd.run ECDSAAdd.wires A161Low4FixedFold.checked

abbrev hosts:=ReorderedAFixed.hosts

theorem guard:∀u∈KnownAMidStaged.known0,u∉hosts ∧ u∉acc ∧ (u∈bank ∨ u=L.core.cin):=by decide +kernel

































theorem context_eq(A B N C:Program)(s:State)(m:List Bool)
 (hm:measurementCount N=measurementCount B)
 (he:run N (m.drop (measurementCount A)) (run A m s)=run B (m.drop (measurementCount A)) (run A m s)):
 run (A++N++C) m s=run (A++B++C) m s:=by
 simp only [run_cat,measurementCount_append,hm,he]

def loop:Program:=ReorderedABuild.build 103 acc pad bank L.core.cin src hosts++KnownAMidStaged.body++
 ReorderedAUnbuild.unbuild 103 acc pad bank L.core.cin src hosts





















def fold:Program:=loop

def rawBody:Program:=measuredFoldQTq L (negP L)++(measuredFoldQTq L (rot128F L)++fold)
















def body:Program:=rawBody++ReorderedRecordPadding.program 4 L.core.cin















end ECDSAAdd.Entrant.ReorderedKnownA

end

-- Verified component ReorderedAPhysical
section
open ECDSAAdd ECDSAAdd.Entrant
namespace ECDSAAdd.Entrant.ReorderedAPhysical
open Arithmetic Arithmetic.CuccaroStreamedSquareWideLayout InverseCarryDevelop ThirdSavedCarryDevelop
 ManyACarryDevelop ReorderedAFixed
set_option autoImplicit false

set_option maxHeartbeats 100000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false
attribute [local irreducible] ECDSAAdd.wires A161Low4FixedFold.checked
-- assemble.py: dropped ECDSAAdd.Entrant.ReorderedAPhysical.hosts
end ECDSAAdd.Entrant.ReorderedAPhysical

end

-- Verified component ReorderedACounts
section
open ECDSAAdd ECDSAAdd.Entrant
namespace ECDSAAdd.Entrant.ReorderedACounts
open Arithmetic Arithmetic.CuccaroStreamedSquareWideLayout InverseCarryDevelop ThirdSavedCarryDevelop
 ManyACarryDevelop ReorderedAFixed ControlLoan1589BFFold
set_option autoImplicit false

set_option maxHeartbeats 50000000
set_option maxRecDepth 100000
attribute [local irreducible] ECDSAAdd.toffoliCount ECDSAAdd.measurementCount

abbrev hosts:=ReorderedAFixed.hosts

theorem cache_counts:
 toffoliCount (ReorderedGenericCache.cachedAdd 103 src ((acc.take 138).drop 10) (bank.take 127) hosts L.core.cin)=127 ∧
 measurementCount (ReorderedGenericCache.cachedAdd 103 src ((acc.take 138).drop 10) (bank.take 127) hosts L.core.cin)=127 ∧
 toffoliCount (ReorderedGenericCache.consumedAdd 103 src ((acc.take 138).drop 10) (bank.take 127) hosts L.core.cin)=24 ∧
 measurementCount (ReorderedGenericCache.consumedAdd 103 src ((acc.take 138).drop 10) (bank.take 127) hosts L.core.cin)=127:=by
 have old:=addInPlace_counts src ((acc.take 138).drop 10) (bank.take 127) L.core.cin (by decide) (by decide)
 rw [←MixedLiteralAdderDevelop.read_add_eq] at old
 have bal:=ReorderedGenericCache.count_balance 103 src ((acc.take 138).drop 10) (bank.take 127) hosts L.core.cin
  (by decide) (by decide) (by decide)
 change toffoliCount (mappedAdd (mappedRead src false) ((acc.take 138).drop 10) (bank.take 127) L.core.cin)=127 ∧
  measurementCount (mappedAdd (mappedRead src false) ((acc.take 138).drop 10) (bank.take 127) L.core.cin)=127 at old
 omega

theorem pieces:
 toffoliCount (ReorderedABuild.build 103 acc pad bank L.core.cin src hosts)=386 ∧
 measurementCount (ReorderedABuild.build 103 acc pad bank L.core.cin src hosts)=386 ∧
 toffoliCount (ReorderedAUnbuild.unbuild 103 acc pad bank L.core.cin src hosts)=129 ∧
 measurementCount (ReorderedAUnbuild.unbuild 103 acc pad bank L.core.cin src hosts)=386:=by
 have f6:=Acc.fits_prefix acc pad bank L.core.cin 161 138 (Acc.earlyTerm src true 6)
  (by decide) (fits _ (A161NarrowAcc.terms_mem src).2.2.1) (by decide)
 have f32:=Acc.fits_prefix acc pad bank L.core.cin 161 161 (Acc.earlyTerm src false 32)
  (by decide) (fits _ (A161NarrowAcc.terms_mem src).2.2.2) (by decide)
 have seed:=Acc.seed_counts acc pad bank L.core.cin 161 (Acc.earlyTerm src false 4)
  lengths.1 (fits _ (A161NarrowAcc.terms_mem src).1).toFitsLen
 have sub:=Acc.op_counts (acc.take 138) pad bank L.core.cin 138 true (Acc.earlyTerm src true 6) (by decide) f6.toFitsLen
 have top:=Acc.op_counts (acc.take 161) pad bank L.core.cin 161 false (Acc.earlyTerm src false 32) (by decide) f32.toFitsLen
 have preInv:=CodexNarrowTailResource.accSub_counts 106 (acc.take 161) pad bank L.core.cin 161 (Acc.earlyTerm src false 32)
  (by decide) f32.toFitsLen (by decide)
 have tail:=ReorderedKnownTail.counts src pad ((acc.take 138).drop 6) (bank.take 131) L.core.cin
  (by decide) (by decide) (by decide) (by decide)
 have notC:=notRegister_counts ((acc.take 138).drop 10)
 have cache:=cache_counts
 change toffoliCount (ReorderedATail.tail acc pad bank L.core.cin src)=0 ∧
  measurementCount (ReorderedATail.tail acc pad bank L.core.cin src)=131 at tail
 change toffoliCount (Acc.op (acc.take 138) pad bank L.core.cin 138 true (Acc.earlyTerm src true 6))=131 ∧
  measurementCount (Acc.op (acc.take 138) pad bank L.core.cin 138 true (Acc.earlyTerm src true 6))=131 at sub
 change toffoliCount (Acc.op (acc.take 161) pad bank L.core.cin 161 false (Acc.earlyTerm src false 32))=128 ∧
  measurementCount (Acc.op (acc.take 161) pad bank L.core.cin 161 false (Acc.earlyTerm src false 32))=128 at top
 change toffoliCount (CodexKnownOnesTail.accSub 106 (acc.take 161) pad bank L.core.cin 161 (Acc.earlyTerm src false 32))=105 ∧
  measurementCount (CodexKnownOnesTail.accSub 106 (acc.take 161) pad bank L.core.cin 161 (Acc.earlyTerm src false 32))=128 at preInv
 simp only [ReorderedABuild.build,ReorderedAHead.head,A161Carry.buildPost,
  ReorderedAUnbuild.unbuild,ReorderedAUnbuild.after,ReorderedConsumedSub.consumed,A161Carry.unbuildPre,
  toffoliCount_append,measurementCount_append]
 omega


end ECDSAAdd.Entrant.ReorderedACounts

end

-- Verified component ReorderedAStructural
section
open ECDSAAdd ECDSAAdd.Entrant
namespace ECDSAAdd.Entrant.ReorderedAStructural
open Arithmetic Arithmetic.CuccaroStreamedSquareWideLayout A161Low4Ghost A161Low4Structural
set_option autoImplicit false

set_option maxHeartbeats 50000000
set_option maxRecDepth 100000

theorem build_eq(L:CuccaroStreamedSquareWideLayout)(k:Nat)(Z bank src hs:List Wire)(cin:Wire):
 ReorderedABuild.build k (ghostAcc L) Z bank cin src hs=
 ReorderedABuild.build k (A161Fold.accReg L) Z bank cin src hs:=by
 simp only [ReorderedABuild.build,ReorderedAHead.head,A161Carry.buildPost,Acc.seedOp,Acc.op]
 rw [ty L src false 4 (by decide),ty_take L src true 138 6 (by decide),
  ghostAcc_take_drop L 138 10 (by decide),ty_take L src false 161 32 (by decide)]
 rfl

theorem unbuild_eq(L:CuccaroStreamedSquareWideLayout)(k:Nat)(Z bank src hs:List Wire)(cin:Wire):
 ReorderedAUnbuild.unbuild k (ghostAcc L) Z bank cin src hs=
 ReorderedAUnbuild.unbuild k (A161Fold.accReg L) Z bank cin src hs:=by
 simp only [ReorderedAUnbuild.unbuild,ReorderedAUnbuild.after,A161Carry.unbuildPre,
  CodexKnownOnesTail.accSub,ReorderedATail.tail,Acc.seedOp]
 rw [ty_take L src false 161 32 (by decide),ghostAcc_take_drop L 138 10 (by decide),
  ghostAcc_take_drop L 138 6 (by decide),ty L src false 4 (by decide)]
 rfl



end ECDSAAdd.Entrant.ReorderedAStructural

end

-- Verified component ReorderedASlots
section
open ECDSAAdd ECDSAAdd.Entrant
namespace ECDSAAdd.Entrant.ReorderedASlots
open Arithmetic Arithmetic.CuccaroStreamedSquareWideLayout InverseCarryDevelop ThirdSavedCarryDevelop
 ManyACarryDevelop ReorderedAFixed OwnDiagAll12Square
set_option autoImplicit false

set_option maxHeartbeats 50000000
set_option maxRecDepth 100000
attribute [local irreducible] Challenge.gateSlots
abbrev hosts:=ReorderedAFixed.hosts

theorem pieces:
 Challenge.gateSlots (ReorderedABuild.build 103 acc pad bank L.core.cin src hosts)≤10000 ∧
 Challenge.gateSlots (ReorderedAUnbuild.unbuild 103 acc pad bank L.core.cin src hosts)≤10000:=by
 have seed:Challenge.gateSlots (Acc.seedOp acc pad 161 (Acc.earlyTerm src false 4))≤200:=by
  rw [Acc.seedOp,Baselines.copyRegister_gateSlots]
  decide +kernel
 have sub:=Acc.op_gateSlots (acc.take 138) pad bank L.core.cin 138 true (Acc.earlyTerm src true 6)
 change Challenge.gateSlots (Acc.op (acc.take 138) pad bank L.core.cin 138 true (Acc.earlyTerm src true 6))≤1848 at sub
 have top:=Acc.op_gateSlots (acc.take 161) pad bank L.core.cin 161 false (Acc.earlyTerm src false 32)
 change Challenge.gateSlots (Acc.op (acc.take 161) pad bank L.core.cin 161 false (Acc.earlyTerm src false 32))≤1806 at top
 have old:=Baselines.addInPlace_gateSlots_le src ((acc.take 138).drop 10) (bank.take 127) L.core.cin
 rw [←MixedLiteralAdderDevelop.read_add_eq] at old
 change Challenge.gateSlots (mappedAdd (mappedRead src false) ((acc.take 138).drop 10) (bank.take 127) L.core.cin)≤1536 at old
 have cache:=ReorderedSlots.cache 103 src ((acc.take 138).drop 10) (bank.take 127) hosts L.core.cin
  (by decide) (by decide) (by decide) ReorderedAFixed.host_geometry.2.1
 have cacheBound:Challenge.gateSlots (ReorderedGenericCache.cachedAdd 103 src ((acc.take 138).drop 10) (bank.take 127) hosts L.core.cin)≤1919:=by omega
 have consumeBound:Challenge.gateSlots (ReorderedConsumedSub.consumed 103 src ((acc.take 138).drop 10) (bank.take 127) hosts L.core.cin)≤2080:=by
  have n:=Baselines.notRegister_gateSlots ((acc.take 138).drop 10)
  change Challenge.gateSlots (notRegister ((acc.take 138).drop 10))=128 at n
  simp only [ReorderedConsumedSub.consumed,Challenge.gateSlots_append]
  omega
 have f32:=Acc.fits_prefix acc pad bank L.core.cin 161 161 (Acc.earlyTerm src false 32)
  (by decide) (fits _ (A161NarrowAcc.terms_mem src).2.2.2) (by decide)
 have preInv:=CodexNarrowTailResource.accSub_slots 106 (acc.take 161) pad bank L.core.cin 161 (Acc.earlyTerm src false 32)
  (by decide) f32.toFitsLen (by decide)
 have topInv:=Acc.op_gateSlots (acc.take 161) pad bank L.core.cin 161 true (Acc.earlyTerm src false 32)
 change Challenge.gateSlots (Acc.op (acc.take 161) pad bank L.core.cin 161 true (Acc.earlyTerm src false 32))≤1806 at topInv
 have tail:=Win977Develop.known_slots (mappedRead (src++pad.take 4) false) (ReorderedKnownTail.desired src)
  ((acc.take 138).drop 6) (bank.take 131) L.core.cin
 change Challenge.gateSlots (ReorderedATail.tail acc pad bank L.core.cin src)≤1848 at tail
 simp only [ReorderedABuild.build,ReorderedAHead.head,A161Carry.buildPost,
  ReorderedAUnbuild.unbuild,ReorderedAUnbuild.after,A161Carry.unbuildPre,Challenge.gateSlots_append]
 constructor <;> omega

theorem body_slots:Challenge.gateSlots ReorderedKnownA.body≤112000:=by
 have known:Challenge.gateSlots KnownAMidStaged.body≤19000:=by decide +kernel
 have pre1:=measuredFoldQ_gateSlotsTq L hw (negP L)
 have pre2:=measuredFoldQ_gateSlotsTq L hw (rot128F L)
 have bounds:=pieces
 have padding:=(ReorderedRecordPadding.counts 4 L.core.cin).2.2
 simp only [hosts] at bounds
 simp only [ReorderedKnownA.body,ReorderedKnownA.rawBody,ReorderedKnownA.fold,ReorderedKnownA.loop,
  ReorderedKnownA.hosts,Challenge.gateSlots_append]
 omega

end ECDSAAdd.Entrant.ReorderedASlots

end

-- Verified component ReorderedABalance
section
open ECDSAAdd ECDSAAdd.Entrant
namespace ECDSAAdd.Entrant.ReorderedABalance
open Arithmetic InverseCarryDevelop ThirdSavedCarryDevelop ReorderedAFixed
set_option autoImplicit false
set_option linter.unusedSimpArgs false

set_option maxHeartbeats 50000000
set_option maxRecDepth 100000
attribute [local irreducible] ECDSAAdd.toffoliCount ECDSAAdd.measurementCount
abbrev p:=ReorderedAFixed.p

theorem old_pieces:
 toffoliCount (A161Carry.buildMany 100 acc pad bank L.core.cin src hs q r p)=387 ∧
 measurementCount (A161Carry.buildMany 100 acc pad bank L.core.cin src hs q r p)=388 ∧
 toffoliCount (A161Carry.unbuildMany 100 acc pad bank L.core.cin src hs q r p)=130 ∧
 measurementCount (A161Carry.unbuildMany 100 acc pad bank L.core.cin src hs q r p)=388:=by
 have len:=lengths
 have fit:=fits
 have b:=A161KnownTail.build8_counts acc pad bank L.core.cin src len.1 (by decide)
  (fun f h=>(fit f h).toFitsLen)
 rw [A161KnownTail.build8_eq] at b
 have u:=A161SourceAdd.unbuild_resources acc pad bank L.core.cin src len.1 len.2.2.2
  (fun f h=>(fit f h).toFitsLen)
 have bc:=A161Carry.buildCached_counts acc pad bank L.core.cin src q len.1 len.2.2.2 (by decide) (by decide)
 have bd:=A161Carry.buildDual_counts acc pad bank L.core.cin src q r len.1 len.2.2.2 (by decide) (by decide)
 have bt:=A161Carry.buildTriple_counts acc pad bank L.core.cin src q r p len.1 len.2.2.2 (by decide) (by decide)
 have bm:=A161Carry.buildMany_counts 100 acc pad bank L.core.cin src hs q r p len.1 len.2.2.2
  (by decide) (by decide) (by decide) (by decide)
 have uc:=A161Carry.unbuildConsumed_counts acc pad bank L.core.cin src q len.1 len.2.2.2 (by decide)
 have ud:=A161Carry.unbuildDual_counts acc pad bank L.core.cin src q r len.1 len.2.2.2 (by decide)
 have ut:=A161Carry.unbuildTriple_counts acc pad bank L.core.cin src q r p len.1 len.2.2.2 (by decide)
 have um:=A161Carry.unbuildMany_counts 100 acc pad bank L.core.cin src hs q r p len.1 len.2.2.2
  (by decide) (by decide) (by decide)
 omega

theorem balance:toffoliCount ReorderedKnownA.body+10=toffoliCount A161Low4FixedFold.body ∧
 measurementCount ReorderedKnownA.body=measurementCount A161Low4FixedFold.body:=by
 have old:=old_pieces
 simp only [p] at old
 have new:=ReorderedACounts.pieces
 have mid:=KnownSparseFold.Cert.counts _ _ _ _ _ KnownAMidStaged.cert
 change toffoliCount KnownAMidStaged.body+8=toffoliCount A161Low4FixedFold.checked.out ∧
  measurementCount KnownAMidStaged.body=measurementCount A161Low4FixedFold.checked.out at mid
 have pad:=ReorderedRecordPadding.counts 4 L.core.cin
 simp only [ReorderedACounts.hosts] at new
 simp only [ReorderedKnownA.body,ReorderedKnownA.rawBody,ReorderedKnownA.loop,ReorderedKnownA.fold,ReorderedKnownA.hosts,
  A161Low4FixedFold.body,A161Low4FixedFold.fold100,A161Low4GenericFold.loop,toffoliCount_append,measurementCount_append]
 simp only [ReorderedAFixed.L,ReorderedAFixed.g] at *
 rw [←A161Low4Structural.buildMany_eq A161Low4FixedFold.L 100,←A161Low4Structural.unbuildMany_eq A161Low4FixedFold.L 100]
 simp only [ReorderedAFixed.L,ReorderedAFixed.acc,ReorderedAFixed.pad,ReorderedAFixed.bank,ReorderedAFixed.src,ReorderedAFixed.hs,ReorderedAFixed.q,ReorderedAFixed.r,ReorderedAFixed.p] at old new ⊢
 simp only [A161Low4FixedFold.q,A161Low4FixedFold.r,A161Low4FixedFold.p] at old
 omega


end ECDSAAdd.Entrant.ReorderedABalance

end

-- Verified component SignExtendThree
section
open ECDSAAdd ECDSAAdd.Entrant ECDSAAdd.Arithmetic
namespace ECDSAAdd.Entrant.SignExtendThree
set_option autoImplicit false
set_option linter.unnecessarySeqFocus false

set_option maxRecDepth 100000
set_option maxHeartbeats 50000000
set_option linter.unusedSimpArgs false
attribute [local irreducible] ECDSAAdd.run

theorem constant(r:List Wire)(b:Bool):regValue r (fun _=>b)=b.toNat*(2^r.length-1):=by
 induction r with
 | nil=>simp [regValue]
 | cons a r ih=>
  simp only [regValue,List.foldr_cons,List.length_cons,Nat.pow_succ]
  change (if b then 1 else 0)+2*regValue r (fun _=>b)=_
  rw [ih]
  have p:0<2^r.length:=by positivity
  cases b <;> simp only [Bool.toNat_false,Bool.toNat_true,Bool.false_eq_true,if_false,if_true,Nat.zero_mul,Nat.one_mul] <;> omega

theorem extend_frame(xs ys zs:List Wire)(q:Wire)(base:BasisState)(V:Nat)(b:Bool)
 (nd:(xs++ys++zs).Nodup)(l3:ys.length=3)(off:q∉ys)
 (s:State)(m:List Bool)(hV:V<2^xs.length)
 (frame:SquareFrame (xs++ys++zs) base V s.basis)(bit:s.basis q=b):
 (run (signComplement q ys) m s).phase=s.phase ∧
 SquareFrame (xs++ys++zs) base (V+(if b then 7*2^xs.length else 0))
  (run (signComplement q ys) m s).basis:=by
 have ndx:xs.Nodup:=(List.nodup_append'.mp (List.nodup_append'.mp nd).1).1
 have ndy:ys.Nodup:=(List.nodup_append'.mp (List.nodup_append'.mp nd).1).2.1
 have disxy:List.Disjoint xs ys:=(List.nodup_append'.mp (List.nodup_append'.mp nd).1).2.2
 have disyz:List.Disjoint ys zs:=by
  intro u hy hz
  exact List.disjoint_left.mp (List.nodup_append'.mp nd).2.2 (List.mem_append_right _ hy) hz
 have split:regValue (xs++ys++zs) s.basis=regValue xs s.basis+2^xs.length*(regValue ys s.basis+8*regValue zs s.basis):=by
  simp only [regValue_append,List.length_append,Nat.pow_add,l3]
  norm_num
  ring
 have high:regValue ys s.basis+8*regValue zs s.basis=0:=by
  by_contra hn
  have h:1≤regValue ys s.basis+8*regValue zs s.basis:=by omega
  have le:=Nat.mul_le_mul_left (2^xs.length) h
  simp only [Nat.mul_one] at le
  rw [frame.1] at split
  omega
 have hy:∀u∈ys,s.basis u=false:=(regValue_zero _ _).mp (by omega)
 have hz:regValue zs s.basis=0:=by omega
 have low:regValue xs s.basis=V:=by rw [high,Nat.mul_zero,Nat.add_zero,frame.1] at split;exact split.symm
 have out:=narrow_fanout_correct q ys ndy off s m
 rw [out]
 refine ⟨rfl,?_,?_⟩
 · have xeq:regValue xs (fun a=>if a∈ys then s.basis a ^^ s.basis q else s.basis a)=V:=by
    rw [←low]
    apply regValue_congr
    intro u hu
    simp only [if_neg (fun bad=>List.disjoint_left.mp disxy hu bad)]
   have yeq:regValue ys (fun a=>if a∈ys then s.basis a ^^ s.basis q else s.basis a)=b.toNat*7:=by
    have eq:=regValue_congr ys (fun a=>if a∈ys then s.basis a ^^ s.basis q else s.basis a) (fun _=>b)
     (fun a ha=>by simp only [ha,if_true,hy a ha,Bool.false_xor,bit])
    rw [eq,constant,l3]
    norm_num
   have zeq:regValue zs (fun a=>if a∈ys then s.basis a ^^ s.basis q else s.basis a)=0:=by
    rw [←hz]
    apply regValue_congr
    intro u hu
    simp only [if_neg (fun bad=>List.disjoint_left.mp disyz bad hu)]
   simp only [regValue_append,List.length_append,Nat.pow_add,xeq,yeq,zeq,Nat.mul_zero,Nat.add_zero]
   cases b <;> simp <;> omega
 · intro u hu
   have no:u∉ys:=fun h=>hu (List.mem_append_left _ (List.mem_append_right _ h))
   simp only [if_neg no]
   exact frame.2 u hu

end ECDSAAdd.Entrant.SignExtendThree

end

-- Verified component SignAHead
section
open ECDSAAdd ECDSAAdd.Entrant
namespace ECDSAAdd.Entrant.SignAHead
open Arithmetic Arithmetic.CuccaroStreamedSquareWideLayout ReorderedAFixed ManyACarryDevelop InverseCarryDevelop
set_option autoImplicit false

set_option maxRecDepth 100000
set_option maxHeartbeats 50000000
set_option linter.unusedSimpArgs false
attribute [local irreducible] ECDSAAdd.run

def value(H:Nat):Nat:=(2^135-48*H)%2^135

theorem sub_value(H:Nat)(hH:H<2^128):
 ReorderedAcc.valueMod (16*H) H 135 6 true=value H:=by
 simp only [ReorderedAcc.valueMod,if_true,value]
 norm_num at hH ⊢
 omega

def small:Program:=Acc.seedOp acc pad 161 (Acc.earlyTerm src false 4)++
 Acc.op (acc.take 135) pad bank L.core.cin 135 true (Acc.earlyTerm src true 6)

def extension:Program:=signComplement (acc.getD 134 0) ((acc.drop 135).take 3)
def head:Program:=small++extension

theorem small_frame(base:BasisState)(hz:∀q∈pad,base q=false)(hb:∀q∈bank,base q=false)(hi:base L.core.cin=false):
 Triple (SquareFrame acc base 0) small (SquareFrame acc base (value (regValue src base))):=by
 let H:=regValue src base
 have hH:H<2^128:=by simpa only [H,lengths.2.2.2] using regValue_lt src base
 have seed:=Acc.seed_triple acc pad bank L.core.cin 161 (Acc.earlyTerm src false 4) lengths.1
  (fits _ (A161NarrowAcc.terms_mem src).1) base hz 0 (16*H) (Or.inl (by simp [Acc.earlyTerm,H,Nat.mul_comm]))
 have sub:=ReorderedAcc.op_mod_prefix_triple acc pad bank L.core.cin 161 135 (Acc.earlyTerm src true 6)
  lengths.1 (by decide) (fits _ (A161NarrowAcc.terms_mem src).2.2.1)
  (by decide) (by decide) base hz hb hi true (16*H) (by norm_num at hH ⊢;omega)
 change Triple _ _ (SquareFrame acc base (ReorderedAcc.valueMod (16*H) H 135 6 true)) at sub
 rw [sub_value H hH] at sub
 exact seed.seq sub

theorem sign(H:Nat)(hH:H<2^128)(s:BasisState)(hv:regValue acc s=value H):
 s (acc.getD 134 0)=decide (H≠0):=by
 apply bool_nat_injective
 rw [regValue_bit acc 134 0 s (by decide),hv]
 by_cases h:H=0
 · subst H
   norm_num [value]
 · have low:2^134≤value H:=by
    have :48*H<2^134:=by norm_num at hH ⊢;omega
    unfold value
    have lt:2^135-48*H<2^135:=by norm_num at hH ⊢;omega
    rw [Nat.mod_eq_of_lt lt]
    norm_num at hH ⊢
    omega
   have high:value H<2^135:=Nat.mod_lt _ (by positivity)
   have d:value H/2^134=1:=Nat.div_eq_of_lt_le (k:=1) (by simpa using low) (by norm_num at high ⊢;omega)
   simp only [d,h,ne_eq,not_false_eq_true,decide_true,Bool.toNat_true]

theorem value_extend(H:Nat)(hH:H<2^128):
 value H+(if decide (H≠0) then 7*2^135 else 0)=(2^138-48*H)%2^138:=by
 by_cases h:H=0
 · subst H
   norm_num [value]
 · simp only [h,ne_eq,not_false_eq_true,decide_true,if_true,value]
   have a:2^135-48*H<2^135:=by norm_num at hH ⊢;omega
   have b:2^138-48*H<2^138:=by norm_num at hH ⊢;omega
   rw [Nat.mod_eq_of_lt a,Nat.mod_eq_of_lt b]
   norm_num at hH ⊢
   omega

theorem frame(base:BasisState)(hz:∀q∈pad,base q=false)(hb:∀q∈bank,base q=false)(hi:base L.core.cin=false):
 Triple (SquareFrame acc base 0) head
  (SquareFrame acc base ((2^138-48*regValue src base)%2^138)):=by
 intro s m hin
 let H:=regValue src base
 have hH:H<2^128:=by simpa only [H,lengths.2.2.2] using regValue_lt src base
 have a:=small_frame base hz hb hi s (m.take (measurementCount small)) hin
 have bit:=sign H hH _ a.2.1
 have lists:acc=acc.take 135++(acc.drop 135).take 3++acc.drop 138:=by decide +kernel
 have af:SquareFrame (acc.take 135++(acc.drop 135).take 3++acc.drop 138) base (value H)
  (run small (m.take (measurementCount small)) s).basis:=by rw [←lists];exact a.2
 have f:=SignExtendThree.extend_frame (acc.take 135) ((acc.drop 135).take 3) (acc.drop 138)
  (acc.getD 134 0) base (value H) (decide (H≠0)) (by rw [←lists];decide +kernel) (by decide) (by decide)
  (run small (m.take (measurementCount small)) s) (m.drop (measurementCount small))
  (by change value H<2^135;exact Nat.mod_lt _ (by positivity)) af bit
 have e:value H+(if decide (H≠0) then 7*2^(acc.take 135).length else 0)=
  (2^138-48*H)%2^138:=by change value H+(if decide (H≠0) then 7*2^135 else 0)=_;exact value_extend H hH
 rw [←lists,e] at f
 rw [head,run_append]
 exact ⟨f.1.trans a.1,f.2⟩

end ECDSAAdd.Entrant.SignAHead

end

-- Verified component SignCHead
section
open ECDSAAdd ECDSAAdd.Entrant
namespace ECDSAAdd.Entrant.SignCHead
open Arithmetic Arithmetic.CuccaroStreamedSquareWideLayout ReorderedCFixed C163Low4Middle ManyACarryDevelop InverseCarryDevelop
set_option autoImplicit false

set_option maxRecDepth 100000
set_option maxHeartbeats 50000000
set_option linter.unusedSimpArgs false
attribute [local irreducible] ECDSAAdd.run

def value(H:Nat):Nat:=(2^137-48*H)%2^137

theorem sub_value(H:Nat)(hH:H<2^130):
 ReorderedAcc.valueMod (16*H) H 137 6 true=value H:=by
 simp only [ReorderedAcc.valueMod,if_true,value]
 norm_num at hH ⊢
 omega

def small:Program:=Acc.seedOp ga pad 163 (Acc.earlyTerm src false 4)++
 Acc.op (ga.take 137) pad bank L.core.cin 137 true (Acc.earlyTerm src true 6)

def extension:Program:=signComplement (ga.getD 136 0) ((ga.drop 137).take 3)
def head:Program:=small++extension

theorem small_frame(base:BasisState)(hz:∀q∈pad,base q=false)(hb:∀q∈bank,base q=false)(hi:base L.core.cin=false):
 Triple (SquareFrame ga base 0) small (SquareFrame ga base (value (regValue src base))):=by
 let H:=regValue src base
 have hH:H<2^130:=by simpa only [H,lengths.2.2.2] using regValue_lt src base
 have seed:=Acc.seed_triple ga pad bank L.core.cin 163 (Acc.earlyTerm src false 4) lengths.1
  (fits _ (C163NarrowAcc.terms_mem src).1) base hz 0 (16*H) (Or.inl (by simp [Acc.earlyTerm,H,Nat.mul_comm]))
 have sub:=ReorderedAcc.op_mod_prefix_triple ga pad bank L.core.cin 163 137 (Acc.earlyTerm src true 6)
  lengths.1 (by decide) (fits _ (C163NarrowAcc.terms_mem src).2.2.1)
  (by decide) (by decide) base hz hb hi true (16*H) (by norm_num at hH ⊢;omega)
 change Triple _ _ (SquareFrame ga base (ReorderedAcc.valueMod (16*H) H 137 6 true)) at sub
 rw [sub_value H hH] at sub
 exact seed.seq sub

theorem sign(H:Nat)(hH:H<2^130)(s:BasisState)(hv:regValue ga s=value H):
 s (ga.getD 136 0)=decide (H≠0):=by
 apply bool_nat_injective
 rw [regValue_bit ga 136 0 s (by decide),hv]
 by_cases h:H=0
 · subst H
   norm_num [value]
 · have low:2^136≤value H:=by
    have :48*H<2^136:=by norm_num at hH ⊢;omega
    unfold value
    have lt:2^137-48*H<2^137:=by norm_num at hH ⊢;omega
    rw [Nat.mod_eq_of_lt lt]
    norm_num at hH ⊢
    omega
   have high:value H<2^137:=Nat.mod_lt _ (by positivity)
   have d:value H/2^136=1:=Nat.div_eq_of_lt_le (k:=1) (by simpa using low) (by norm_num at high ⊢;omega)
   simp only [d,h,ne_eq,not_false_eq_true,decide_true,Bool.toNat_true]

theorem value_extend(H:Nat)(hH:H<2^130):
 value H+(if decide (H≠0) then 7*2^137 else 0)=(2^140-48*H)%2^140:=by
 by_cases h:H=0
 · subst H
   norm_num [value]
 · simp only [h,ne_eq,not_false_eq_true,decide_true,if_true,value]
   have a:2^137-48*H<2^137:=by norm_num at hH ⊢;omega
   have b:2^140-48*H<2^140:=by norm_num at hH ⊢;omega
   rw [Nat.mod_eq_of_lt a,Nat.mod_eq_of_lt b]
   norm_num at hH ⊢
   omega

theorem frame(base:BasisState)(hz:∀q∈pad,base q=false)(hb:∀q∈bank,base q=false)(hi:base L.core.cin=false):
 Triple (SquareFrame ga base 0) head
  (SquareFrame ga base ((2^140-48*regValue src base)%2^140)):=by
 intro s m hin
 let H:=regValue src base
 have hH:H<2^130:=by simpa only [H,lengths.2.2.2] using regValue_lt src base
 have a:=small_frame base hz hb hi s (m.take (measurementCount small)) hin
 have bit:=sign H hH _ a.2.1
 have lists:ga=ga.take 137++(ga.drop 137).take 3++ga.drop 140:=by decide +kernel
 have af:SquareFrame (ga.take 137++(ga.drop 137).take 3++ga.drop 140) base (value H)
  (run small (m.take (measurementCount small)) s).basis:=by rw [←lists];exact a.2
 have f:=SignExtendThree.extend_frame (ga.take 137) ((ga.drop 137).take 3) (ga.drop 140)
  (ga.getD 136 0) base (value H) (decide (H≠0)) (by rw [←lists];decide +kernel) (by decide) (by decide)
  (run small (m.take (measurementCount small)) s) (m.drop (measurementCount small))
  (by change value H<2^137;exact Nat.mod_lt _ (by positivity)) af bit
 have e:value H+(if decide (H≠0) then 7*2^(ga.take 137).length else 0)=
  (2^140-48*H)%2^140:=by change value H+(if decide (H≠0) then 7*2^137 else 0)=_;exact value_extend H hH
 rw [←lists,e] at f
 rw [head,run_append]
 exact ⟨f.1.trans a.1,f.2⟩

end ECDSAAdd.Entrant.SignCHead

end

-- Verified component SignRetape
section
open ECDSAAdd ECDSAAdd.Entrant
namespace ECDSAAdd.Entrant.SignRetape
open InverseCarryDevelop ZeroReadDevelop
set_option autoImplicit false

attribute [local irreducible] ECDSAAdd.run

def tape(P Q:Program)(m:List Bool):List Bool:=List.replicate (measurementCount Q) false++m.drop (measurementCount P)

theorem replace(P Q R:Program)(s:State)(m:List Bool)
 (h:∀a b:List Bool,run P a s=run Q b s):
 run (P++R) m s=run (Q++R) (tape P Q m) s:=by
 simp only [run_cat]
 rw [h m (tape P Q m)]
 simp [tape]

end ECDSAAdd.Entrant.SignRetape

end

-- Verified component SignKnownA
section
open ECDSAAdd ECDSAAdd.Entrant
namespace ECDSAAdd.Entrant.SignKnownA
open Arithmetic Arithmetic.CuccaroStreamedSquareWideLayout ReorderedAFixed A161Low4Ghost
 ControlLoan1589BFFold InverseCarryDevelop ThirdSavedCarryDevelop
set_option autoImplicit false
set_option linter.unusedVariables false

set_option maxRecDepth 100000
set_option maxHeartbeats 50000000
set_option linter.unusedSimpArgs false
attribute [local irreducible] ECDSAAdd.run ECDSAAdd.wires


def suffix:Program:=ReorderedGenericCache.cachedAdd 103 src ((acc.take 138).drop 10) (bank.take 127) hosts L.core.cin++
 A161Carry.buildPost acc pad bank L.core.cin src++KnownAMidStaged.body++
 ReorderedAUnbuild.unbuild 103 acc pad bank L.core.cin src hosts

def loop:Program:=SignAHead.head++suffix


































def fold:Program:=loop

def rawBody:Program:=measuredFoldQTq L (negP L)++(measuredFoldQTq L (rot128F L)++fold)
















def body:Program:=rawBody++ReorderedRecordPadding.program 7 L.core.cin















end ECDSAAdd.Entrant.SignKnownA

end

-- Verified component SignKnownC
section
open ECDSAAdd ECDSAAdd.Entrant
namespace ECDSAAdd.Entrant.SignKnownC
open Arithmetic Arithmetic.CuccaroStreamedSquareWideLayout ReorderedCFixed C163Low4Middle C163Low4Ghost
 ControlLoan1589BFFold InverseCarryDevelop ThirdSavedCarryDevelop
set_option autoImplicit false
set_option linter.unusedVariables false

set_option maxRecDepth 100000
set_option maxHeartbeats 50000000
set_option linter.unusedSimpArgs false
attribute [local irreducible] ECDSAAdd.run ECDSAAdd.wires


def suffix:Program:=ReorderedGenericCache.cachedAdd 99 src ((ga.take 140).drop 10) (bank.take 129) hosts L.core.cin++
 C163Carry.buildPost ga pad bank L.core.cin src++KnownCMidStaged.body++
 ReorderedCUnbuild.unbuild 99 ga pad bank L.core.cin src hosts

def loop:Program:=SignCHead.head++suffix










































def rawBody:Program:=C163Low4Body.bodyProgram L loop



















def body:Program:=rawBody++ReorderedRecordPadding.program 7 L.core.cin















end ECDSAAdd.Entrant.SignKnownC

end

-- Verified component SignAHeadResources
section
open ECDSAAdd ECDSAAdd.Entrant
namespace ECDSAAdd.Entrant.SignAHeadResources
open Arithmetic Arithmetic.CuccaroStreamedSquareWideLayout ReorderedAFixed
set_option autoImplicit false

set_option maxHeartbeats 50000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false
attribute [local irreducible] ECDSAAdd.toffoliCount ECDSAAdd.measurementCount ECDSAAdd.wires

theorem extension_counts:toffoliCount SignAHead.extension=0 ∧ measurementCount SignAHead.extension=0 ∧
 Challenge.gateSlots SignAHead.extension=3:=by decide +kernel

theorem head_counts:toffoliCount SignAHead.head=128 ∧ measurementCount SignAHead.head=128:=by
 have seed:=Acc.seed_counts acc pad bank L.core.cin 161 (Acc.earlyTerm src false 4)
  lengths.1 (fits _ (A161NarrowAcc.terms_mem src).1).toFitsLen
 have fit:=Acc.fits_prefix acc pad bank L.core.cin 161 135 (Acc.earlyTerm src true 6)
  (by decide) (fits _ (A161NarrowAcc.terms_mem src).2.2.1) (by decide)
 have sub:=Acc.op_counts (acc.take 135) pad bank L.core.cin 135 true (Acc.earlyTerm src true 6)
  (by decide) fit.toFitsLen
 change toffoliCount (Acc.op (acc.take 135) pad bank L.core.cin 135 true (Acc.earlyTerm src true 6))=128 ∧
  measurementCount (Acc.op (acc.take 135) pad bank L.core.cin 135 true (Acc.earlyTerm src true 6))=128 at sub
 have ext:=extension_counts
 simp only [SignAHead.head,SignAHead.small,toffoliCount_append,measurementCount_append]
 omega

theorem balance:toffoliCount SignAHead.head+3=toffoliCount (ReorderedAHead.head acc pad bank L.core.cin src) ∧
 measurementCount SignAHead.head+3=measurementCount (ReorderedAHead.head acc pad bank L.core.cin src):=by
 have seed:=Acc.seed_counts acc pad bank L.core.cin 161 (Acc.earlyTerm src false 4)
  lengths.1 (fits _ (A161NarrowAcc.terms_mem src).1).toFitsLen
 have fit:=Acc.fits_prefix acc pad bank L.core.cin 161 138 (Acc.earlyTerm src true 6)
  (by decide) (fits _ (A161NarrowAcc.terms_mem src).2.2.1) (by decide)
 have sub:=Acc.op_counts (acc.take 138) pad bank L.core.cin 138 true (Acc.earlyTerm src true 6)
  (by decide) fit.toFitsLen
 change toffoliCount (Acc.op (acc.take 138) pad bank L.core.cin 138 true (Acc.earlyTerm src true 6))=131 ∧
  measurementCount (Acc.op (acc.take 138) pad bank L.core.cin 138 true (Acc.earlyTerm src true 6))=131 at sub
 have new:=head_counts
 simp only [ReorderedAHead.head,toffoliCount_append,measurementCount_append]
 omega

theorem physical:GatePhysical SignAHead.head:=by
 have fit:=ReorderedAcc.fits_prefix acc pad bank L.core.cin 161 135 (Acc.earlyTerm src true 6)
  (by decide) (fits _ (A161NarrowAcc.terms_mem src).2.2.1) (by decide) (by decide)
 have sub:=ReorderedPhysical.op (acc.take 135) pad bank L.core.cin 135 true (Acc.earlyTerm src true 6) fit
 have seed:GatePhysical (Acc.seedOp acc pad 161 (Acc.earlyTerm src false 4)):=by
  have nd:=Acc.fits_nodup acc pad bank L.core.cin 161 (Acc.earlyTerm src false 4)
   (fits _ (A161NarrowAcc.terms_mem src).1)
  exact copyRegister_physical none _ _
   ((List.nodup_cons.mp nd).2.sublist (List.sublist_append_left _ _)) (by simp)
 have ext:GatePhysical SignAHead.extension:=by
  intro i hi
  change i∈[.CX (acc.getD 134 0) (acc.getD 135 0),.CX (acc.getD 134 0) (acc.getD 136 0),.CX (acc.getD 134 0) (acc.getD 137 0)] at hi
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with rfl|rfl|rfl
  all_goals
   change _ ≠ _
   decide +kernel
 simp only [SignAHead.head,SignAHead.small,gatePhysical_append]
 exact ⟨⟨seed,sub⟩,ext⟩
theorem slots:Challenge.gateSlots SignAHead.head+39=Challenge.gateSlots (ReorderedAHead.head acc pad bank L.core.cin src):=by decide +kernel



end ECDSAAdd.Entrant.SignAHeadResources

end

-- Verified component SignCHeadResources
section
open ECDSAAdd ECDSAAdd.Entrant
namespace ECDSAAdd.Entrant.SignCHeadResources
open Arithmetic Arithmetic.CuccaroStreamedSquareWideLayout ReorderedCFixed C163Low4Middle
set_option autoImplicit false

set_option maxHeartbeats 50000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false
attribute [local irreducible] ECDSAAdd.toffoliCount ECDSAAdd.measurementCount ECDSAAdd.wires

theorem extension_counts:toffoliCount SignCHead.extension=0 ∧ measurementCount SignCHead.extension=0 ∧
 Challenge.gateSlots SignCHead.extension=3:=by decide +kernel

theorem head_counts:toffoliCount SignCHead.head=130 ∧ measurementCount SignCHead.head=130:=by
 have seed:=Acc.seed_counts ga pad bank L.core.cin 163 (Acc.earlyTerm src false 4)
  lengths.1 (fits _ (C163NarrowAcc.terms_mem src).1).toFitsLen
 have fit:=Acc.fits_prefix ga pad bank L.core.cin 163 137 (Acc.earlyTerm src true 6)
  (by decide) (fits _ (C163NarrowAcc.terms_mem src).2.2.1) (by decide)
 have sub:=Acc.op_counts (ga.take 137) pad bank L.core.cin 137 true (Acc.earlyTerm src true 6)
  (by decide) fit.toFitsLen
 change toffoliCount (Acc.op (ga.take 137) pad bank L.core.cin 137 true (Acc.earlyTerm src true 6))=130 ∧
  measurementCount (Acc.op (ga.take 137) pad bank L.core.cin 137 true (Acc.earlyTerm src true 6))=130 at sub
 have ext:=extension_counts
 simp only [SignCHead.head,SignCHead.small,toffoliCount_append,measurementCount_append]
 omega

theorem balance:toffoliCount SignCHead.head+3=toffoliCount (ReorderedCHead.head ga pad bank L.core.cin src) ∧
 measurementCount SignCHead.head+3=measurementCount (ReorderedCHead.head ga pad bank L.core.cin src):=by
 have seed:=Acc.seed_counts ga pad bank L.core.cin 163 (Acc.earlyTerm src false 4)
  lengths.1 (fits _ (C163NarrowAcc.terms_mem src).1).toFitsLen
 have fit:=Acc.fits_prefix ga pad bank L.core.cin 163 140 (Acc.earlyTerm src true 6)
  (by decide) (fits _ (C163NarrowAcc.terms_mem src).2.2.1) (by decide)
 have sub:=Acc.op_counts (ga.take 140) pad bank L.core.cin 140 true (Acc.earlyTerm src true 6)
  (by decide) fit.toFitsLen
 change toffoliCount (Acc.op (ga.take 140) pad bank L.core.cin 140 true (Acc.earlyTerm src true 6))=133 ∧
  measurementCount (Acc.op (ga.take 140) pad bank L.core.cin 140 true (Acc.earlyTerm src true 6))=133 at sub
 have new:=head_counts
 simp only [ReorderedCHead.head,toffoliCount_append,measurementCount_append]
 omega

theorem physical:GatePhysical SignCHead.head:=by
 have fit:=ReorderedAcc.fits_prefix ga pad bank L.core.cin 163 137 (Acc.earlyTerm src true 6)
  (by decide) (fits _ (C163NarrowAcc.terms_mem src).2.2.1) (by decide) (by decide)
 have sub:=ReorderedPhysical.op (ga.take 137) pad bank L.core.cin 137 true (Acc.earlyTerm src true 6) fit
 have seed:GatePhysical (Acc.seedOp ga pad 163 (Acc.earlyTerm src false 4)):=by
  have nd:=Acc.fits_nodup ga pad bank L.core.cin 163 (Acc.earlyTerm src false 4)
   (fits _ (C163NarrowAcc.terms_mem src).1)
  exact copyRegister_physical none _ _
   ((List.nodup_cons.mp nd).2.sublist (List.sublist_append_left _ _)) (by simp)
 have ext:GatePhysical SignCHead.extension:=by
  intro i hi
  change i∈[.CX (ga.getD 136 0) (ga.getD 137 0),.CX (ga.getD 136 0) (ga.getD 138 0),.CX (ga.getD 136 0) (ga.getD 139 0)] at hi
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with rfl|rfl|rfl
  all_goals
   change _ ≠ _
   decide +kernel
 simp only [SignCHead.head,SignCHead.small,gatePhysical_append]
 exact ⟨⟨seed,sub⟩,ext⟩
theorem slots:Challenge.gateSlots SignCHead.head+39=Challenge.gateSlots (ReorderedCHead.head ga pad bank L.core.cin src):=by decide +kernel



end ECDSAAdd.Entrant.SignCHeadResources

end

-- Verified component SignAHeadSupport
section
open ECDSAAdd ECDSAAdd.Entrant
namespace ECDSAAdd.Entrant.SignAHeadSupport
open Arithmetic Arithmetic.CuccaroStreamedSquareWideLayout ReorderedAFixed
set_option autoImplicit false

set_option maxHeartbeats 50000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false
attribute [local irreducible] ECDSAAdd.wires List.toFinset

theorem list_subset(A B:List Wire)(h:∀u∈A,u∈B):A.toFinset⊆B.toFinset:=by
 intro u hu
 exact List.mem_toFinset.mpr (h u (List.mem_toFinset.mp hu))

theorem support:wires SignAHead.head⊆wires (ReorderedAHead.head acc pad bank L.core.cin src):=by
 have fs:=ReorderedAcc.fits_prefix acc pad bank L.core.cin 161 135 (Acc.earlyTerm src true 6)
  (by decide) (fits _ (A161NarrowAcc.terms_mem src).2.2.1) (by decide) (by decide)
 have fl:=ReorderedAcc.fits_prefix acc pad bank L.core.cin 161 138 (Acc.earlyTerm src true 6)
  (by decide) (fits _ (A161NarrowAcc.terms_mem src).2.2.1) (by decide) (by decide)
 have ws:=ReorderedAcc.op_wires (acc.take 135) pad bank L.core.cin 135 true (Acc.earlyTerm src true 6) (by decide) fs
 have wl:=ReorderedAcc.op_wires (acc.take 138) pad bank L.core.cin 138 true (Acc.earlyTerm src true 6) (by decide) fl
 have sub:wires (Acc.op (acc.take 135) pad bank L.core.cin 135 true (Acc.earlyTerm src true 6))⊆
  wires (Acc.op (acc.take 138) pad bank L.core.cin 138 true (Acc.earlyTerm src true 6)):=by
  rw [ws,wl]
  exact list_subset _ _ (by decide +kernel)
 have ext:=signComplement_wires_subset (acc.getD 134 0) ((acc.drop 135).take 3)
 have extSub:wires SignAHead.extension⊆wires (Acc.op (acc.take 138) pad bank L.core.cin 138 true (Acc.earlyTerm src true 6)):=by
  rw [wl]
  exact ext.trans (list_subset _ _ (by decide +kernel))
 simp only [SignAHead.head,SignAHead.small,ReorderedAHead.head,wires_append]
 exact Finset.union_subset (Finset.union_subset Finset.subset_union_left (sub.trans Finset.subset_union_right))
  (extSub.trans Finset.subset_union_right)

end ECDSAAdd.Entrant.SignAHeadSupport

end

-- Verified component SignCHeadSupport
section
open ECDSAAdd ECDSAAdd.Entrant
namespace ECDSAAdd.Entrant.SignCHeadSupport
open Arithmetic Arithmetic.CuccaroStreamedSquareWideLayout ReorderedCFixed C163Low4Middle
set_option autoImplicit false

set_option maxHeartbeats 50000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false
attribute [local irreducible] ECDSAAdd.wires List.toFinset

theorem list_subset(A B:List Wire)(h:∀u∈A,u∈B):A.toFinset⊆B.toFinset:=by
 intro u hu
 exact List.mem_toFinset.mpr (h u (List.mem_toFinset.mp hu))

theorem support:wires SignCHead.head⊆wires (ReorderedCHead.head ga pad bank L.core.cin src):=by
 have fs:=ReorderedAcc.fits_prefix ga pad bank L.core.cin 163 137 (Acc.earlyTerm src true 6)
  (by decide) (fits _ (C163NarrowAcc.terms_mem src).2.2.1) (by decide) (by decide)
 have fl:=ReorderedAcc.fits_prefix ga pad bank L.core.cin 163 140 (Acc.earlyTerm src true 6)
  (by decide) (fits _ (C163NarrowAcc.terms_mem src).2.2.1) (by decide) (by decide)
 have ws:=ReorderedAcc.op_wires (ga.take 137) pad bank L.core.cin 137 true (Acc.earlyTerm src true 6) (by decide) fs
 have wl:=ReorderedAcc.op_wires (ga.take 140) pad bank L.core.cin 140 true (Acc.earlyTerm src true 6) (by decide) fl
 have sub:wires (Acc.op (ga.take 137) pad bank L.core.cin 137 true (Acc.earlyTerm src true 6))⊆
  wires (Acc.op (ga.take 140) pad bank L.core.cin 140 true (Acc.earlyTerm src true 6)):=by
  rw [ws,wl]
  exact list_subset _ _ (by decide +kernel)
 have ext:=signComplement_wires_subset (ga.getD 136 0) ((ga.drop 137).take 3)
 have extSub:wires SignCHead.extension⊆wires (Acc.op (ga.take 140) pad bank L.core.cin 140 true (Acc.earlyTerm src true 6)):=by
  rw [wl]
  exact ext.trans (list_subset _ _ (by decide +kernel))
 simp only [SignCHead.head,SignCHead.small,ReorderedCHead.head,wires_append]
 exact Finset.union_subset (Finset.union_subset Finset.subset_union_left (sub.trans Finset.subset_union_right))
  (extSub.trans Finset.subset_union_right)

end ECDSAAdd.Entrant.SignCHeadSupport

end


-- Verified ghost-cache component
section
namespace ECDSAAdd.Entrant.ControlledBorrowResearch
open ECDSAAdd
def setState (s : State) (q : Wire) (v : Bool) : State := ⟨s.phase,writeBit s.basis q v⟩








theorem run_set_outside (P : Program) (m : List Bool) (s : State) (q : Wire) (v : Bool)
 (hq:q∉wires P) : run P m (setState s q v)=setState (run P m s) q v := by
 have agreement := run_measured_locality P (wires P) (fun _ h=>h) (setState s q v) s m rfl
   (fun w hw=>by
     have ne:w≠q := fun e=>hq (e ▸ hw)
     simp [setState,writeBit,ne])
 apply State.extensionality
 · exact agreement.1
 · funext w
   by_cases he:w=q
   · subst w
     rw [run_preserves_outside P m (setState s q v) q hq]
     simp [setState,writeBit]
   by_cases hw:w∈wires P
   · simpa [setState,writeBit,he] using agreement.2 w hw
   · rw [run_preserves_outside P m (setState s q v) w hw]
     simp [setState,writeBit,he,run_preserves_outside P m s w hw]


theorem run_cat (P Q : Program) (m : List Bool) (s : State) :
 run (P++Q) m s=run Q (m.drop (measurementCount P)) (run P m s) := by
 rw [run_append,run_take]

end ECDSAAdd.Entrant.ControlledBorrowResearch

end


-- Verified ghost-cache component
section
-- The following pull/swap/zero/retired lemmas are retained from FreshSwapDevelop
-- in the adopted d2fd4701 entrant. Only redirect_dirty_run below is new research.
namespace ECDSAAdd.Entrant.RedirectBorrowResearch
open ControlledBorrowResearch










































end ECDSAAdd.Entrant.RedirectBorrowResearch

end


-- Verified ghost-cache component
section
namespace ECDSAAdd.Entrant.ClearCopyBorrow
open ControlledBorrowResearch RedirectBorrowResearch
set_option autoImplicit false
set_option maxHeartbeats 1000000
attribute [local irreducible] ECDSAAdd.run






































def program(q a b:Wire)(P:Program):Program:=
 [.CX b a]++renameProgram (Equiv.swap q a) P++[.CX b a]

theorem counts(q a b:Wire)(P:Program):
 toffoliCount (program q a b P)=toffoliCount P ∧
 measurementCount (program q a b P)=measurementCount P:=by
 have h:=renameProgram_counts (Equiv.swap q a) P
 simp only [program,toffoliCount_append,measurementCount_append,toffoliCount,measurementCount,Nat.zero_add,Nat.add_zero,h.1,h.2]
 constructor <;> trivial







end ECDSAAdd.Entrant.ClearCopyBorrow

end


-- Verified ghost-cache component
section
open ECDSAAdd ECDSAAdd.Entrant
namespace ECDSAAdd.Entrant.ClearXorBorrow
open ControlledBorrowResearch RedirectBorrowResearch
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
attribute [local irreducible] ECDSAAdd.run

def clearProgram(a b c:Wire):Program:=[.CX b a,.CX c a]






















def program(q a b c:Wire)(P:Program):Program:=
 clearProgram a b c++renameProgram (Equiv.swap q a) P++clearProgram a b c






















theorem counts(q a b c:Wire)(P:Program):
 toffoliCount (program q a b c P)=toffoliCount P ∧
 measurementCount (program q a b c P)=measurementCount P:=by
 have h:=renameProgram_counts (Equiv.swap q a) P
 simp only [program,clearProgram,toffoliCount_append,measurementCount_append,toffoliCount,
  measurementCount,Nat.zero_add,Nat.add_zero,h.1,h.2]
 constructor <;> trivial







end ECDSAAdd.Entrant.ClearXorBorrow

end


-- Verified ghost-cache component
section
open ECDSAAdd ECDSAAdd.Entrant
namespace ECDSAAdd.Entrant.RelocateThreeGhosts
open RedirectBorrowResearch
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false
attribute [local irreducible] ECDSAAdd.run ECDSAAdd.wires




















def first(w:Fin 9→Wire)(P:Program):Program:=ClearCopyBorrow.program (w 0) (w 3) (w 6) P
def second(w:Fin 9→Wire)(P:Program):Program:=ClearCopyBorrow.program (w 1) (w 4) (w 7) (first w P)
def program(w:Fin 9→Wire)(P:Program):Program:=ClearXorBorrow.program (w 2) (w 5) (w 8) (w 6) (second w P)

























theorem counts(w:Fin 9→Wire)(P:Program):
 toffoliCount (program w P)=toffoliCount P ∧ measurementCount (program w P)=measurementCount P:=by
 have c0:=ClearCopyBorrow.counts (w 0) (w 3) (w 6) P
 have c1:=ClearCopyBorrow.counts (w 1) (w 4) (w 7) (first w P)
 have c2:=ClearXorBorrow.counts (w 2) (w 5) (w 8) (w 6) (second w P)
 exact ⟨c2.1.trans (c1.1.trans c0.1),c2.2.trans (c1.2.trans c0.2)⟩























end ECDSAAdd.Entrant.RelocateThreeGhosts

end


-- Verified ghost-cache component
section
open ECDSAAdd ECDSAAdd.Entrant
namespace ECDSAAdd.Entrant.LowWordRecovery
open Arithmetic
set_option autoImplicit false
set_option maxHeartbeats 50000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

theorem word_low(H i:Nat)(hi:i<3):
 (4294968272*H).testBit (i+4)=((5*(H%8))%8).testBit i:=by
 rw [Nat.testBit_add]
 have div:(4294968272*H)/2^4=268435517*H:=by norm_num;omega
 rw [div]
 have low:((268435517*H)%8).testBit i=(268435517*H).testBit i:=by
  simpa [hi] using Nat.testBit_mod_two_pow (268435517*H) 3 i
 have mod:(268435517*H)%8=(5*(H%8))%8:=by norm_num [Nat.mul_mod]
 exact low.symm.trans (congrArg (fun n:Nat=>n.testBit i) mod)

theorem source_low(H i:Nat)(hi:i<3):H.testBit i=(H%8).testBit i:=by
 simpa [hi] using (Nat.testBit_mod_two_pow H 3 i).symm

theorem table(k:Nat)(hk:k<8):
 k.testBit 0=((5*k)%8).testBit 0 ∧ k.testBit 1=((5*k)%8).testBit 1 ∧
 k.testBit 2=(((5*k)%8).testBit 2 ^^ ((5*k)%8).testBit 0):=by
 interval_cases k <;> decide

theorem decode(H:Nat):
 H.testBit 0=(4294968272*H).testBit 4 ∧ H.testBit 1=(4294968272*H).testBit 5 ∧
 H.testBit 2=((4294968272*H).testBit 6 ^^ (4294968272*H).testBit 4):=by
 have t:=table (H%8) (Nat.mod_lt H (by decide))
 constructor
 · rw [show 4=0+4 from rfl,word_low H 0 (by decide),source_low H 0 (by decide)]
   exact t.1
 constructor
 · rw [show 5=1+4 from rfl,word_low H 1 (by decide),source_low H 1 (by decide)]
   exact t.2.1
 · rw [show 6=2+4 from rfl,show 4=0+4 from rfl,word_low H 2 (by decide),word_low H 0 (by decide),source_low H 2 (by decide)]
   exact t.2.2

end ECDSAAdd.Entrant.LowWordRecovery

end


-- Verified ghost-cache component
section
open ECDSAAdd ECDSAAdd.Entrant
namespace ECDSAAdd.Entrant.LowWordRecovery
open Arithmetic
set_option autoImplicit false
set_option maxHeartbeats 50000000
set_option linter.unusedSimpArgs false

theorem readBit(r:List Wire)(s:BasisState)(i:Nat)(hi:i<r.length):
 s (r.getD i 0)=(regValue r s).testBit i:=by
 apply InverseCarryDevelop.bool_nat_injective
 rw [regValue_bit r i 0 s hi]
 simp only [Nat.testBit_eq_decide_div_mod_eq]
 rcases Nat.mod_two_eq_zero_or_one (regValue r s/2^i) with h|h <;> simp [h]

theorem copies(A S:List Wire)(s:BasisState)(ha:7≤A.length)(hs:3≤S.length)
 (hv:regValue A s=4294968272*regValue S s):
 s (S.getD 0 0)=s (A.getD 4 0) ∧ s (S.getD 1 0)=s (A.getD 5 0) ∧
 s (S.getD 2 0)=(s (A.getD 6 0) ^^ s (A.getD 4 0)):=by
 have d:=decode (regValue S s)
 have a4:s (A.getD 4 0)=(4294968272*regValue S s).testBit 4:=by rw [readBit A s 4 (by omega),hv]
 have a5:s (A.getD 5 0)=(4294968272*regValue S s).testBit 5:=by rw [readBit A s 5 (by omega),hv]
 have a6:s (A.getD 6 0)=(4294968272*regValue S s).testBit 6:=by rw [readBit A s 6 (by omega),hv]
 refine ⟨?_,?_,?_⟩
 · exact (readBit S s 0 (by omega)).trans (d.1.trans a4.symm)
 · exact (readBit S s 1 (by omega)).trans (d.2.1.trans a5.symm)
 · rw [readBit S s 2 (by omega),a6,a4]
   exact d.2.2

theorem zero_low(H i:Nat)(hi:i<4):(4294968272*H).testBit i=false:=by
 have mod:(4294968272*H)%16=0:=by norm_num [Nat.mul_mod]
 have h:=Nat.testBit_mod_two_pow (4294968272*H) 4 i
 simpa [hi,mod] using h.symm

theorem low_register_zero(A:List Wire)(s:BasisState)(H i:Nat)(hi:i<4)(hl:i<A.length)
 (hv:regValue A s=4294968272*H):s (A.getD i 0)=false:=by
 rw [readBit A s i hl,hv]
 exact zero_low H i hi


end ECDSAAdd.Entrant.LowWordRecovery

end


-- Verified ghost-cache component
section
open ECDSAAdd ECDSAAdd.Entrant
namespace ECDSAAdd.Entrant.EraseListProof
open ControlledBorrowResearch
set_option autoImplicit false
set_option linter.unusedSimpArgs false
attribute [local irreducible] ECDSAAdd.run

def erase:List Wire→State→State
 | [],s=>s
 | q::qs,s=>setState (erase qs s) q false

theorem basis(xs:List Wire)(s:State)(q:Wire):
 (erase xs s).basis q=if q∈xs then false else s.basis q:=by
 induction xs with
 | nil=>simp [erase]
 | cons a as ih=>
  by_cases h:q=a
  · subst q
    simp [erase,setState,writeBit]
  · simp [erase,setState,writeBit,h,Ne.symm h,ih]

theorem phase(xs:List Wire)(s:State):(erase xs s).phase=s.phase:=by
 induction xs with
 | nil=>rfl
 | cons a as ih=>exact ih

theorem commute(xs:List Wire)(P:Program)(m:List Bool)(s:State)(off:∀q∈xs,q∉wires P):
 run P m (erase xs s)=erase xs (run P m s):=by
 induction xs with
 | nil=>rfl
 | cons a as ih=>
  simp only [erase]
  rw [run_set_outside P m (erase as s) a false (off a (by simp))]
  rw [ih (fun q hq=>off q (by simp [hq]))]












end ECDSAAdd.Entrant.EraseListProof

end


-- Verified ghost-cache component
section
open ECDSAAdd ECDSAAdd.Entrant
namespace ECDSAAdd.Entrant.SmallWireProof
set_option autoImplicit false
set_option linter.unusedSimpArgs false










end ECDSAAdd.Entrant.SmallWireProof

end


-- Verified ghost-cache component
section
open ECDSAAdd ECDSAAdd.Entrant
namespace ECDSAAdd.Entrant.RelocateResources
open Arithmetic RecordedQuantum
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false
attribute [local irreducible] ECDSAAdd.wires Challenge.gateSlots

theorem rename_physical(f:Wire→Wire)(inj:Function.Injective f)(P:Program)(hp:GatePhysical P):
 GatePhysical (renameProgram f P):=by
 intro i hi
 obtain ⟨j,hj,rfl⟩:=List.mem_map.mp hi
 have h:=hp j hj
 cases j <;>simp_all [renameInstr,PhysicalInstr,ProperGate,inj.eq_iff]

theorem copy_physical(q a b:Wire)(P:Program)(hab:a≠b)(hp:GatePhysical P):
 GatePhysical (ClearCopyBorrow.program q a b P):=by
 have ren:=rename_physical (Equiv.swap q a) (Equiv.swap q a).injective P hp
 simp only [ClearCopyBorrow.program,gatePhysical_append]
 exact ⟨⟨by intro i hi;simp only [List.mem_singleton] at hi;subst i;exact Ne.symm hab,ren⟩,
  by intro i hi;simp only [List.mem_singleton] at hi;subst i;exact Ne.symm hab⟩

theorem xor_physical(q a b c:Wire)(P:Program)(hab:a≠b)(hac:a≠c)(hp:GatePhysical P):
 GatePhysical (ClearXorBorrow.program q a b c P):=by
 have ren:=rename_physical (Equiv.swap q a) (Equiv.swap q a).injective P hp
 have clear:GatePhysical (ClearXorBorrow.clearProgram a b c):=by
  intro i hi
  simp only [ClearXorBorrow.clearProgram,List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with rfl|rfl
  · exact Ne.symm hab
  · exact Ne.symm hac
 simp only [ClearXorBorrow.program,gatePhysical_append]
 exact ⟨⟨clear,ren⟩,clear⟩

theorem physical(w:Fin 9→Wire)(inj:Function.Injective w)(P:Program)(hp:GatePhysical P):
 GatePhysical (RelocateThreeGhosts.program w P):=by
 have ne(i j:Fin 9)(h:i≠j):w i≠w j:=fun e=>h (inj e)
 exact xor_physical _ _ _ _ _ (ne 5 8 (by decide)) (ne 5 6 (by decide))
  (copy_physical _ _ _ _ (ne 4 7 (by decide))
   (copy_physical _ _ _ _ (ne 3 6 (by decide)) hp))

theorem slots(w:Fin 9→Wire)(P:Program):
 Challenge.gateSlots (RelocateThreeGhosts.program w P)=Challenge.gateSlots P+8:=by
 simp only [RelocateThreeGhosts.program,RelocateThreeGhosts.first,RelocateThreeGhosts.second,
  ClearCopyBorrow.program,ClearXorBorrow.program,ClearXorBorrow.clearProgram,
  Challenge.gateSlots_append,Baselines.rename_gateSlots]
 simp [Challenge.gateSlots,Challenge.instructionSlots]
 omega

theorem swap_support(q a:Wire)(P:Program)(D:Finset Wire)(hp:wires P⊆D)(hq:q∈D)(ha:a∈D):
 wires (renameProgram (Equiv.swap q a) P)⊆D:=by
 rw [renameProgram_support]
 intro u hu
 obtain ⟨v,hv,rfl⟩:=Finset.mem_image.mp hu
 by_cases h:v=q
 · subst v;simpa using ha
 by_cases h':v=a
 · subst v;simpa using hq
 simpa [Equiv.swap_apply_def,h,h'] using hp hv

theorem copy_support(q a b:Wire)(P:Program)(D:Finset Wire)(hp:wires P⊆D)(hq:q∈D)(ha:a∈D)(hb:b∈D):
 wires (ClearCopyBorrow.program q a b P)⊆D:=by
 have ren:=swap_support q a P D hp hq ha
 simp only [ClearCopyBorrow.program,wires_append]
 have pref:wires [.CX b a]⊆D:=by simp [wires,Instr.wires,Finset.insert_subset_iff,Finset.singleton_subset_iff,hb,ha]
 exact Finset.union_subset (Finset.union_subset pref ren) pref

theorem xor_support(q a b c:Wire)(P:Program)(D:Finset Wire)(hp:wires P⊆D)(hq:q∈D)(ha:a∈D)(hb:b∈D)(hc:c∈D):
 wires (ClearXorBorrow.program q a b c P)⊆D:=by
 have ren:=swap_support q a P D hp hq ha
 simp only [ClearXorBorrow.program,wires_append]
 have pref:wires (ClearXorBorrow.clearProgram a b c)⊆D:=by
  simp [ClearXorBorrow.clearProgram,wires,Instr.wires,Finset.insert_subset_iff,Finset.singleton_subset_iff,hb,ha,hc]
 exact Finset.union_subset (Finset.union_subset pref ren) pref

theorem support(w:Fin 9→Wire)(P:Program)(D:Finset Wire)(hp:wires P⊆D)(hw:∀i,w i∈D):
 wires (RelocateThreeGhosts.program w P)⊆D:=
 xor_support _ _ _ _ _ D
  (copy_support _ _ _ _ D (copy_support _ _ _ _ D hp (hw 0) (hw 3) (hw 6)) (hw 1) (hw 4) (hw 7))
  (hw 2) (hw 5) (hw 8) (hw 6)



end ECDSAAdd.Entrant.RelocateResources

end


-- Verified ghost-cache component
section
open ECDSAAdd ECDSAAdd.Entrant
namespace ECDSAAdd.Entrant.GhostMiddleSupport
open Arithmetic Arithmetic.CuccaroStreamedSquareWideLayout
set_option autoImplicit false

set_option maxRecDepth 100000
set_option maxHeartbeats 50000000
set_option linter.unusedSimpArgs false
attribute [local irreducible] ECDSAAdd.wires A161Low4FixedFold.checked C163Low4Middle.bankChecked C163Low4Middle.specialChecked




































end ECDSAAdd.Entrant.GhostMiddleSupport

end


-- Verified ghost-cache component
section
namespace ECDSAAdd.Entrant.GhostRelocatedKnown
def ports(i:Fin 9):Wire:=([4757,4758,4759,4243,4244,4245,4505,4506,4507]:List Wire).getD i.val 0
 theorem ports_inj:Function.Injective ports:=by decide +kernel

attribute [local irreducible] ECDSAAdd.toffoliCount ECDSAAdd.measurementCount
 RelocateThreeGhosts.program RelocateThreeGhosts.first RelocateThreeGhosts.second
 ClearCopyBorrow.program ClearXorBorrow.program
end ECDSAAdd.Entrant.GhostRelocatedKnown

end

section
open ECDSAAdd ECDSAAdd.Entrant ECDSAAdd.Arithmetic
namespace ECDSAAdd.Entrant.HighBorrowArithmeticResearch
set_option autoImplicit false

set_option maxRecDepth 10000
set_option maxHeartbeats 1000000
set_option linter.unusedSimpArgs false

theorem borrow_remainder_bound (N H : Nat) (hN : 0<N) (hH : H<16*N) :
 H-976*H/1024-1<N := by omega

theorem borrow_remainder_shape (N H : Nat) (hN : 0<N) (hH : H<16*N) :
 (H+(16*N-1-976*H/1024))%(16*N)=
  if H=0 then 16*N-1 else H-976*H/1024-1 := by
 by_cases hz : H=0
 · subst H
   simp only [Nat.mul_zero,Nat.zero_div,Nat.sub_zero,Nat.zero_add,if_pos rfl]
   exact Nat.mod_eq_of_lt (by omega)
 · rw [if_neg hz]
   have hc : 976*H/1024<H := by omega
   have he : H+(16*N-1-976*H/1024)=16*N+(H-976*H/1024-1) := by omega
   rw [he,Nat.add_mod,Nat.mod_self,Nat.zero_add,Nat.mod_mod]
   apply Nat.mod_eq_of_lt
   have hh:=borrow_remainder_bound N H hN hH
   omega

theorem borrow_remainder_high (N H : Nat) (hN : 0<N) (hH : H<16*N) :
 ((H+(16*N-1-976*H/1024))%(16*N))/N=if H=0 then 15 else 0 := by
 rw [borrow_remainder_shape N H hN hH]
 split_ifs with hz
 · apply Nat.div_eq_of_lt_le <;> omega
 · exact Nat.div_eq_of_lt (borrow_remainder_bound N H hN hH)

-- The four high sum bits being equal makes the next carry affine.









end ECDSAAdd.Entrant.HighBorrowArithmeticResearch

end

section
open ECDSAAdd ECDSAAdd.Entrant ECDSAAdd.Arithmetic
namespace ECDSAAdd.Entrant.UniformHighAdderResearch
set_option autoImplicit false

set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
attribute [local irreducible] ECDSAAdd.run

def affineMajority (a b cin an bn c : Wire) : Program :=
 [.CX an c,.CX bn c,.CX a c,.CX b c,.CX cin c]































end ECDSAAdd.Entrant.UniformHighAdderResearch

end

section
open ECDSAAdd ECDSAAdd.Entrant ECDSAAdd.Arithmetic
namespace ECDSAAdd.Entrant.FiniteUniformAdder4Research
open UniformHighAdderResearch MeasuredCodec5
set_option autoImplicit false

set_option maxRecDepth 20000
set_option maxHeartbeats 8000000
set_option linter.unusedSimpArgs false

def program : List Wire → List Wire → List Wire → Wire → Program
 | a::an::xs,b::bn::ys,c::cs,cin =>
   affineMajority a b cin an bn c ++ program (an::xs) (bn::ys) cs c ++
    eraseCarry a b cin c ++ [.CX a b,.CX cin b]
 | [a],[b],_,cin => [.CX a b,.CX cin b]
 | _,_,_,_ => []
def fast : Program := program [0,1,2,3] [4,5,6,7] [9,10,11] 8
def original : Program := addInPlace [0,1,2,3] [4,5,6,7] [9,10,11] 8
def uniform (x : Nat) : Bool :=
 let r:=(x%16+x/16%16+x/256%2)%16
 (r==0)||(r==15)

theorem finite : ∀x:Fin 512,uniform x.val=true →
 safe fast x.val=true ∧ safe original x.val=true ∧ bitRun fast x.val=bitRun original x.val := by
 decide +kernel

theorem modeled (x : Nat) (hx : x<512) (hu : uniform x=true) (m : List Bool) (ph : Bool) :
 run fast m ⟨ph,bitsOf x⟩=run original m ⟨ph,bitsOf x⟩ := by
 have f:=finite ⟨x,hx⟩ hu
 rw [run_sim,run_sim,sim_safe fast x f.1 m ph,sim_safe original x f.2.1 m ph,f.2.2]

theorem counts : toffoliCount fast=0 ∧ toffoliCount original=3 ∧
 measurementCount fast=3 ∧ measurementCount original=3 := by decide +kernel



end ECDSAAdd.Entrant.FiniteUniformAdder4Research

namespace ECDSAAdd.Entrant.FiniteUniformAdder4Research
open ECDSAAdd ECDSAAdd.Arithmetic MeasuredCodec5
set_option autoImplicit false

set_option maxRecDepth 20000
set_option maxHeartbeats 8000000
set_option linter.unusedSimpArgs false

theorem pack9_lt : ∀ b0 b1 b2 b3 b4 b5 b6 b7 b8 : Bool,
 pack10 b0 b1 b2 b3 b4 b5 b6 b7 b8 false<512 := by decide +kernel

theorem local_word12 (s : State) (hc : s.basis 9=false ∧ s.basis 10=false ∧ s.basis 11=false) :
 ∃x,x<512 ∧ ∀q∈Finset.range 12,s.basis q=bitsOf x q := by
 let x:=pack10 (s.basis 0) (s.basis 1) (s.basis 2) (s.basis 3) (s.basis 4)
  (s.basis 5) (s.basis 6) (s.basis 7) (s.basis 8) false
 have hx : x<512:=pack9_lt _ _ _ _ _ _ _ _ _
 refine ⟨x,hx,?_⟩
 intro q hq
 have hq' : q<12:=Finset.mem_range.mp hq
 by_cases lo : q<10
 · change s.basis q=x.testBit q
   rw [show x=pack10 (s.basis 0) (s.basis 1) (s.basis 2) (s.basis 3) (s.basis 4)
    (s.basis 5) (s.basis 6) (s.basis 7) (s.basis 8) false from rfl,pack10_bits _ _ _ _ _ _ _ _ _ _ q lo]
   interval_cases q <;> simp [raw,hc.1]
 · have hi : q=10 ∨ q=11:=by omega
   rcases hi with rfl|rfl
   · rw [hc.2.1];exact (Nat.testBit_eq_false_of_lt (by omega : x<2^10)).symm
   · rw [hc.2.2];exact (Nat.testBit_eq_false_of_lt (by omega : x<2^11)).symm

theorem input_values : ∀x:Fin 512,
 regValue [0,1,2,3] (bitsOf x.val)=x.val%16 ∧
 regValue [4,5,6,7] (bitsOf x.val)=x.val/16%16 ∧
 ((bitsOf x.val) 8).toNat=x.val/256%2 := by decide +kernel

theorem support : wires fast⊆Finset.range 12 ∧ wires original⊆Finset.range 12 := by decide +kernel

theorem run_eq (s : State) (m : List Bool)
 (hc : s.basis 9=false ∧ s.basis 10=false ∧ s.basis 11=false)
 (hu : (regValue [0,1,2,3] s.basis+regValue [4,5,6,7] s.basis+(s.basis 8).toNat)%16=0 ∨
       (regValue [0,1,2,3] s.basis+regValue [4,5,6,7] s.basis+(s.basis 8).toNat)%16=15) :
 run fast m s=run original m s := by
 obtain ⟨x,hx,hb⟩:=local_word12 s hc
 have vx:=input_values ⟨x,hx⟩
 have v0 : regValue [0,1,2,3] s.basis=x%16 :=
 by
  rw [←vx.1]
  exact regValue_congr _ _ _ (fun q hq=>hb q (by
   simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
   rcases hq with rfl|rfl|rfl|rfl <;>decide))
 have v1 : regValue [4,5,6,7] s.basis=x/16%16 := by
  rw [←vx.2.1]
  exact regValue_congr _ _ _ (fun q hq=>hb q (by
   simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
   rcases hq with rfl|rfl|rfl|rfl <;>decide))
 have v2 : (s.basis 8).toNat=x/256%2 := by rw [hb 8 (by decide)];exact vx.2.2
 have ux : uniform x=true := by
  rw [v0,v1,v2] at hu
  simpa only [uniform,Bool.or_eq_true,beq_iff_eq] using hu
 have eq:=modeled x hx ux m s.phase
 have a:=pool_run_agrees fast (Finset.range 12) support.1 m s ⟨s.phase,bitsOf x⟩ rfl hb
 have b:=pool_run_agrees original (Finset.range 12) support.2 m s ⟨s.phase,bitsOf x⟩ rfl hb
 apply State.extensionality
 · exact a.1.trans ((congrArg State.phase eq).trans b.1.symm)
 · funext q
   by_cases hq:q∈Finset.range 12
   · exact (a.2 q hq).trans ((congrArg (fun t:State=>t.basis q) eq).trans (b.2 q hq).symm)
   · have ea:=run_preserves_outside fast m s q (fun h=>hq (support.1 h))
     have eb:=run_preserves_outside original m s q (fun h=>hq (support.2 h))
     exact ea.trans eb.symm

end ECDSAAdd.Entrant.FiniteUniformAdder4Research

end

section
open ECDSAAdd ECDSAAdd.Entrant ECDSAAdd.Arithmetic
namespace ECDSAAdd.Entrant.PlacedUniformAdder4Research
open FiniteUniformAdder4Research
set_option autoImplicit false

set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false

def label (f : Fin 12→Wire) (q : Wire) : Wire := if h:q<12 then f ⟨q,h⟩ else q

theorem label_inj (f : Fin 12→Wire) (hf : Function.Injective f) :
 ∀a∈Finset.range 12,∀b∈Finset.range 12,label f a=label f b → a=b := by
 intro a ha b hb e
 have ha':=Finset.mem_range.mp ha
 have hb':=Finset.mem_range.mp hb
 have he : f ⟨a,ha'⟩=f ⟨b,hb'⟩:=by simpa only [label,dif_pos ha',dif_pos hb'] using e
 exact congrArg Fin.val (hf he)

def fastAt(f:Fin 12→Wire):Program:=renameProgram (label f) fast
def originalAt(f:Fin 12→Wire):Program:=renameProgram (label f) original

theorem originalAt_shape(f:Fin 12→Wire):originalAt f=
 addInPlace [f 0,f 1,f 2,f 3] [f 4,f 5,f 6,f 7] [f 9,f 10,f 11] (f 8):=by rfl

theorem run_eq(f:Fin 12→Wire)(hf:Function.Injective f)(s:State)(m:List Bool)
 (hc:s.basis (f 9)=false ∧ s.basis (f 10)=false ∧ s.basis (f 11)=false)
 (hu:(regValue [f 0,f 1,f 2,f 3] s.basis+
      regValue [f 4,f 5,f 6,f 7] s.basis+(s.basis (f 8)).toNat)%16=0 ∨
     (regValue [f 0,f 1,f 2,f 3] s.basis+
      regValue [f 4,f 5,f 6,f 7] s.basis+(s.basis (f 8)).toNat)%16=15):
 run (fastAt f) m s=run (originalAt f) m s:=by
 let t:State:=⟨s.phase,fun q=>s.basis (label f q)⟩
 have ht:t.basis 9=false ∧ t.basis 10=false ∧ t.basis 11=false:=hc
 have eq:=FiniteUniformAdder4Research.run_eq t m ht hu
 have a:=run_rename_pool (label f) (Finset.range 12) (label_inj f hf) fast support.1 m t s rfl (fun _ _=>rfl)
 have b:=run_rename_pool (label f) (Finset.range 12) (label_inj f hf) original support.2 m t s rfl (fun _ _=>rfl)
 have sa:wires (fastAt f)⊆(Finset.range 12).image (label f):=by
  rw [fastAt,renameProgram_support]
  exact Finset.image_mono (label f) support.1
 have sb:wires (originalAt f)⊆(Finset.range 12).image (label f):=by
  rw [originalAt,renameProgram_support]
  exact Finset.image_mono (label f) support.2
 apply State.extensionality
 · exact a.1.trans ((congrArg State.phase eq).trans b.1.symm)
 · funext q
   by_cases hq:q∈(Finset.range 12).image (label f)
   · obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp hq
     exact (a.2 i hi).trans ((congrArg (fun z:State=>z.basis i) eq).trans (b.2 i hi).symm)
   · have ea:=run_preserves_outside (fastAt f) m s q (fun h=>hq (sa h))
     have eb:=run_preserves_outside (originalAt f) m s q (fun h=>hq (sb h))
     exact ea.trans eb.symm

theorem counts(f:Fin 12→Wire):toffoliCount (fastAt f)=0 ∧ toffoliCount (originalAt f)=3 ∧
 measurementCount (fastAt f)=3 ∧ measurementCount (originalAt f)=3:=by
 simpa only [fastAt,originalAt,(renameProgram_counts _ _).1,(renameProgram_counts _ _).2] using FiniteUniformAdder4Research.counts


end ECDSAAdd.Entrant.PlacedUniformAdder4Research

end

section
open ECDSAAdd ECDSAAdd.Entrant ECDSAAdd.Arithmetic
namespace ECDSAAdd.Entrant.UniformAdderSpliceResearch
open PlacedUniformAdder4Research
set_option autoImplicit false

set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false
abbrev xs(f:Fin 12→Wire):List Wire:=[f 0,f 1,f 2,f 3]
abbrev ys(f:Fin 12→Wire):List Wire:=[f 4,f 5,f 6,f 7]
abbrev cs(f:Fin 12→Wire):List Wire:=[f 9,f 10,f 11]

theorem ports_nd(f:Fin 12→Wire)(hf:Function.Injective f):
 (f 8::(xs f++ys f++cs f)).Nodup:=by
 have nd:([8,0,1,2,3,4,5,6,7,9,10,11]:List (Fin 12)).Nodup:=by decide +kernel
 simpa only [List.map_cons,List.map_nil] using nd.map hf

theorem original_output(f:Fin 12→Wire)(hf:Function.Injective f)(s:State)(m:List Bool)
 (hc:∀q∈cs f,s.basis q=false):
 regValue (ys f) (run (originalAt f) m s).basis=
  (regValue (xs f) s.basis+regValue (ys f) s.basis+(s.basis (f 8)).toNat)%16:=by
 have h:=addInPlace_correct (xs f) (ys f) (cs f) (f 8) (ports_nd f hf) rfl rfl s m hc
 simpa only [originalAt_shape] using h.2.2

theorem replace(f:Fin 12→Wire)(hf:Function.Injective f)(pre post:Program)(s:State)(m:List Bool)
 (hm:measurementCount pre=0)
 (hc:∀q∈cs f,s.basis q=false)
 (fresh:∀q∈cs f,q∉wires pre)
 (away:∀q∈ys f,q∉wires post)
 (hu:regValue (ys f) (run (pre++originalAt f++post) [] s).basis=0 ∨
     regValue (ys f) (run (pre++originalAt f++post) [] s).basis=15):
 run (pre++fastAt f++post) m s=run (pre++originalAt f++post) m s:=by
 let u:=run pre [] s
 have cu:∀q∈cs f,u.basis q=false:=by
  intro q hq
  exact (run_preserves_outside pre [] s q (fresh q hq)).trans (hc q hq)
 have keep:regValue (ys f) (run (originalAt f) [] u).basis=
  regValue (ys f) (run (pre++originalAt f++post) [] s).basis:=by
  simp only [run_append,List.take_nil,List.drop_nil]
  apply regValue_congr
  intro q hq
  exact (run_preserves_outside post [] (run (originalAt f) [] u) q (away q hq)).symm
 have value:=original_output f hf u [] cu
 have ready:(regValue (xs f) u.basis+regValue (ys f) u.basis+(u.basis (f 8)).toNat)%16=0 ∨
  (regValue (xs f) u.basis+regValue (ys f) u.basis+(u.basis (f 8)).toNat)%16=15:=by
  rw [←value,keep]
  exact hu
 have ct:u.basis (f 9)=false ∧ u.basis (f 10)=false ∧ u.basis (f 11)=false:=
  ⟨cu _ (by simp),cu _ (by simp),cu _ (by simp)⟩
 have all:∀r:List Bool,run (fastAt f) r u=run (originalAt f) r u:=
  fun r=>PlacedUniformAdder4Research.run_eq f hf u r ct ready
 exact CodexKnownOnesTail.Helpers.run_mid_congr pre (fastAt f) (originalAt f) post m s hm
  ((PlacedUniformAdder4Research.counts f).2.2.1.trans (PlacedUniformAdder4Research.counts f).2.2.2.symm) all

end ECDSAAdd.Entrant.UniformAdderSpliceResearch

end

section
open ECDSAAdd ECDSAAdd.Arithmetic ECDSAAdd.Entrant
namespace ECDSAAdd.Entrant.HighConsumedInputsResearch
open InverseCarryDevelop ThirdSavedCarryDevelop ManyACarryDevelop
set_option autoImplicit false

set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
theorem inner_frame(k:Nat)(xs ys cs hs:List Wire)(cin:Wire)
 (hx:k+6≤xs.length)(hy:k+6≤ys.length)(hc:k+4≤cs.length)
 (hxy:xs.length=ys.length)(hcs:cs.length+1=ys.length)
 (hn:(cin::(xs++ys++cs)).Nodup)(nd:hs.Nodup)(len:hs.length=k)
 (fresh:∀h∈hs,h∉cin::(xs++ys++cs))
 (s:State)(m:List Bool)(hz:∀q∈cs,s.basis q=false)(hi:s.basis cin=false)
 (H C:Nat)(source:regValue xs s.basis=H)(target:regValue ys s.basis=C)
 (saved:hs.map s.basis=ReorderedCacheBits.values 4 k H C):
 run (ReorderedGenericCache.consumedAdd k xs ys cs hs cin) m (run (notRegister ys) [] s)=
 scatterState hs (List.replicate hs.length false)
  (run (mappedAdd (mappedRead xs false) ys cs cin) m (run (notRegister ys) [] s)):=by
 let u:=run (notRegister ys) [] s
 let v:=run (carryPrefix 4 xs ys cs cin) [] u
 have notM:measurementCount (notRegister ys)=0:=(notRegister_counts ys).2
 have offNot:∀h∈hs,h∉wires (notRegister ys):=by
  intro h hh bad
  rw [notRegister_wires] at bad
  exact fresh h hh (by simp only [List.mem_cons,List.mem_append];exact Or.inr (Or.inl (Or.inr (List.mem_toFinset.mp bad))))
 have untouched(h:Wire)(hh:h∈hs):v.basis h=s.basis h:=by
  have bankOff:h∉cs.take 4:=by
   intro bad
   exact fresh h hh (by simp only [List.mem_cons,List.mem_append];exact Or.inr (Or.inr (List.mem_of_mem_take bad)))
  exact (carryPrefix_preserves 4 xs ys cs cin hn u [] h bankOff).trans
   (run_preserves_outside (notRegister ys) [] s h (offNot h hh))
 have ndc:cs.Nodup:=(List.nodup_append'.mp (List.nodup_cons.mp hn).2).2.1
 have dis:=List.disjoint_take_drop ndc (show 4≤4 by omega)
 have cys:∀q∈cs,q∉ys:=by
  intro q hq bad
  exact List.disjoint_left.mp (List.nodup_append'.mp (List.nodup_cons.mp hn).2).2.2
   (List.mem_append_right _ bad) hq
 have zero:∀q∈(cs.drop 4).take k,v.basis q=false:=by
  intro q hq
  have hdrop:=List.mem_of_mem_take hq
  have b:=List.mem_of_mem_drop hdrop
  have outside:q∉cs.take 4:=fun bad=>List.disjoint_left.mp dis bad hdrop
  change (run (carryPrefix 4 xs ys cs cin) [] u).basis q=false
  rw [carryPrefix_preserves 4 xs ys cs cin hn u [] q outside]
  change (run (notRegister ys) [] s).basis q=false
  rw [run_preserves_outside (notRegister ys) [] s q (by simpa only [notRegister_wires,List.mem_toFinset] using cys q b)]
  exact hz q b
 have vals:=ReorderedCacheBits.inverse_values 4 k H C xs ys cs cin s (by omega) (by omega) (by omega) hn hz hi source target
 have split:=prefix_compose 4 k xs ys cs cin (by omega) (by omega) (by omega)
 have valsAfter:((cs.drop 4).take k).map (run (prefixAfter 4 k xs ys cs cin) [] v).basis=
  ReorderedCacheBits.values 4 k H C:=by
  simpa only [subPreN,split,run_append,notM,carryPrefix_measurements,List.take_zero,List.drop_zero,u,v,prefixAfter] using vals
 have savedV:hs.map v.basis=((cs.drop 4).take k).map (run (prefixAfter 4 k xs ys cs cin) [] v).basis:=by
  have unchanged:hs.map v.basis=hs.map s.basis:=List.map_congr_left untouched
  exact unchanged.trans (saved.trans valsAfter.symm)
 have splitAdd:=mappedAdd_split (4+k) xs ys cs cin (by omega) (by omega) (by omega)
 have suffixOff:∀h∈hs,h∉wires (mappedSuffix (4+k) xs ys cs cin):=by
  intro h hh bad
  have all: h∉wires (mappedAdd (mappedRead xs false) ys cs cin):=by
   rw [MixedLiteralAdderDevelop.read_add_eq]
   intro hit
   rw [addInPlace_wires xs ys cs cin hxy hcs] at hit
   exact fresh h hh (List.mem_toFinset.mp hit)
  apply all
  rw [splitAdd,wires_append]
  exact Finset.mem_union_right _ bad
 exact ReorderedGenericCache.consumedAdd_frame k xs ys cs hs cin hx hy hc hn nd len
  (fun h hh bad=>fresh h hh (by simp only [List.mem_cons,List.mem_append];exact Or.inr (Or.inr (List.mem_of_mem_drop (List.mem_of_mem_take bad)))))
  suffixOff u m zero savedV

theorem inner_value(k:Nat)(xs ys cs hs:List Wire)(cin:Wire)
 (hx:k+6≤xs.length)(hy:k+6≤ys.length)(hc:k+4≤cs.length)
 (hxy:xs.length=ys.length)(hcs:cs.length+1=ys.length)
 (hn:(cin::(xs++ys++cs)).Nodup)(nd:hs.Nodup)(len:hs.length=k)
 (fresh:∀h∈hs,h∉cin::(xs++ys++cs))
 (s:State)(m:List Bool)(hz:∀q∈cs,s.basis q=false)(hi:s.basis cin=false)
 (H C:Nat)(source:regValue xs s.basis=H)(target:regValue ys s.basis=C)
 (saved:hs.map s.basis=ReorderedCacheBits.values 4 k H C):
 regValue ys (run (ReorderedGenericCache.consumedAdd k xs ys cs hs cin) m (run (notRegister ys) [] s)).basis=
 (H+(2^ys.length-1-C))%2^ys.length:=by
 let u:=run (notRegister ys) [] s
 have cnt:=List.nodup_iff_count_le_one.mp hn
 have ynd:ys.Nodup:=by
  apply List.nodup_iff_count_le_one.mpr
  intro q
  have h:=cnt q
  simp only [List.count_cons,List.count_append] at h
  omega
 have away:∀q∈cin::(xs++cs),q∉ys:=by
  intro q hq bad
  have a:=List.count_pos_iff.mpr hq
  have b:=List.count_pos_iff.mpr bad
  have h:=cnt q
  simp only [List.count_cons,List.count_append] at h a
  omega
 have off(q:Wire)(hq:q∈cin::(xs++cs)):q∉wires (notRegister ys):=by
  simpa only [notRegister_wires,List.mem_toFinset] using away q hq
 have zu:∀q∈cs,u.basis q=false:=by
  intro q hq
  exact (run_preserves_outside (notRegister ys) [] s q (off q (by simp [hq]))).trans (hz q hq)
 have iu:u.basis cin=false:=
  (run_preserves_outside (notRegister ys) [] s cin (off cin (by simp))).trans hi
 have xu:regValue xs u.basis=H:=by
  have e:regValue xs u.basis=regValue xs s.basis:=regValue_congr xs _ _
   (fun q hq=>run_preserves_outside (notRegister ys) [] s q (off q (by simp [hq])))
  exact e.trans source
 have yu:regValue ys u.basis=2^ys.length-1-C:=
  (notRegister_spec ys ynd C) s [] target |>.2
 have fr:=inner_frame k xs ys cs hs cin hx hy hc hxy hcs hn nd len fresh s m hz hi H C source target saved
 rw [MixedLiteralAdderDevelop.read_add_eq] at fr
 have out:=addInPlace_correct xs ys cs cin hn hxy hcs u m zu
 have value:regValue ys (run (ReorderedGenericCache.consumedAdd k xs ys cs hs cin) m u).basis=
  regValue ys (run (addInPlace xs ys cs cin) m u).basis:=by
  rw [fr]
  exact regValue_congr ys _ _ (fun q hq=>scatter_outside hs (List.replicate hs.length false) _ q (by
   intro bad
   exact fresh q bad (by simp only [List.mem_cons,List.mem_append];tauto)))
 calc
  _=regValue ys (run (addInPlace xs ys cs cin) m u).basis:=value
  _=(H+(2^ys.length-1-C))%2^ys.length:=by
   rw [out.2.2,xu,yu,iu,Bool.toNat_false,Nat.add_zero]



end ECDSAAdd.Entrant.HighConsumedInputsResearch

end

section
open ECDSAAdd ECDSAAdd.Arithmetic ECDSAAdd.Entrant
set_option autoImplicit false

set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option linter.unusedSimpArgs false

namespace ECDSAAdd.Entrant.HighConsumedStreamResearch
theorem untouched(P:Program)(q:Wire)(h:C163Touch.touched P q=false):q∉wires P:=by
 intro bad
 have e:=(C163Touch.touched_spec P q).mpr bad
 rw [h] at e
 contradiction
end ECDSAAdd.Entrant.HighConsumedStreamResearch

namespace ECDSAAdd.Entrant.HighConsumedAResearch
abbrev xs:List Wire:=ReorderedAFixed.src
abbrev ys:List Wire:=(ReorderedAFixed.acc.take 138).drop 10
abbrev cs:List Wire:=ReorderedAFixed.bank.take 127
abbrev hs:List Wire:=(ReorderedAFixed.hosts++[4757,4758,4759])
abbrev cin:Wire:=ReorderedAFixed.L.core.cin
def ports:Fin 12→Wire:=![4367,4368,4369,4370,4635,4636,4637,4638,4496,4497,4498,4499]
def old:Program:=ReorderedGenericCache.consumedAdd 106 xs ys cs hs cin
def pre:Program:=old.take 320
def post:Program:=old.drop 349
def fast:Program:=pre++PlacedUniformAdder4Research.fastAt ports++post

theorem ports_inj:Function.Injective ports:=by decide +kernel

theorem window:(old.drop 320).take 29=PlacedUniformAdder4Research.originalAt ports:=by decide +kernel

theorem shape:old=pre++PlacedUniformAdder4Research.originalAt ports++post:=by
 rw [pre,post,←window,←List.take_add]
 exact (List.take_append_drop 349 old).symm













theorem toffoli:toffoliCount fast+3=toffoliCount old:=by
 have h:=congrArg toffoliCount shape
 have q:=PlacedUniformAdder4Research.counts ports
 simp only [toffoliCount_append] at h
 have g:toffoliCount fast=toffoliCount pre+toffoliCount (PlacedUniformAdder4Research.fastAt ports)+toffoliCount post:=by
  simp only [fast,toffoliCount_append]
 omega

theorem measurements:measurementCount fast=measurementCount old:=by
 have h:=congrArg measurementCount shape
 have q:=PlacedUniformAdder4Research.counts ports
 simp only [measurementCount_append] at h
 have g:measurementCount fast=measurementCount pre+measurementCount (PlacedUniformAdder4Research.fastAt ports)+measurementCount post:=by
  simp only [fast,measurementCount_append]
 omega


end ECDSAAdd.Entrant.HighConsumedAResearch

namespace ECDSAAdd.Entrant.HighConsumedCResearch
abbrev xs:List Wire:=C163Low4Middle.src
abbrev ys:List Wire:=(C163Low4Middle.ga.take 140).drop 10
abbrev cs:List Wire:=C163Low4Middle.bank.take 129
abbrev hs:List Wire:=(ReorderedCFixed.hosts++[4757,4758,4759])
abbrev cin:Wire:=C163Low4Middle.L.core.cin
def ports:Fin 12→Wire:=![4369,4370,4371,4372,4637,4638,4639,4640,4498,4499,4500,4764]
def old:Program:=ReorderedGenericCache.consumedAdd 102 xs ys cs hs cin
def pre:Program:=old.take 348
def post:Program:=old.drop 377
def fast:Program:=pre++PlacedUniformAdder4Research.fastAt ports++post

theorem ports_inj:Function.Injective ports:=by decide +kernel

theorem window:(old.drop 348).take 29=PlacedUniformAdder4Research.originalAt ports:=by decide +kernel

theorem shape:old=pre++PlacedUniformAdder4Research.originalAt ports++post:=by
 rw [pre,post,←window,←List.take_add]
 exact (List.take_append_drop 377 old).symm













theorem toffoli:toffoliCount fast+3=toffoliCount old:=by
 have h:=congrArg toffoliCount shape
 have q:=PlacedUniformAdder4Research.counts ports
 simp only [toffoliCount_append] at h
 have g:toffoliCount fast=toffoliCount pre+toffoliCount (PlacedUniformAdder4Research.fastAt ports)+toffoliCount post:=by
  simp only [fast,toffoliCount_append]
 omega

theorem measurements:measurementCount fast=measurementCount old:=by
 have h:=congrArg measurementCount shape
 have q:=PlacedUniformAdder4Research.counts ports
 simp only [measurementCount_append] at h
 have g:measurementCount fast=measurementCount pre+measurementCount (PlacedUniformAdder4Research.fastAt ports)+measurementCount post:=by
  simp only [fast,measurementCount_append]
 omega


end ECDSAAdd.Entrant.HighConsumedCResearch

end

section
open ECDSAAdd ECDSAAdd.Arithmetic ECDSAAdd.Entrant
set_option autoImplicit false

set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace ECDSAAdd.Entrant.HighConsumedAResearch
open InverseCarryDevelop ThirdSavedCarryDevelop ManyACarryDevelop
































































def sub:Program:=notRegister ys++fast++notRegister ys

theorem sub_measurements:measurementCount sub=measurementCount (ReorderedConsumedSub.consumed 106 xs ys cs hs cin):=by
 simp only [sub,ReorderedConsumedSub.consumed,measurementCount_append,measurements,old]















end ECDSAAdd.Entrant.HighConsumedAResearch

namespace ECDSAAdd.Entrant.HighConsumedCResearch
open InverseCarryDevelop ThirdSavedCarryDevelop ManyACarryDevelop
































































def sub:Program:=notRegister ys++fast++notRegister ys

theorem sub_measurements:measurementCount sub=measurementCount (ReorderedConsumedSub.consumed 102 xs ys cs hs cin):=by
 simp only [sub,ReorderedConsumedSub.consumed,measurementCount_append,measurements,old]















end ECDSAAdd.Entrant.HighConsumedCResearch

end

-- Verified relocation of the A cache prefix through physicality.
section

end

-- C foundations retain their original declaration order.
section
-- Verified component RelocatedKnownC
section
open ECDSAAdd ECDSAAdd.Entrant
namespace ECDSAAdd.Entrant.GhostRelocatedKnown
open Arithmetic InverseCarryDevelop
set_option autoImplicit false

set_option maxRecDepth 100000
set_option maxHeartbeats 50000000
set_option linter.unusedSimpArgs false
attribute [local irreducible] ECDSAAdd.run ECDSAAdd.wires A161Low4FixedFold.checked C163Low4Middle.bankChecked
 ECDSAAdd.toffoliCount ECDSAAdd.measurementCount RelocateThreeGhosts.program RelocateThreeGhosts.first RelocateThreeGhosts.second ClearCopyBorrow.program ClearXorBorrow.program
namespace C



abbrev original:Program:=KnownCMidStaged.body
def program:Program:=RelocateThreeGhosts.program ports original


















































end C
end ECDSAAdd.Entrant.GhostRelocatedKnown

namespace ECDSAAdd.Entrant.GhostRelocatedKnown
attribute [local irreducible] ECDSAAdd.wires ECDSAAdd.toffoliCount ECDSAAdd.measurementCount RelocateThreeGhosts.program
namespace C
theorem counts:toffoliCount program=toffoliCount original ∧ measurementCount program=measurementCount original:=RelocateThreeGhosts.counts ports original






end C
end ECDSAAdd.Entrant.GhostRelocatedKnown

end

-- Verified component Ghost3CacheCSetup
section
open ECDSAAdd ECDSAAdd.Entrant
namespace ECDSAAdd.Entrant.Ghost3CacheC
open Arithmetic ReorderedCFixed C163Low4Middle InverseCarryDevelop
set_option autoImplicit false

set_option maxRecDepth 100000
set_option maxHeartbeats 50000000
set_option linter.unusedSimpArgs false
def spares:List Wire:=[4757,4758,4759]

def viewPerm:Wire→Wire:=fun q=>Equiv.swap 4757 100000 (Equiv.swap 4758 100001 (Equiv.swap 4759 100002 q))
def viewAcc:List Wire:=ga.map viewPerm
def hosts : List Wire := ReorderedCFixed.hosts++spares

theorem geometry : hosts.Nodup ∧ hosts.length=102 ∧ viewAcc.length=163 ∧
 (∀h∈hosts,h∉L.core.cin::(src++viewAcc++pad++bank)):=by decide +kernel






















end ECDSAAdd.Entrant.Ghost3CacheC

end

-- Verified component Ghost3CacheCState
section
open ECDSAAdd ECDSAAdd.Entrant
namespace ECDSAAdd.Entrant.Ghost3CacheC
open Arithmetic ReorderedCFixed C163Low4Middle InverseCarryDevelop ControlledBorrowResearch
set_option autoImplicit false

set_option maxRecDepth 100000
set_option maxHeartbeats 50000000
set_option linter.unusedSimpArgs false
attribute [local irreducible] ECDSAAdd.run


































































end ECDSAAdd.Entrant.Ghost3CacheC

end

-- Verified component Ghost3CacheCPlainSupport
section
open ECDSAAdd ECDSAAdd.Entrant
namespace ECDSAAdd.Entrant.Ghost3CacheC
open Arithmetic ReorderedCFixed C163Low4Middle InverseCarryDevelop
set_option autoImplicit false

set_option maxRecDepth 100000
set_option maxHeartbeats 50000000
set_option linter.unusedSimpArgs false
attribute [local irreducible] ECDSAAdd.wires List.toFinset





















































end ECDSAAdd.Entrant.Ghost3CacheC

end

-- Verified component Ghost3CacheCCachedSupport
section
open ECDSAAdd ECDSAAdd.Entrant
namespace ECDSAAdd.Entrant.Ghost3CacheC
open Arithmetic ReorderedCFixed C163Low4Middle InverseCarryDevelop
set_option autoImplicit false

set_option maxRecDepth 100000
set_option maxHeartbeats 50000000
set_option linter.unusedSimpArgs false
attribute [local irreducible] ECDSAAdd.wires List.toFinset




















































end ECDSAAdd.Entrant.Ghost3CacheC

end

-- Verified component Ghost3CacheCPrograms
section
open ECDSAAdd ECDSAAdd.Entrant
namespace ECDSAAdd.Entrant.Ghost3CacheC
open Arithmetic ReorderedCFixed C163Low4Middle InverseCarryDevelop ThirdSavedCarryDevelop ManyACarryDevelop FourthASavedCarryDevelop ControlledBorrowResearch
set_option autoImplicit false

set_option maxRecDepth 100000
set_option maxHeartbeats 50000000
set_option linter.unusedSimpArgs false
attribute [local irreducible] ECDSAAdd.run ECDSAAdd.wires

def build:Program:=ReorderedCBuild.build 102 ga pad bank L.core.cin src hosts
def unbuild:Program:=ReorderedCUnbuild.unbuild 102 ga pad bank L.core.cin src hosts
abbrev middle:Program:=GhostRelocatedKnown.C.program







































































end ECDSAAdd.Entrant.Ghost3CacheC

end

-- Verified component Ghost3CacheCLoop
section
open ECDSAAdd ECDSAAdd.Entrant
namespace ECDSAAdd.Entrant.Ghost3CacheC
open Arithmetic ReorderedCFixed C163Low4Middle InverseCarryDevelop ControlledBorrowResearch
set_option autoImplicit false

set_option maxRecDepth 100000
set_option maxHeartbeats 50000000
set_option linter.unusedSimpArgs false
attribute [local irreducible] ECDSAAdd.run ECDSAAdd.wires A161Low4FixedFold.checked C163Low4Middle.bankChecked
 ReorderedCPlain.build ReorderedCPlain.unbuild ReorderedCBuild.build ReorderedCUnbuild.unbuild
 RelocateThreeGhosts.program

def loop:Program:=build++middle++unbuild

















































































end ECDSAAdd.Entrant.Ghost3CacheC

end

-- Verified component Ghost3CacheCMiddleFrames
section
open ECDSAAdd ECDSAAdd.Entrant
namespace ECDSAAdd.Entrant.Ghost3CacheC
open Arithmetic ReorderedCFixed C163Low4Middle InverseCarryDevelop
set_option autoImplicit false

set_option maxRecDepth 100000
set_option maxHeartbeats 50000000
set_option linter.unusedSimpArgs false
attribute [local irreducible] ECDSAAdd.run ECDSAAdd.wires A161Low4FixedFold.checked C163Low4Middle.bankChecked

theorem plain_ready(s:State)(m:List Bool)
 (hz:∀q∈pad,s.basis q=false)(hb:∀q∈bank,s.basis q=false)(hi:s.basis L.core.cin=false)(ha:regValue ga s.basis=0):
 WReady ga pad bank L.core.cin src (regValue src s.basis) (run (ReorderedCPlain.build ga pad bank L.core.cin src) m s):=by
 have f:=ReorderedCPlain.build_triple ga pad bank L.core.cin src lengths.1 lengths.2.2.2 fits s.basis hz hb hi s m ⟨ha,fun _ _=>rfl⟩
 have away:∀q∈src++pad++bank++[L.core.cin],q∉ga:=by decide +kernel
 refine ⟨f.2.1,?_,?_,?_,?_⟩
 · exact regValue_congr _ _ _ (fun q hq=>f.2.2 q (away q (by simp [hq])))
 · intro q hq
   exact (f.2.2 q (away q (by simp [hq]))).trans (hz q hq)
 · intro q hq
   exact (f.2.2 q (away q (by simp [hq]))).trans (hb q hq)
 · exact (f.2.2 _ (away _ (by simp))).trans hi




























end ECDSAAdd.Entrant.Ghost3CacheC

end

-- Verified component Ghost3CacheCFrame
section
open ECDSAAdd ECDSAAdd.Entrant
namespace ECDSAAdd.Entrant.Ghost3CacheC
open Arithmetic Arithmetic.CuccaroStreamedSquareWideLayout ReorderedCFixed C163Low4Middle
 InverseCarryDevelop ThirdSavedCarryDevelop ManyACarryDevelop
set_option autoImplicit false

set_option maxRecDepth 100000
set_option maxHeartbeats 50000000
set_option linter.unusedSimpArgs false
attribute [local irreducible] ECDSAAdd.run ECDSAAdd.wires C163Low4Middle.bankChecked C163Low4Middle.specialChecked


























































































end ECDSAAdd.Entrant.Ghost3CacheC

end

-- Verified component Ghost3KnownC
section
open ECDSAAdd ECDSAAdd.Entrant
namespace ECDSAAdd.Entrant.Ghost3KnownC
open Arithmetic Arithmetic.CuccaroStreamedSquareWideLayout ReorderedCFixed C163Low4Middle C163Low4Ghost ControlLoan1589BFFold InverseCarryDevelop ThirdSavedCarryDevelop
set_option autoImplicit false

set_option maxRecDepth 100000
set_option maxHeartbeats 50000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
attribute [local irreducible] ECDSAAdd.run ECDSAAdd.wires

abbrev hosts:=Ghost3CacheC.hosts
abbrev loop:=Ghost3CacheC.loop













def rawBody:Program:=C163Low4Body.bodyProgram L loop



















def body:Program:=rawBody++ReorderedRecordPadding.program 4 L.core.cin














end ECDSAAdd.Entrant.Ghost3KnownC

end

-- Verified component Ghost3SignC
section
open ECDSAAdd ECDSAAdd.Entrant
namespace ECDSAAdd.Entrant.Ghost3SignC
open Arithmetic Arithmetic.CuccaroStreamedSquareWideLayout ReorderedCFixed C163Low4Middle C163Low4Ghost
 ControlLoan1589BFFold InverseCarryDevelop ThirdSavedCarryDevelop
set_option autoImplicit false
set_option linter.unusedVariables false

set_option maxRecDepth 100000
set_option maxHeartbeats 50000000
set_option linter.unusedSimpArgs false
attribute [local irreducible] ECDSAAdd.run ECDSAAdd.wires
abbrev hosts:=Ghost3CacheC.hosts


def suffix:Program:=ReorderedGenericCache.cachedAdd 102 src ((ga.take 140).drop 10) (bank.take 129) hosts L.core.cin++
 C163Carry.buildPost ga pad bank L.core.cin src++Ghost3CacheC.middle++
 ReorderedCUnbuild.unbuild 102 ga pad bank L.core.cin src hosts

def loop:Program:=SignCHead.head++suffix










































def rawBody:Program:=C163Low4Body.bodyProgram L loop



















def body:Program:=rawBody++ReorderedRecordPadding.program 7 L.core.cin















end ECDSAAdd.Entrant.Ghost3SignC

end

-- Verified component Ghost3CCounts
section
open ECDSAAdd ECDSAAdd.Entrant
namespace ECDSAAdd.Entrant.Ghost3CCounts
open Arithmetic Arithmetic.CuccaroStreamedSquareWideLayout InverseCarryDevelop ThirdSavedCarryDevelop
 ManyACarryDevelop C163Low4Middle ControlLoan1589BFFold
set_option autoImplicit false

set_option maxHeartbeats 50000000
set_option maxRecDepth 100000
attribute [local irreducible] ECDSAAdd.toffoliCount ECDSAAdd.measurementCount
abbrev hosts:=Ghost3CacheC.hosts

theorem cache_counts:
 toffoliCount (ReorderedGenericCache.cachedAdd 102 src ((ga.take 140).drop 10) (bank.take 129) hosts L.core.cin)=129 ∧
 measurementCount (ReorderedGenericCache.cachedAdd 102 src ((ga.take 140).drop 10) (bank.take 129) hosts L.core.cin)=129 ∧
 toffoliCount (ReorderedGenericCache.consumedAdd 102 src ((ga.take 140).drop 10) (bank.take 129) hosts L.core.cin)=27 ∧
 measurementCount (ReorderedGenericCache.consumedAdd 102 src ((ga.take 140).drop 10) (bank.take 129) hosts L.core.cin)=129:=by
 have old:=addInPlace_counts src ((ga.take 140).drop 10) (bank.take 129) L.core.cin (by decide) (by decide)
 rw [←MixedLiteralAdderDevelop.read_add_eq] at old
 have bal:=ReorderedGenericCache.count_balance 102 src ((ga.take 140).drop 10) (bank.take 129) hosts L.core.cin
  (by decide) (by decide) (by decide)
 change toffoliCount (mappedAdd (mappedRead src false) ((ga.take 140).drop 10) (bank.take 129) L.core.cin)=129 ∧
  measurementCount (mappedAdd (mappedRead src false) ((ga.take 140).drop 10) (bank.take 129) L.core.cin)=129 at old
 omega

theorem pieces:
 toffoliCount (ReorderedCBuild.build 102 ga pad bank L.core.cin src hosts)=392 ∧
 measurementCount (ReorderedCBuild.build 102 ga pad bank L.core.cin src hosts)=392 ∧
 toffoliCount (ReorderedCUnbuild.unbuild 102 ga pad bank L.core.cin src hosts)=134 ∧
 measurementCount (ReorderedCUnbuild.unbuild 102 ga pad bank L.core.cin src hosts)=392:=by
 have f6:=Acc.fits_prefix ga pad bank L.core.cin 163 140 (Acc.earlyTerm src true 6)
  (by decide) (fits _ (C163NarrowAcc.terms_mem src).2.2.1) (by decide)
 have f32:=Acc.fits_prefix ga pad bank L.core.cin 163 163 (Acc.earlyTerm src false 32)
  (by decide) (fits _ (C163NarrowAcc.terms_mem src).2.2.2) (by decide)
 have seed:=Acc.seed_counts ga pad bank L.core.cin 163 (Acc.earlyTerm src false 4)
  lengths.1 (fits _ (C163NarrowAcc.terms_mem src).1).toFitsLen
 have sub:=Acc.op_counts (ga.take 140) pad bank L.core.cin 140 true (Acc.earlyTerm src true 6) (by decide) f6.toFitsLen
 have top:=Acc.op_counts (ga.take 163) pad bank L.core.cin 163 false (Acc.earlyTerm src false 32) (by decide) f32.toFitsLen
 have preInv:=CodexNarrowTailResource.accSub_counts 108 (ga.take 163) pad bank L.core.cin 163 (Acc.earlyTerm src false 32)
  (by decide) f32.toFitsLen (by decide)
 have tail:=ReorderedKnownTail.counts src pad ((ga.take 140).drop 6) (bank.take 133) L.core.cin
  (by decide) (by decide) (by decide) (by decide)
 have notC:=notRegister_counts ((ga.take 140).drop 10)
 have cache:=cache_counts
 change toffoliCount (ReorderedCTail.tail ga pad bank L.core.cin src)=0 ∧
  measurementCount (ReorderedCTail.tail ga pad bank L.core.cin src)=133 at tail
 change toffoliCount (Acc.op (ga.take 140) pad bank L.core.cin 140 true (Acc.earlyTerm src true 6))=133 ∧
  measurementCount (Acc.op (ga.take 140) pad bank L.core.cin 140 true (Acc.earlyTerm src true 6))=133 at sub
 change toffoliCount (Acc.op (ga.take 163) pad bank L.core.cin 163 false (Acc.earlyTerm src false 32))=130 ∧
  measurementCount (Acc.op (ga.take 163) pad bank L.core.cin 163 false (Acc.earlyTerm src false 32))=130 at top
 change toffoliCount (CodexKnownOnesTail.accSub 108 (ga.take 163) pad bank L.core.cin 163 (Acc.earlyTerm src false 32))=107 ∧
  measurementCount (CodexKnownOnesTail.accSub 108 (ga.take 163) pad bank L.core.cin 163 (Acc.earlyTerm src false 32))=130 at preInv
 simp only [ReorderedCBuild.build,ReorderedCHead.head,C163Carry.buildPost,
  ReorderedCUnbuild.unbuild,ReorderedCUnbuild.after,ReorderedConsumedSub.consumed,C163Carry.unbuildPre,
  toffoliCount_append,measurementCount_append]
 omega


end ECDSAAdd.Entrant.Ghost3CCounts

end

-- Verified component Ghost3CPhysical
section
open ECDSAAdd ECDSAAdd.Entrant
namespace ECDSAAdd.Entrant.Ghost3CPhysical
open Arithmetic Arithmetic.CuccaroStreamedSquareWideLayout InverseCarryDevelop ThirdSavedCarryDevelop
 ManyACarryDevelop C163Low4Middle
set_option autoImplicit false

set_option maxHeartbeats 100000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false
attribute [local irreducible] ECDSAAdd.wires specialChecked bankChecked
abbrev hosts:=Ghost3CacheC.hosts

theorem body_physical:GatePhysical Ghost3KnownC.body:=by
 have f6:=ReorderedAcc.fits_prefix ga pad bank L.core.cin 163 140 (Acc.earlyTerm src true 6)
  (by decide) (fits _ (C163NarrowAcc.terms_mem src).2.2.1) (by decide) (by decide)
 have subP:=ReorderedPhysical.op (ga.take 140) pad bank L.core.cin 140 true (Acc.earlyTerm src true 6) f6
 have seedP:GatePhysical (Acc.seedOp ga pad 163 (Acc.earlyTerm src false 4)):=by
  have nd:=Acc.fits_nodup ga pad bank L.core.cin 163 (Acc.earlyTerm src false 4)
   (fits _ (C163NarrowAcc.terms_mem src).1)
  exact copyRegister_physical none _ _
   ((List.nodup_cons.mp nd).2.sublist (List.sublist_append_left _ _)) (by simp)
 have topP:=Acc.op_prefix_physical ga pad bank L.core.cin 163 163 (Acc.earlyTerm src false 32)
  (by decide) (fits _ (C163NarrowAcc.terms_mem src).2.2.2) (by decide) false
 have nd:(L.core.cin::(src++(ga.take 140).drop 10++bank.take 129)).Nodup:=by decide +kernel
 have cacheP:=ReorderedPhysical.cached 102 src ((ga.take 140).drop 10) (bank.take 129) hosts L.core.cin
  (by decide) (by decide) (by decide) nd (by
   intro h hh bad
   exact (by decide +kernel : ∀h∈hosts,h∉bank) h hh (List.mem_of_mem_take bad))
 have buildP:GatePhysical (ReorderedCBuild.build 102 ga pad bank L.core.cin src hosts):=by
  simp only [ReorderedCBuild.build,ReorderedCHead.head,C163Carry.buildPost,gatePhysical_append]
  exact ⟨⟨⟨seedP,subP⟩,cacheP.1⟩,topP⟩
 have notP:=notRegister_physical ((ga.take 140).drop 10)
 have inverseP:GatePhysical (ReorderedConsumedSub.consumed 102 src ((ga.take 140).drop 10) (bank.take 129) hosts L.core.cin):=by
  simp only [ReorderedConsumedSub.consumed,gatePhysical_append]
  exact ⟨⟨notP,cacheP.2⟩,notP⟩
 have tailP:GatePhysical (ReorderedCTail.tail ga pad bank L.core.cin src):=by
  apply KnownOutputAdder.program_physical (mappedRead (src++pad.take 4) false) (ReorderedKnownTail.desired src)
   ((ga.take 140).drop 6) (bank.take 133) L.core.cin
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
 have oldInv:=C163SourceAdd.unbuild_physical ga pad bank L.core.cin src lengths.1 lengths.2.2.2 fits
 simp only [C163SourceAdd.unbuild,gatePhysical_append] at oldInv
 have preInv:GatePhysical (C163Carry.unbuildPre ga pad bank L.core.cin src):=oldInv.1.1.1
 have unbuildP:GatePhysical (ReorderedCUnbuild.unbuild 102 ga pad bank L.core.cin src hosts):=by
  simp only [ReorderedCUnbuild.unbuild,ReorderedCUnbuild.after,gatePhysical_append]
  exact ⟨⟨preInv,inverseP⟩,⟨tailP,seedP⟩⟩
 have old:=C163Low4Middle.body_physical
 simp only [C163Low4Middle.body,C163Low4Body.bodyProgram,C163Low4Middle.loop,gatePhysical_append] at old
 have midOld:GatePhysical KnownCMidStaged.body:=by
  unfold GatePhysical
  intro i hi
  exact old.2.1.2 i ((KnownSparseFold.Cert.sublist _ _ _ _ _ KnownCMidStaged.cert).subset hi)
 have midP:GatePhysical Ghost3CacheC.middle:=
  RelocateResources.physical GhostRelocatedKnown.ports GhostRelocatedKnown.ports_inj KnownCMidStaged.body midOld
 simp only [Ghost3KnownC.body,Ghost3KnownC.rawBody,C163Low4Body.bodyProgram,Ghost3KnownC.loop,Ghost3CacheC.loop,Ghost3CacheC.build,Ghost3CacheC.unbuild,gatePhysical_append]
 exact ⟨⟨old.1,⟨⟨buildP,midP⟩,unbuildP⟩⟩,ReorderedPhysical.padding 4 L.core.cin⟩



end ECDSAAdd.Entrant.Ghost3CPhysical

end

-- Verified component Ghost3CBalance
section
open ECDSAAdd ECDSAAdd.Entrant
namespace ECDSAAdd.Entrant.Ghost3CBalance
open Arithmetic Arithmetic.CuccaroStreamedSquareWideLayout ReorderedCFixed C163Low4Middle Challenge
set_option autoImplicit false

set_option maxRecDepth 100000
set_option maxHeartbeats 50000000
set_option linter.unusedSimpArgs false
attribute [local irreducible] ECDSAAdd.toffoliCount ECDSAAdd.measurementCount Challenge.gateSlots

theorem counts:toffoliCount Ghost3SignC.body+3=toffoliCount SignKnownC.body ∧
 measurementCount Ghost3SignC.body=measurementCount SignKnownC.body:=by
 have nc:=Ghost3CCounts.cache_counts
 have oc:=ReorderedCCounts.cache_counts
 have np:=Ghost3CCounts.pieces
 have op:=ReorderedCCounts.pieces
 have mid:=GhostRelocatedKnown.C.counts
 change toffoliCount GhostRelocatedKnown.C.program=toffoliCount KnownCMidStaged.body ∧
  measurementCount GhostRelocatedKnown.C.program=measurementCount KnownCMidStaged.body at mid
 simp only [Ghost3CCounts.hosts] at nc np
 simp only [ReorderedCCounts.hosts] at oc op
 simp only [Ghost3SignC.body,Ghost3SignC.rawBody,C163Low4Body.bodyProgram,Ghost3SignC.loop,Ghost3SignC.suffix,Ghost3SignC.hosts,Ghost3CacheC.middle,
  SignKnownC.body,SignKnownC.rawBody,SignKnownC.loop,SignKnownC.suffix,toffoliCount_append,measurementCount_append]
 exact ⟨by omega,by omega⟩

theorem slots:gateSlots Ghost3SignC.body+1=gateSlots SignKnownC.body:=by
 have nc:=ReorderedSlots.cache 102 src ((ga.take 140).drop 10) (bank.take 129) Ghost3CacheC.hosts L.core.cin
  (by decide) (by decide) (by decide) Ghost3CacheC.geometry.2.1
 have oc:=ReorderedSlots.cache 99 src ((ga.take 140).drop 10) (bank.take 129) ReorderedCFixed.hosts L.core.cin
  (by decide) (by decide) (by decide) ReorderedCFixed.host_geometry.2.1
 have mid:=RelocateResources.slots GhostRelocatedKnown.ports KnownCMidStaged.body
 simp only [Ghost3SignC.body,Ghost3SignC.rawBody,C163Low4Body.bodyProgram,Ghost3SignC.loop,Ghost3SignC.suffix,Ghost3SignC.hosts,Ghost3CacheC.middle,
  SignKnownC.body,SignKnownC.rawBody,SignKnownC.loop,SignKnownC.suffix,
  ReorderedCUnbuild.unbuild,ReorderedConsumedSub.consumed,gateSlots_append]
 change gateSlots GhostRelocatedKnown.C.program=gateSlots KnownCMidStaged.body+8 at mid
 omega

end ECDSAAdd.Entrant.Ghost3CBalance

end

-- Verified component SignedBodySupportC
section
open ECDSAAdd ECDSAAdd.Entrant
namespace ECDSAAdd.Entrant.Ghost3BodyResources
open Arithmetic Arithmetic.CuccaroStreamedSquareWideLayout Challenge
set_option autoImplicit false

set_option maxRecDepth 100000
set_option maxHeartbeats 50000000
set_option linter.unusedSimpArgs false
attribute [local irreducible] ECDSAAdd.toffoliCount ECDSAAdd.measurementCount ECDSAAdd.wires Challenge.gateSlots List.toFinset

open ReorderedCFixed C163Low4Middle in
theorem c_support:wires Ghost3SignC.body⊆wires Ghost3KnownC.body:=by
 have loop:wires Ghost3SignC.loop⊆wires Ghost3KnownC.loop:=by
  have eq:Ghost3KnownC.loop=ReorderedCHead.head ga pad bank L.core.cin src++Ghost3SignC.suffix:=by
   simp only [Ghost3KnownC.loop,Ghost3CacheC.loop,Ghost3CacheC.build,Ghost3CacheC.unbuild,ReorderedCBuild.build,Ghost3KnownC.hosts,Ghost3SignC.suffix,Ghost3SignC.hosts,List.append_assoc]
  rw [Ghost3SignC.loop,eq,wires_append,wires_append]
  exact Finset.union_subset_union SignCHeadSupport.support (Finset.Subset.refl _)
 have pad:wires (ReorderedRecordPadding.program 7 L.core.cin)=wires (ReorderedRecordPadding.program 4 L.core.cin):=by
  simp [ReorderedRecordPadding.program,List.replicate_succ,wires,Instr.wires,correctionWires]
 simp only [Ghost3SignC.body,Ghost3SignC.rawBody,C163Low4Body.bodyProgram,Ghost3KnownC.body,Ghost3KnownC.rawBody,wires_append]
 rw [pad]
 repeat' first
  | exact loop
  | exact Finset.Subset.refl _
  | apply Finset.union_subset_union

open ReorderedCFixed C163Low4Middle in
theorem c_physical:GatePhysical Ghost3SignC.body:=by
 have old:=Ghost3CPhysical.body_physical
 have head:=SignCHeadResources.physical
 have pad:=ReorderedPhysical.padding 7 L.core.cin
 simp only [Ghost3SignC.body,Ghost3SignC.rawBody,Ghost3SignC.loop,Ghost3SignC.suffix,Ghost3SignC.hosts,
  Ghost3KnownC.body,Ghost3KnownC.rawBody,C163Low4Body.bodyProgram,Ghost3KnownC.loop,Ghost3CacheC.loop,Ghost3CacheC.build,Ghost3CacheC.unbuild,Ghost3KnownC.hosts,
  ReorderedCBuild.build,gatePhysical_append] at old ⊢
 tauto

end ECDSAAdd.Entrant.Ghost3BodyResources

end

-- Verified component Ghost3CFine
section
open ECDSAAdd ECDSAAdd.Entrant
namespace ECDSAAdd.Entrant.Ghost3CFine
open Arithmetic Arithmetic.CuccaroStreamedSquareWideLayout InverseCarryDevelop ThirdSavedCarryDevelop
 ManyACarryDevelop C163Low4Middle OwnDiagAll12Square
set_option autoImplicit false

set_option maxHeartbeats 100000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false
attribute [local irreducible] RelocateThreeGhosts.program
attribute [local irreducible] ECDSAAdd.wires specialChecked bankChecked List.toFinset
abbrev hosts:=Ghost3CacheC.hosts
def domain:Finset Wire:=(L.core.cin::(src++acc++pad++bank)).toFinset

theorem list_support(A B:List Wire)(h:∀q∈A,q∈B):A.toFinset⊆B.toFinset:=by
 intro q hq
 exact List.mem_toFinset.mpr (h q (List.mem_toFinset.mp hq))

theorem domain_in:domain⊆C163Middle.ambient.toFinset:=
 list_support (L.core.cin::(src++acc++pad++bank)) C163Middle.ambient (by decide +kernel)

theorem loop_support:wires Ghost3KnownC.loop⊆C163Middle.ambient.toFinset:=by
 have fit:=C163Fold.terms_fits L hw hn
 have len:=C163Fold.lengths L hw
 have seed:=(Acc.seed_support acc pad bank L.core.cin 163 (Acc.earlyTerm src false 4)
  len.1 (fit _ (C163NarrowAcc.terms_mem src).1)).trans domain_in
 have sub:=(Acc.op_prefix_support acc pad bank L.core.cin 163 140 (Acc.earlyTerm src true 6)
  len.1 (by decide) (fit _ (C163NarrowAcc.terms_mem src).2.2.1) (by decide) true).trans domain_in
 have top(neg:Bool):wires (Acc.op (acc.take 163) pad bank L.core.cin 163 neg (Acc.earlyTerm src false 32))⊆C163Middle.ambient.toFinset:=
  (Acc.op_prefix_support acc pad bank L.core.cin 163 163 (Acc.earlyTerm src false 32)
   len.1 (by decide) (fit _ (C163NarrowAcc.terms_mem src).2.2.2) (by decide) neg).trans domain_in
 have cacheDomain:(L.core.cin::(src++(acc.take 140).drop 10++bank.take 129)).toFinset∪hosts.toFinset⊆
  C163Middle.ambient.toFinset:=Finset.union_subset
   (list_support _ _ (by decide +kernel)) (list_support _ _ (by decide +kernel))
 have cached:=ReorderedSupport.cached 102 src ((acc.take 140).drop 10) (bank.take 129) hosts L.core.cin
  (by decide) (by decide) (by decide) (by decide) (by decide)
 have build:wires (ReorderedCBuild.build 102 acc pad bank L.core.cin src hosts)⊆C163Middle.ambient.toFinset:=by
  simp only [ReorderedCBuild.build,ReorderedCHead.head,C163Carry.buildPost,wires_append]
  exact Finset.union_subset (Finset.union_subset (Finset.union_subset seed sub) (cached.1.trans cacheDomain)) (top false)
 have f32:=Acc.fits_prefix acc pad bank L.core.cin 163 163 (Acc.earlyTerm src false 32)
  (by decide) (fit _ (C163NarrowAcc.terms_mem src).2.2.2) (by decide)
 have preInv:wires (C163Carry.unbuildPre acc pad bank L.core.cin src)⊆C163Middle.ambient.toFinset:=
  (CodexNarrowTailResource.accSub_support 108 (acc.take 163) pad bank L.core.cin 163
   (Acc.earlyTerm src false 32) (by decide) f32.toFitsLen (by decide)).trans (top true)
 have consumed:=(ReorderedSupport.consumed 102 src ((acc.take 140).drop 10) (bank.take 129) hosts L.core.cin
  (by decide) (by decide) (by decide) (by decide) (by decide)).trans cacheDomain
 have tail:=KnownOutputAdder.program_support (mappedRead (src++pad.take 4) false) (ReorderedKnownTail.desired src)
  ((acc.take 140).drop 6) (bank.take 133) L.core.cin
 rw [mappedRead_wires,ReorderedKnownTail.desired_wires] at tail
 have tailDomain:((src++pad.take 4)++src.drop 2++(acc.take 140).drop 6++bank.take 133++[L.core.cin]).toFinset⊆
  C163Middle.ambient.toFinset:=list_support _ _ (by decide +kernel)
 have unbuild:wires (ReorderedCUnbuild.unbuild 102 acc pad bank L.core.cin src hosts)⊆C163Middle.ambient.toFinset:=by
  simp only [ReorderedCUnbuild.unbuild,ReorderedCUnbuild.after,wires_append]
  exact Finset.union_subset (Finset.union_subset preInv consumed) (Finset.union_subset (tail.trans tailDomain) seed)
 have midOld:wires KnownCMidStaged.body⊆C163Middle.ambient.toFinset:=
  (Skip4.wires_mono_of_mem _ _ (fun _ hi=>(KnownSparseFold.Cert.sublist _ _ _ _ _ KnownCMidStaged.cert).subset hi)).trans
   (ReorderedBankSupport.subset.trans
    ((special_cert.support [q,r] middle specialChecked.out).1.trans
     (middle_subset.trans C163Middle.middle_support)))
 have mid:wires Ghost3CacheC.middle⊆C163Middle.ambient.toFinset:=
  RelocateResources.support GhostRelocatedKnown.ports KnownCMidStaged.body _ midOld
   (by intro i;apply List.mem_toFinset.mpr;fin_cases i <;>decide +kernel)
 simp only [Ghost3KnownC.loop,Ghost3CacheC.loop,wires_append]
 rw [Ghost3CacheC.build,Ghost3CacheC.unbuild,ReorderedCStructural.build_eq,ReorderedCStructural.unbuild_eq]
 exact Finset.union_subset (Finset.union_subset build mid) unbuild

theorem padding_support:wires (ReorderedRecordPadding.program 4 L.core.cin)⊆C163Middle.ambient.toFinset:=by
 have sub:wires (ReorderedRecordPadding.program 4 L.core.cin)⊆[L.core.cin].toFinset:=by decide +kernel
 exact sub.trans (list_support _ _ (by decide +kernel))

theorem body_fine:wires Ghost3KnownC.body⊆insert d (wires (bodyCKTq L g)):=by
 intro u hu
 simp only [Ghost3KnownC.body,Ghost3KnownC.rawBody,C163Low4Body.bodyProgram,wires_append,Finset.mem_union] at hu
 rcases hu with (hu|hu)|hu
 · apply Finset.mem_insert_of_mem
   simp only [bodyCKTq,wires_append,Finset.mem_union]
   exact Or.inl hu
 · exact C163FineFast.ambient_fine (loop_support hu)
 · exact C163FineFast.ambient_fine (padding_support hu)

theorem body_coarse:wires Ghost3KnownC.body⊆insert d (g::L.wires).toFinset:=
 body_fine.trans (Finset.insert_subset_insert d (bodyCK_supportTq L hw hn g))


end ECDSAAdd.Entrant.Ghost3CFine

end

end


end

-- First original Front segment, current namespace and five original anonymous contexts closed after public old64.
section

-- A foundations relocated from the prior ancestor module.
section
-- Verified component RelocatedKnownA
section
open ECDSAAdd ECDSAAdd.Entrant
namespace ECDSAAdd.Entrant.GhostRelocatedKnown
open Arithmetic InverseCarryDevelop
set_option autoImplicit false

set_option maxRecDepth 100000
set_option maxHeartbeats 50000000
set_option linter.unusedSimpArgs false
attribute [local irreducible] ECDSAAdd.run ECDSAAdd.wires A161Low4FixedFold.checked C163Low4Middle.bankChecked
 ECDSAAdd.toffoliCount ECDSAAdd.measurementCount RelocateThreeGhosts.program RelocateThreeGhosts.first RelocateThreeGhosts.second ClearCopyBorrow.program ClearXorBorrow.program
namespace A



abbrev original:Program:=KnownAMidStaged.body
def program:Program:=RelocateThreeGhosts.program ports original


















































end A
end ECDSAAdd.Entrant.GhostRelocatedKnown

namespace ECDSAAdd.Entrant.GhostRelocatedKnown
attribute [local irreducible] ECDSAAdd.wires ECDSAAdd.toffoliCount ECDSAAdd.measurementCount RelocateThreeGhosts.program
namespace A
theorem counts:toffoliCount program=toffoliCount original ∧ measurementCount program=measurementCount original:=RelocateThreeGhosts.counts ports original






end A
end ECDSAAdd.Entrant.GhostRelocatedKnown

end

-- Verified component Ghost3CacheASetup
section
open ECDSAAdd ECDSAAdd.Entrant
namespace ECDSAAdd.Entrant.Ghost3CacheA
open Arithmetic ReorderedAFixed InverseCarryDevelop
set_option autoImplicit false

set_option maxRecDepth 100000
set_option maxHeartbeats 50000000
set_option linter.unusedSimpArgs false
def spares:List Wire:=[4757,4758,4759]

def viewPerm:Wire→Wire:=fun q=>Equiv.swap 4757 100000 (Equiv.swap 4758 100001 (Equiv.swap 4759 100002 q))
def viewAcc:List Wire:=acc.map viewPerm
def hosts : List Wire := ReorderedAFixed.hosts++spares

theorem geometry : hosts.Nodup ∧ hosts.length=106 ∧ viewAcc.length=161 ∧
 (∀h∈hosts,h∉L.core.cin::(src++viewAcc++pad++bank)):=by decide +kernel






















end ECDSAAdd.Entrant.Ghost3CacheA

end

-- Verified component Ghost3CacheAState
section
open ECDSAAdd ECDSAAdd.Entrant
namespace ECDSAAdd.Entrant.Ghost3CacheA
open Arithmetic ReorderedAFixed InverseCarryDevelop ControlledBorrowResearch
set_option autoImplicit false

set_option maxRecDepth 100000
set_option maxHeartbeats 50000000
set_option linter.unusedSimpArgs false
attribute [local irreducible] ECDSAAdd.run


































































end ECDSAAdd.Entrant.Ghost3CacheA

end

-- Verified component Ghost3CacheAPlainSupport
section
open ECDSAAdd ECDSAAdd.Entrant
namespace ECDSAAdd.Entrant.Ghost3CacheA
open Arithmetic ReorderedAFixed InverseCarryDevelop
set_option autoImplicit false

set_option maxRecDepth 100000
set_option maxHeartbeats 50000000
set_option linter.unusedSimpArgs false
attribute [local irreducible] ECDSAAdd.wires List.toFinset

theorem plain_support(A:List Wire)(len:A.length=161)
 (fit:∀f∈earlyHTerms src,Acc.Fits A pad bank L.core.cin 161 f):
 wires (ReorderedAPlain.build A pad bank L.core.cin src)⊆(L.core.cin::(src++A++pad++bank)).toFinset ∧
 wires (ReorderedAPlain.unbuild A pad bank L.core.cin src)⊆(L.core.cin::(src++A++pad++bank)).toFinset:=by
 have seed:=Acc.seed_support A pad bank L.core.cin 161 (Acc.earlyTerm src false 4) len
  (fit _ (A161NarrowAcc.terms_mem src).1)
 have op6:=Acc.op_prefix_support A pad bank L.core.cin 161 138 (Acc.earlyTerm src true 6)
  len (by decide) (fit _ (A161NarrowAcc.terms_mem src).2.2.1) (by decide) true
 have op10(neg:Bool):wires (Acc.op (A.take 138) pad bank L.core.cin 138 neg (Acc.earlyTerm src false 10))⊆
  (L.core.cin::(src++A++pad++bank)).toFinset:=by
  have ff:=ReorderedAcc.fits_prefix A pad bank L.core.cin 161 138 (Acc.earlyTerm src false 10)
   (by decide) (fit _ (A161NarrowAcc.terms_mem src).2.1) (by decide) (by decide)
  rw [ReorderedAcc.op_wires (A.take 138) pad bank L.core.cin 138 neg (Acc.earlyTerm src false 10) (by simp [len]) ff]
  intro q hq
  have h:=List.mem_toFinset.mp hq
  apply List.mem_toFinset.mpr
  simp only [Acc.tx,Acc.ty,Acc.tc,Acc.earlyTerm,if_true,List.mem_cons,List.mem_append] at h ⊢
  have pa:∀k,q∈pad.take k→q∈pad:=fun _=>List.mem_of_mem_take
  have aa:q∈(A.take 138).drop 10→q∈A:=fun hh=>List.mem_of_mem_take (List.mem_of_mem_drop hh)
  have bb:∀k,q∈bank.take k→q∈bank:=fun _=>List.mem_of_mem_take
  tauto
 have top(neg:Bool):wires (Acc.op (A.take 161) pad bank L.core.cin 161 neg (Acc.earlyTerm src false 32))⊆
  (L.core.cin::(src++A++pad++bank)).toFinset:=
  Acc.op_prefix_support A pad bank L.core.cin 161 161 (Acc.earlyTerm src false 32)
   len (by decide) (fit _ (A161NarrowAcc.terms_mem src).2.2.2) (by decide) neg
 have f32:=Acc.fits_prefix A pad bank L.core.cin 161 161 (Acc.earlyTerm src false 32)
  (by decide) (fit _ (A161NarrowAcc.terms_mem src).2.2.2) (by decide)
 have preInv:wires (A161Carry.unbuildPre A pad bank L.core.cin src)⊆(L.core.cin::(src++A++pad++bank)).toFinset:=
  (CodexNarrowTailResource.accSub_support 106 (A.take 161) pad bank L.core.cin 161 (Acc.earlyTerm src false 32)
   (by simp [len]) f32.toFitsLen (by decide)).trans (top true)
 have tail:=KnownOutputAdder.program_support (mappedRead (src++pad.take 4) false) (ReorderedKnownTail.desired src)
  ((A.take 138).drop 6) (bank.take 131) L.core.cin
 rw [mappedRead_wires,ReorderedKnownTail.desired_wires] at tail
 have td:((src++pad.take 4)++src.drop 2++(A.take 138).drop 6++bank.take 131++[L.core.cin]).toFinset⊆
  (L.core.cin::(src++A++pad++bank)).toFinset:=by
  intro q hq
  have h:=List.mem_toFinset.mp hq
  apply List.mem_toFinset.mpr
  simp only [List.mem_append,List.mem_singleton] at h
  have pp:q∈pad.take 4→q∈pad:=List.mem_of_mem_take
  have ss:q∈src.drop 2→q∈src:=List.mem_of_mem_drop
  have aa:q∈(A.take 138).drop 6→q∈A:=fun hh=>List.mem_of_mem_take (List.mem_of_mem_drop hh)
  have bb:q∈bank.take 131→q∈bank:=List.mem_of_mem_take
  simp only [List.mem_cons,List.mem_append]
  tauto
 have tailSupport:wires (ReorderedATail.tail A pad bank L.core.cin src)⊆(L.core.cin::(src++A++pad++bank)).toFinset:=tail.trans td
 constructor
 · simp only [ReorderedAPlain.build,ReorderedAPre.pre,A161Carry.buildPost,wires_append]
   exact Finset.union_subset (Finset.union_subset (Finset.union_subset seed op6) (op10 false)) (top false)
 · simp only [ReorderedAPlain.unbuild,wires_append]
   exact Finset.union_subset (Finset.union_subset (Finset.union_subset preInv (op10 true)) tailSupport) seed

end ECDSAAdd.Entrant.Ghost3CacheA

end

-- Verified component Ghost3CacheACachedSupport
section
open ECDSAAdd ECDSAAdd.Entrant
namespace ECDSAAdd.Entrant.Ghost3CacheA
open Arithmetic ReorderedAFixed InverseCarryDevelop
set_option autoImplicit false

set_option maxRecDepth 100000
set_option maxHeartbeats 50000000
set_option linter.unusedSimpArgs false
attribute [local irreducible] ECDSAAdd.wires List.toFinset




















































end ECDSAAdd.Entrant.Ghost3CacheA

end

-- Verified component Ghost3CacheAPrograms
section
open ECDSAAdd ECDSAAdd.Entrant
namespace ECDSAAdd.Entrant.Ghost3CacheA
open Arithmetic ReorderedAFixed InverseCarryDevelop ThirdSavedCarryDevelop ManyACarryDevelop FourthASavedCarryDevelop ControlledBorrowResearch
set_option autoImplicit false

set_option maxRecDepth 100000
set_option maxHeartbeats 50000000
set_option linter.unusedSimpArgs false
attribute [local irreducible] ECDSAAdd.run ECDSAAdd.wires

def build:Program:=ReorderedABuild.build 106 acc pad bank L.core.cin src hosts
def unbuild:Program:=ReorderedAUnbuild.unbuild 106 acc pad bank L.core.cin src hosts
abbrev middle:Program:=GhostRelocatedKnown.A.program







































































end ECDSAAdd.Entrant.Ghost3CacheA

end

-- Verified component Ghost3CacheALoop
section
open ECDSAAdd ECDSAAdd.Entrant
namespace ECDSAAdd.Entrant.Ghost3CacheA
open Arithmetic ReorderedAFixed InverseCarryDevelop ControlledBorrowResearch
set_option autoImplicit false

set_option maxRecDepth 100000
set_option maxHeartbeats 50000000
set_option linter.unusedSimpArgs false
attribute [local irreducible] ECDSAAdd.run ECDSAAdd.wires A161Low4FixedFold.checked C163Low4Middle.bankChecked
 ReorderedAPlain.build ReorderedAPlain.unbuild ReorderedABuild.build ReorderedAUnbuild.unbuild
 RelocateThreeGhosts.program

def loop:Program:=build++middle++unbuild

















































































end ECDSAAdd.Entrant.Ghost3CacheA

end

-- Verified component Ghost3CacheAMiddleFrames
section
open ECDSAAdd ECDSAAdd.Entrant
namespace ECDSAAdd.Entrant.Ghost3CacheA
open Arithmetic ReorderedAFixed InverseCarryDevelop
set_option autoImplicit false

set_option maxRecDepth 100000
set_option maxHeartbeats 50000000
set_option linter.unusedSimpArgs false
attribute [local irreducible] ECDSAAdd.run ECDSAAdd.wires A161Low4FixedFold.checked C163Low4Middle.bankChecked

theorem plain_ready(s:State)(m:List Bool)
 (hz:∀q∈pad,s.basis q=false)(hb:∀q∈bank,s.basis q=false)(hi:s.basis L.core.cin=false)(ha:regValue acc s.basis=0):
 WReady acc pad bank L.core.cin src (regValue src s.basis) (run (ReorderedAPlain.build acc pad bank L.core.cin src) m s):=by
 have f:=ReorderedAPlain.build_triple acc pad bank L.core.cin src lengths.1 lengths.2.2.2 fits s.basis hz hb hi s m ⟨ha,fun _ _=>rfl⟩
 have away:∀q∈src++pad++bank++[L.core.cin],q∉acc:=by decide +kernel
 refine ⟨f.2.1,?_,?_,?_,?_⟩
 · exact regValue_congr _ _ _ (fun q hq=>f.2.2 q (away q (by simp [hq])))
 · intro q hq
   exact (f.2.2 q (away q (by simp [hq]))).trans (hz q hq)
 · intro q hq
   exact (f.2.2 q (away q (by simp [hq]))).trans (hb q hq)
 · exact (f.2.2 _ (away _ (by simp))).trans hi




























end ECDSAAdd.Entrant.Ghost3CacheA

end

-- Verified component Ghost3CacheAFrame
section
open ECDSAAdd ECDSAAdd.Entrant
namespace ECDSAAdd.Entrant.Ghost3CacheA
open Arithmetic Arithmetic.CuccaroStreamedSquareWideLayout ReorderedAFixed A161Low4Ghost
 ControlLoan1589BFFold InverseCarryDevelop ThirdSavedCarryDevelop ManyACarryDevelop
set_option autoImplicit false

set_option maxRecDepth 100000
set_option maxHeartbeats 50000000
set_option linter.unusedSimpArgs false
attribute [local irreducible] ECDSAAdd.run ECDSAAdd.wires A161Low4FixedFold.checked





































































end ECDSAAdd.Entrant.Ghost3CacheA

end

-- Verified component Ghost3KnownA
section
open ECDSAAdd ECDSAAdd.Entrant
namespace ECDSAAdd.Entrant.Ghost3KnownA
open Arithmetic Arithmetic.CuccaroStreamedSquareWideLayout ReorderedAFixed A161Low4Ghost ControlLoan1589BFFold InverseCarryDevelop ThirdSavedCarryDevelop
set_option autoImplicit false

set_option maxRecDepth 100000
set_option maxHeartbeats 50000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
attribute [local irreducible] ECDSAAdd.run ECDSAAdd.wires

abbrev hosts:=Ghost3CacheA.hosts
abbrev loop:=Ghost3CacheA.loop

def fold:Program:=loop

def rawBody:Program:=measuredFoldQTq L (negP L)++(measuredFoldQTq L (rot128F L)++fold)
















def body:Program:=rawBody++ReorderedRecordPadding.program 4 L.core.cin














end ECDSAAdd.Entrant.Ghost3KnownA

end

-- Verified component Ghost3SignA
section
open ECDSAAdd ECDSAAdd.Entrant
namespace ECDSAAdd.Entrant.Ghost3SignA
open Arithmetic Arithmetic.CuccaroStreamedSquareWideLayout ReorderedAFixed A161Low4Ghost
 ControlLoan1589BFFold InverseCarryDevelop ThirdSavedCarryDevelop
set_option autoImplicit false
set_option linter.unusedVariables false

set_option maxRecDepth 100000
set_option maxHeartbeats 50000000
set_option linter.unusedSimpArgs false
attribute [local irreducible] ECDSAAdd.run ECDSAAdd.wires
abbrev hosts:=Ghost3CacheA.hosts


def suffix:Program:=ReorderedGenericCache.cachedAdd 106 src ((acc.take 138).drop 10) (bank.take 127) hosts L.core.cin++
 A161Carry.buildPost acc pad bank L.core.cin src++Ghost3CacheA.middle++
 ReorderedAUnbuild.unbuild 106 acc pad bank L.core.cin src hosts

def loop:Program:=SignAHead.head++suffix


































def fold:Program:=loop

def rawBody:Program:=measuredFoldQTq L (negP L)++(measuredFoldQTq L (rot128F L)++fold)
















def body:Program:=rawBody++ReorderedRecordPadding.program 7 L.core.cin















end ECDSAAdd.Entrant.Ghost3SignA

end

-- Verified component Ghost3ACounts
section
open ECDSAAdd ECDSAAdd.Entrant
namespace ECDSAAdd.Entrant.Ghost3ACounts
open Arithmetic Arithmetic.CuccaroStreamedSquareWideLayout InverseCarryDevelop ThirdSavedCarryDevelop
 ManyACarryDevelop ReorderedAFixed ControlLoan1589BFFold
set_option autoImplicit false

set_option maxHeartbeats 50000000
set_option maxRecDepth 100000
attribute [local irreducible] ECDSAAdd.toffoliCount ECDSAAdd.measurementCount

abbrev hosts:=Ghost3CacheA.hosts

theorem cache_counts:
 toffoliCount (ReorderedGenericCache.cachedAdd 106 src ((acc.take 138).drop 10) (bank.take 127) hosts L.core.cin)=127 ∧
 measurementCount (ReorderedGenericCache.cachedAdd 106 src ((acc.take 138).drop 10) (bank.take 127) hosts L.core.cin)=127 ∧
 toffoliCount (ReorderedGenericCache.consumedAdd 106 src ((acc.take 138).drop 10) (bank.take 127) hosts L.core.cin)=21 ∧
 measurementCount (ReorderedGenericCache.consumedAdd 106 src ((acc.take 138).drop 10) (bank.take 127) hosts L.core.cin)=127:=by
 have old:=addInPlace_counts src ((acc.take 138).drop 10) (bank.take 127) L.core.cin (by decide) (by decide)
 rw [←MixedLiteralAdderDevelop.read_add_eq] at old
 have bal:=ReorderedGenericCache.count_balance 106 src ((acc.take 138).drop 10) (bank.take 127) hosts L.core.cin
  (by decide) (by decide) (by decide)
 change toffoliCount (mappedAdd (mappedRead src false) ((acc.take 138).drop 10) (bank.take 127) L.core.cin)=127 ∧
  measurementCount (mappedAdd (mappedRead src false) ((acc.take 138).drop 10) (bank.take 127) L.core.cin)=127 at old
 omega

theorem pieces:
 toffoliCount (ReorderedABuild.build 106 acc pad bank L.core.cin src hosts)=386 ∧
 measurementCount (ReorderedABuild.build 106 acc pad bank L.core.cin src hosts)=386 ∧
 toffoliCount (ReorderedAUnbuild.unbuild 106 acc pad bank L.core.cin src hosts)=126 ∧
 measurementCount (ReorderedAUnbuild.unbuild 106 acc pad bank L.core.cin src hosts)=386:=by
 have f6:=Acc.fits_prefix acc pad bank L.core.cin 161 138 (Acc.earlyTerm src true 6)
  (by decide) (fits _ (A161NarrowAcc.terms_mem src).2.2.1) (by decide)
 have f32:=Acc.fits_prefix acc pad bank L.core.cin 161 161 (Acc.earlyTerm src false 32)
  (by decide) (fits _ (A161NarrowAcc.terms_mem src).2.2.2) (by decide)
 have seed:=Acc.seed_counts acc pad bank L.core.cin 161 (Acc.earlyTerm src false 4)
  lengths.1 (fits _ (A161NarrowAcc.terms_mem src).1).toFitsLen
 have sub:=Acc.op_counts (acc.take 138) pad bank L.core.cin 138 true (Acc.earlyTerm src true 6) (by decide) f6.toFitsLen
 have top:=Acc.op_counts (acc.take 161) pad bank L.core.cin 161 false (Acc.earlyTerm src false 32) (by decide) f32.toFitsLen
 have preInv:=CodexNarrowTailResource.accSub_counts 106 (acc.take 161) pad bank L.core.cin 161 (Acc.earlyTerm src false 32)
  (by decide) f32.toFitsLen (by decide)
 have tail:=ReorderedKnownTail.counts src pad ((acc.take 138).drop 6) (bank.take 131) L.core.cin
  (by decide) (by decide) (by decide) (by decide)
 have notC:=notRegister_counts ((acc.take 138).drop 10)
 have cache:=cache_counts
 change toffoliCount (ReorderedATail.tail acc pad bank L.core.cin src)=0 ∧
  measurementCount (ReorderedATail.tail acc pad bank L.core.cin src)=131 at tail
 change toffoliCount (Acc.op (acc.take 138) pad bank L.core.cin 138 true (Acc.earlyTerm src true 6))=131 ∧
  measurementCount (Acc.op (acc.take 138) pad bank L.core.cin 138 true (Acc.earlyTerm src true 6))=131 at sub
 change toffoliCount (Acc.op (acc.take 161) pad bank L.core.cin 161 false (Acc.earlyTerm src false 32))=128 ∧
  measurementCount (Acc.op (acc.take 161) pad bank L.core.cin 161 false (Acc.earlyTerm src false 32))=128 at top
 change toffoliCount (CodexKnownOnesTail.accSub 106 (acc.take 161) pad bank L.core.cin 161 (Acc.earlyTerm src false 32))=105 ∧
  measurementCount (CodexKnownOnesTail.accSub 106 (acc.take 161) pad bank L.core.cin 161 (Acc.earlyTerm src false 32))=128 at preInv
 simp only [ReorderedABuild.build,ReorderedAHead.head,A161Carry.buildPost,
  ReorderedAUnbuild.unbuild,ReorderedAUnbuild.after,ReorderedConsumedSub.consumed,A161Carry.unbuildPre,
  toffoliCount_append,measurementCount_append]
 omega



end ECDSAAdd.Entrant.Ghost3ACounts

end

-- Verified component Ghost3APhysical
section
open ECDSAAdd ECDSAAdd.Entrant
namespace ECDSAAdd.Entrant.Ghost3APhysical
open Arithmetic Arithmetic.CuccaroStreamedSquareWideLayout InverseCarryDevelop ThirdSavedCarryDevelop
 ManyACarryDevelop ReorderedAFixed
set_option autoImplicit false

set_option maxHeartbeats 100000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false
attribute [local irreducible] ECDSAAdd.wires A161Low4FixedFold.checked
abbrev hosts:=Ghost3CacheA.hosts

end ECDSAAdd.Entrant.Ghost3APhysical
end
end
end
end
end
