module

public import Erdos128.CensusCodes

@[expose] public section

namespace Erdos128

/-! # Canonical Census Extension Shard (`k = 7 -> 8`, `i in [27, 54)`) -/

def stepTree7b : StepTree :=
  (StepTree.node (StepTree.node (StepTree.node (StepTree.node (StepTree.node (StepTree.node
  StepTree.empty (StepTree.node (StepTree.leaf (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 7475105852) (MaskTree.leaf 4273016963)) (MaskTree.node
  (MaskTree.leaf 7393616509) (MaskTree.leaf 1051828868))) (MaskTree.node (MaskTree.node (MaskTree.leaf
  7467016829) (MaskTree.leaf 1037148804)) (MaskTree.node (MaskTree.leaf 7400207550) (MaskTree.leaf
  7400207719)))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 7474356861) (MaskTree.leaf
  1033478788)) (MaskTree.node (MaskTree.leaf 7409382590) (MaskTree.leaf 7409382759))) (MaskTree.node (MaskTree.node
  (MaskTree.leaf 7468102846) (MaskTree.leaf 7468103015)) (MaskTree.node (MaskTree.leaf 8414630163) (MaskTree.leaf
  8414630286))))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 7475044925)
  MaskTree.empty) (MaskTree.node (MaskTree.leaf 7410300022) MaskTree.empty)) (MaskTree.node (MaskTree.node
  (MaskTree.leaf 7469020278) MaskTree.empty) (MaskTree.node (MaskTree.leaf 8396219062) MaskTree.empty)))
  (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 7474525302) MaskTree.empty) (MaskTree.node
  (MaskTree.leaf 8399889078) MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.leaf 8414569142)
  MaskTree.empty) (MaskTree.node (MaskTree.leaf 8414569239) MaskTree.empty))))) (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 7475102269) MaskTree.empty) (MaskTree.node
  (MaskTree.leaf 7410386038) MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.leaf 7469106294)
  MaskTree.empty) (MaskTree.node (MaskTree.leaf 8396276406) MaskTree.empty))) (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.leaf 7474611318) MaskTree.empty) (MaskTree.node (MaskTree.leaf 8399946422)
  MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.leaf 8414626486) MaskTree.empty) (MaskTree.node
  (MaskTree.leaf 8414626583) MaskTree.empty)))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.leaf 7475070015) MaskTree.empty) (MaskTree.node (MaskTree.leaf 1164699675) MaskTree.empty)) (MaskTree.node
  (MaskTree.node (MaskTree.leaf 1135339547) MaskTree.empty) (MaskTree.node (MaskTree.leaf 241092099)
  MaskTree.empty))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 1129834523)
  MaskTree.empty) (MaskTree.node (MaskTree.leaf 250267139) MaskTree.empty)) (MaskTree.node (MaskTree.node
  (MaskTree.leaf 264947203) MaskTree.empty) (MaskTree.node (MaskTree.leaf 264947209) MaskTree.empty))))))
  (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf
  7475105853) MaskTree.empty) (MaskTree.node (MaskTree.leaf 7410393206) MaskTree.empty)) (MaskTree.node (MaskTree.node
  (MaskTree.leaf 7469113462) MaskTree.empty) (MaskTree.node (MaskTree.leaf 8396279990) MaskTree.empty)))
  (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 7474618486) MaskTree.empty) (MaskTree.node
  (MaskTree.leaf 8399950006) MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.leaf 8414630070)
  MaskTree.empty) (MaskTree.node (MaskTree.leaf 8414630167) MaskTree.empty)))) (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.leaf 7475077183) MaskTree.empty) (MaskTree.node (MaskTree.leaf
  1164692507) MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.leaf 1135332379) MaskTree.empty) (MaskTree.node
  (MaskTree.leaf 241088515) MaskTree.empty))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf
  1129827355) MaskTree.empty) (MaskTree.node (MaskTree.leaf 250263555) MaskTree.empty)) (MaskTree.node (MaskTree.node
  (MaskTree.leaf 264943619) MaskTree.empty) (MaskTree.node (MaskTree.leaf 264943625) MaskTree.empty)))))
  (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 7475105855)
  MaskTree.empty) (MaskTree.node (MaskTree.leaf 1164606491) MaskTree.empty)) (MaskTree.node (MaskTree.node
  (MaskTree.leaf 1135246363) MaskTree.empty) (MaskTree.node (MaskTree.leaf 241031171) MaskTree.empty))) (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.leaf 1129741339) MaskTree.empty) (MaskTree.node (MaskTree.leaf
  250206211) MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.leaf 264886275) MaskTree.empty) (MaskTree.node
  (MaskTree.leaf 264886281) MaskTree.empty)))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.leaf 1147922972) MaskTree.empty) (MaskTree.node (MaskTree.leaf 234501121) MaskTree.empty)) (MaskTree.node
  (MaskTree.node (MaskTree.leaf 263861249) MaskTree.empty) (MaskTree.node (MaskTree.leaf 263861254)
  MaskTree.empty))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 265696257) MaskTree.empty
  ) (MaskTree.node (MaskTree.leaf 265696262) MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.leaf
  251016198) MaskTree.empty) (MaskTree.node (MaskTree.leaf 265696264) MaskTree.empty))))))))
  StepTree.empty)) (StepTree.node StepTree.empty (StepTree.node (StepTree.leaf (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 4273016989) (MaskTree.leaf
  4273017027)) (MaskTree.node (MaskTree.leaf 6715000508) (MaskTree.leaf 4595078899))) (MaskTree.node (MaskTree.node
  (MaskTree.leaf 6729680572) (MaskTree.leaf 4683159283)) (MaskTree.node (MaskTree.leaf 3609417999) (MaskTree.leaf
  4683159313)))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 3583971468) MaskTree.empty)
  (MaskTree.node (MaskTree.leaf 6715000678) MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.leaf
  6729680742) MaskTree.empty) (MaskTree.node (MaskTree.leaf 5655971615) MaskTree.empty)))) (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 7475105901) MaskTree.empty) (MaskTree.node
  (MaskTree.leaf 7117555474) MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.leaf 7132235538)
  MaskTree.empty) (MaskTree.node (MaskTree.leaf 1971974410) MaskTree.empty))) (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.leaf 3583971476) MaskTree.empty) (MaskTree.node (MaskTree.leaf 7117555595)
  MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.leaf 7132235659) MaskTree.empty) (MaskTree.node
  (MaskTree.leaf 8414630182) MaskTree.empty))))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.leaf 6382355263) (MaskTree.leaf 6382355316)) MaskTree.empty) MaskTree.empty)
  MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 6248170350)
  MaskTree.empty) MaskTree.empty) MaskTree.empty) MaskTree.empty))) (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 6382358847) (MaskTree.leaf 6382358900))
  MaskTree.empty) MaskTree.empty) MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.leaf 6248173934) MaskTree.empty) MaskTree.empty) MaskTree.empty) MaskTree.empty)) (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 7475105895) (MaskTree.leaf
  5608960389)) MaskTree.empty) MaskTree.empty) MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.leaf 7475105905) MaskTree.empty) MaskTree.empty) MaskTree.empty)
  MaskTree.empty))))) StepTree.empty))) (StepTree.node (StepTree.node StepTree.empty (StepTree.node (StepTree.leaf
  (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.leaf 7475105861) (MaskTree.leaf 7475106118)) (MaskTree.node (MaskTree.leaf 4718848748) (MaskTree.leaf
  8414630256))) (MaskTree.node (MaskTree.node (MaskTree.leaf 7470973518) (MaskTree.leaf 7470973770)) (MaskTree.node
  (MaskTree.leaf 6178092367) (MaskTree.leaf 8410497911)))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf
  8414629967) MaskTree.empty) (MaskTree.node (MaskTree.leaf 4997723464) MaskTree.empty)) (MaskTree.node (MaskTree.node
  (MaskTree.leaf 5889150296) MaskTree.empty) (MaskTree.node (MaskTree.leaf 6178092414) MaskTree.empty))))
  (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 7475105870) (MaskTree.leaf
  7475106122)) (MaskTree.node (MaskTree.leaf 6184281935) (MaskTree.leaf 8414630263))) MaskTree.empty) (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.leaf 5893286232) MaskTree.empty) (MaskTree.node (MaskTree.leaf
  6184281982) MaskTree.empty)) MaskTree.empty))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.leaf 4258336921) (MaskTree.leaf 4485247264)) MaskTree.empty) MaskTree.empty)
  MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 6249256260)
  (MaskTree.leaf 5331816626)) MaskTree.empty) MaskTree.empty) MaskTree.empty))) (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 4250075801) (MaskTree.leaf
  4493479712)) MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.leaf 6243066692) (MaskTree.leaf
  5323555506)) MaskTree.empty)) MaskTree.empty) MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.leaf 6234640701) (MaskTree.leaf 8414630206)) MaskTree.empty)
  MaskTree.empty) MaskTree.empty) MaskTree.empty)))) StepTree.empty)) StepTree.empty)) (StepTree.node (StepTree.node
  (StepTree.node StepTree.empty (StepTree.node (StepTree.leaf (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 5346496576) (MaskTree.leaf
  4273016967)) (MaskTree.node (MaskTree.leaf 4434357825) (MaskTree.leaf 4328174624))) (MaskTree.node (MaskTree.node
  (MaskTree.leaf 6311202139) (MaskTree.leaf 6311202182)) (MaskTree.node (MaskTree.leaf 3370806001) (MaskTree.leaf
  3254436954)))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 5851811911) (MaskTree.leaf
  2123735181)) (MaskTree.node (MaskTree.leaf 2298075287) (MaskTree.leaf 3252601929))) (MaskTree.node (MaskTree.node
  (MaskTree.leaf 2180466270) (MaskTree.leaf 1051828879)) (MaskTree.node (MaskTree.leaf 1420783774) (MaskTree.leaf
  328692329))))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 6246141787)
  MaskTree.empty) (MaskTree.node (MaskTree.leaf 2298107461) MaskTree.empty)) (MaskTree.node (MaskTree.node
  (MaskTree.leaf 1051599529) MaskTree.empty) (MaskTree.node (MaskTree.leaf 1404727387) MaskTree.empty)))
  (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 2631372894) MaskTree.empty) (MaskTree.node
  (MaskTree.leaf 2298107470) MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.leaf 2180466288)
  MaskTree.empty) (MaskTree.node (MaskTree.leaf 2298107502) MaskTree.empty))))) (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 6418141249) MaskTree.empty) MaskTree.empty)
  (MaskTree.node (MaskTree.node (MaskTree.leaf 4787507269) MaskTree.empty) MaskTree.empty)) (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.leaf 2776334999) MaskTree.empty) MaskTree.empty) (MaskTree.node
  (MaskTree.node (MaskTree.leaf 2644214350) MaskTree.empty) MaskTree.empty))) (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.leaf 4002120433) MaskTree.empty) MaskTree.empty) (MaskTree.node
  (MaskTree.node (MaskTree.leaf 2644214363) MaskTree.empty) MaskTree.empty)) (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.leaf 2776335006) MaskTree.empty) MaskTree.empty) (MaskTree.node (MaskTree.node
  (MaskTree.leaf 2644214382) MaskTree.empty) MaskTree.empty))))) (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 3243437703) MaskTree.empty) MaskTree.empty)
  MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 1115057805) MaskTree.empty)
  MaskTree.empty) MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf
  6246141830) MaskTree.empty) MaskTree.empty) MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.leaf 175304335) MaskTree.empty) MaskTree.empty) MaskTree.empty))) (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 4626026528) MaskTree.empty) MaskTree.empty)
  MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 3569291337) MaskTree.empty)
  MaskTree.empty) MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf
  3569061978) MaskTree.empty) MaskTree.empty) MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.leaf 2629537897) MaskTree.empty) MaskTree.empty) MaskTree.empty)))))) StepTree.empty)) (StepTree.node
  StepTree.empty (StepTree.node (StepTree.leaf (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 4273016993) (MaskTree.leaf 3254437024)) (MaskTree.node
  (MaskTree.leaf 3493812384) (MaskTree.leaf 5400837449))) (MaskTree.node (MaskTree.node (MaskTree.leaf
  3792169632) (MaskTree.leaf 4178205895)) (MaskTree.node (MaskTree.leaf 6326699337) (MaskTree.leaf
  5252961629)))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 4146154144) MaskTree.empty)
  (MaskTree.node (MaskTree.leaf 4146154183) MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.leaf
  5756893513) MaskTree.empty) (MaskTree.node (MaskTree.leaf 5104293725) MaskTree.empty)))) (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 4119338656) MaskTree.empty) MaskTree.empty)
  (MaskTree.node (MaskTree.node (MaskTree.leaf 4007930055) MaskTree.empty) MaskTree.empty)) (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.leaf 5968557385) MaskTree.empty) MaskTree.empty) (MaskTree.node
  (MaskTree.node (MaskTree.leaf 5014579037) MaskTree.empty) MaskTree.empty)))) (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 4273013408) (MaskTree.leaf 4273013447))
  MaskTree.empty) MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 3856434375)
  MaskTree.empty) MaskTree.empty) MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.leaf 5844536649) MaskTree.empty) MaskTree.empty) MaskTree.empty) (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.leaf 5029033309) MaskTree.empty) MaskTree.empty) MaskTree.empty)))) (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 3486916768) (MaskTree.leaf
  5625733449)) (MaskTree.node (MaskTree.leaf 3486916807) (MaskTree.leaf 4442730333))) MaskTree.empty)
  MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 3569062087)
  MaskTree.empty) MaskTree.empty) MaskTree.empty) MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.leaf 6233493833) (MaskTree.leaf 4403327837)) MaskTree.empty)
  MaskTree.empty) MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf
  5161849181) MaskTree.empty) MaskTree.empty) MaskTree.empty) MaskTree.empty))))) StepTree.empty))) (StepTree.node
  (StepTree.node StepTree.empty (StepTree.node (StepTree.leaf (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 5346496610) (MaskTree.leaf
  5346496703)) (MaskTree.node (MaskTree.leaf 5228769461) (MaskTree.leaf 5509102610))) (MaskTree.node (MaskTree.node
  (MaskTree.leaf 5252144228) (MaskTree.leaf 5252144320)) (MaskTree.node (MaskTree.leaf 4567524900) (MaskTree.leaf
  1051828920)))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 6417653844) MaskTree.empty)
  (MaskTree.node (MaskTree.leaf 2277126785) MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.leaf
  3508488810) MaskTree.empty) (MaskTree.node (MaskTree.leaf 3493783646) MaskTree.empty)))) (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 6418112596) MaskTree.empty) (MaskTree.node
  (MaskTree.leaf 2276668033) MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.leaf 3508259434)
  MaskTree.empty) (MaskTree.node (MaskTree.leaf 3493324894) MaskTree.empty))) (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.leaf 6035879019) MaskTree.empty) (MaskTree.node (MaskTree.leaf 265696379)
  MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.leaf 181526338) MaskTree.empty) (MaskTree.node
  (MaskTree.leaf 8324467347) MaskTree.empty))))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.leaf 6418141284) (MaskTree.leaf 5346493120)) MaskTree.empty) (MaskTree.node (MaskTree.node
  (MaskTree.leaf 8414630042) (MaskTree.leaf 8414630234)) MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.leaf 3583967850) MaskTree.empty) MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.leaf
  265696367) MaskTree.empty) MaskTree.empty))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.leaf 3583738474) MaskTree.empty) MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.leaf
  265466991) MaskTree.empty) MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf
  263316802) MaskTree.empty) MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.leaf 231863519)
  MaskTree.empty) MaskTree.empty))))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.leaf 5107146421) (MaskTree.leaf 5611855890)) MaskTree.empty) MaskTree.empty) (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.leaf 2172280449) MaskTree.empty) MaskTree.empty) MaskTree.empty
  )) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 2171821697)
  MaskTree.empty) MaskTree.empty) MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf
  175533691) MaskTree.empty) MaskTree.empty) MaskTree.empty))) (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.leaf 4628320292) (MaskTree.leaf 961666232)) MaskTree.empty)
  MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 3571355742) MaskTree.empty)
  MaskTree.empty) MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf
  3570896990) MaskTree.empty) MaskTree.empty) MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.leaf 8414630035) MaskTree.empty) MaskTree.empty) MaskTree.empty)))))) StepTree.empty)) (StepTree.node
  (StepTree.node (StepTree.leaf (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.leaf 6418141237) (MaskTree.leaf 4273016957)) (MaskTree.node (MaskTree.leaf
  2125570145) (MaskTree.leaf 1051828854))) (MaskTree.node (MaskTree.node (MaskTree.leaf 7469113439) (MaskTree.leaf
  1051828853)) (MaskTree.node (MaskTree.leaf 7385229922) (MaskTree.leaf 1051828855)))) (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.leaf 7474618463) (MaskTree.leaf 1049993845)) (MaskTree.node (MaskTree.leaf
  7390734946) (MaskTree.leaf 1049993847))) (MaskTree.node (MaskTree.node (MaskTree.leaf 8414630065) (MaskTree.leaf
  8414630240)) (MaskTree.node (MaskTree.leaf 8330746549) (MaskTree.leaf 8330746723))))) (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.leaf 6418080304) MaskTree.empty) (MaskTree.node (MaskTree.leaf
  1200575544) MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.leaf 1202668583) MaskTree.empty) (MaskTree.node
  (MaskTree.leaf 261051441) MaskTree.empty))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf
  1198998567) MaskTree.empty) (MaskTree.node (MaskTree.leaf 259216433) MaskTree.empty)) (MaskTree.node (MaskTree.node
  (MaskTree.leaf 250528779) MaskTree.empty) (MaskTree.node (MaskTree.leaf 250528780) MaskTree.empty)))))
  (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 6418137648)
  MaskTree.empty) (MaskTree.node (MaskTree.leaf 1200546872) MaskTree.empty)) (MaskTree.node (MaskTree.node
  (MaskTree.leaf 1202611239) MaskTree.empty) (MaskTree.node (MaskTree.leaf 261022769) MaskTree.empty))) (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.leaf 1198941223) MaskTree.empty) (MaskTree.node (MaskTree.leaf
  259187761) MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.leaf 250500107) MaskTree.empty) (MaskTree.node
  (MaskTree.leaf 250500108) MaskTree.empty)))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.leaf 7240188968) MaskTree.empty) (MaskTree.node (MaskTree.leaf 7003147092) MaskTree.empty)) (MaskTree.node
  (MaskTree.node (MaskTree.leaf 232666116) MaskTree.empty) (MaskTree.node (MaskTree.leaf 8328911502)
  MaskTree.empty))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 234501124) MaskTree.empty
  ) (MaskTree.node (MaskTree.leaf 8330746510) MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.leaf
  234501130) MaskTree.empty) (MaskTree.node (MaskTree.leaf 8330746586) MaskTree.empty)))))) (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 2024909921) (MaskTree.leaf
  967945334)) MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.leaf 7469113442) (MaskTree.leaf
  967945335)) MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 7474618466) (MaskTree.leaf
  966110327)) MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.leaf 8414630069) (MaskTree.leaf
  8414630243)) MaskTree.empty))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf
  7475077176) MaskTree.empty) MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.leaf 177167921)
  MaskTree.empty) MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 175332913)
  MaskTree.empty) MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.leaf 183421964) MaskTree.empty)
  MaskTree.empty)))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf
  7475105848) MaskTree.empty) MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.leaf 177139249)
  MaskTree.empty) MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 175304241)
  MaskTree.empty) MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.leaf 183393292) MaskTree.empty)
  MaskTree.empty))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 7070253908
  ) MaskTree.empty) MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.leaf 8412795022)
  MaskTree.empty) MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 8414630030
  ) MaskTree.empty) MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.leaf 8414630106)
  MaskTree.empty) MaskTree.empty))))))) StepTree.empty) StepTree.empty)))) (StepTree.node (StepTree.node
  (StepTree.node (StepTree.node StepTree.empty (StepTree.node (StepTree.leaf (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 5346496574) (MaskTree.leaf
  4273016965)) (MaskTree.node (MaskTree.leaf 5390626353) (MaskTree.leaf 3199307918))) (MaskTree.node (MaskTree.node
  (MaskTree.leaf 5405310001) (MaskTree.leaf 3184624270)) (MaskTree.node (MaskTree.leaf 7399627013) (MaskTree.leaf
  7399627142)))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 7474876502) (MaskTree.leaf
  3180957835)) (MaskTree.node (MaskTree.leaf 1051828865) (MaskTree.leaf 1051828877))) (MaskTree.node (MaskTree.node
  (MaskTree.leaf 1037145217) (MaskTree.leaf 1037145229)) (MaskTree.node (MaskTree.leaf 8414630165) (MaskTree.leaf
  8414630288))))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 3046084931)
  MaskTree.empty) (MaskTree.node (MaskTree.leaf 1051599528) MaskTree.empty)) (MaskTree.node (MaskTree.node
  (MaskTree.leaf 1036915880) MaskTree.empty) (MaskTree.node (MaskTree.leaf 8414630152) MaskTree.empty)))
  (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 2893779179) MaskTree.empty) (MaskTree.node
  (MaskTree.leaf 1196604501) MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.leaf 1123214933)
  MaskTree.empty) (MaskTree.node (MaskTree.leaf 8414630177) MaskTree.empty))))) (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 3258121335) MaskTree.empty) MaskTree.empty)
  (MaskTree.node (MaskTree.node (MaskTree.leaf 7466719399) MaskTree.empty) MaskTree.empty)) (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.leaf 7460192855) MaskTree.empty) MaskTree.empty) (MaskTree.node
  (MaskTree.node (MaskTree.leaf 6495566668) MaskTree.empty) MaskTree.empty))) (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.leaf 5145129819) MaskTree.empty) MaskTree.empty) (MaskTree.node
  (MaskTree.node (MaskTree.leaf 1201321029) MaskTree.empty) MaskTree.empty)) (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.leaf 1204733079) MaskTree.empty) MaskTree.empty) (MaskTree.node (MaskTree.node
  (MaskTree.leaf 1204733081) MaskTree.empty) MaskTree.empty))))) (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 3243437687) MaskTree.empty) (MaskTree.node
  (MaskTree.leaf 7393329831) MaskTree.empty)) MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.leaf 7474876503) MaskTree.empty) (MaskTree.node (MaskTree.leaf 6466199372) MaskTree.empty))
  MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 5189148507)
  MaskTree.empty) (MaskTree.node (MaskTree.leaf 1157277253) MaskTree.empty)) MaskTree.empty) (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.leaf 1190045847) MaskTree.empty) (MaskTree.node (MaskTree.leaf
  1190045849) MaskTree.empty)) MaskTree.empty))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.leaf 7475105857) MaskTree.empty) MaskTree.empty) MaskTree.empty) (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.leaf 8414629976) MaskTree.empty) MaskTree.empty) MaskTree.empty
  )) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 7187698029)
  MaskTree.empty) MaskTree.empty) MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf
  265696329) MaskTree.empty) MaskTree.empty) MaskTree.empty)))))) StepTree.empty)) (StepTree.node
  StepTree.empty (StepTree.node (StepTree.leaf (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 7475105883) (MaskTree.leaf 7475106127)) (MaskTree.node
  (MaskTree.leaf 7239411535) (MaskTree.leaf 7442076023))) (MaskTree.node (MaskTree.node (MaskTree.leaf
  7470973616) (MaskTree.leaf 5604749150)) (MaskTree.node (MaskTree.leaf 7235454814) (MaskTree.leaf
  8414630276)))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 4014238040) MaskTree.empty)
  (MaskTree.node (MaskTree.leaf 4995655546) MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.leaf
  7235454642) MaskTree.empty) (MaskTree.node (MaskTree.leaf 6192707978) MaskTree.empty)))) (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 7475105902) MaskTree.empty) (MaskTree.node
  (MaskTree.leaf 4022380744) MaskTree.empty)) MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.leaf 4809061747) MaskTree.empty) (MaskTree.node (MaskTree.leaf 4995655560) MaskTree.empty))
  MaskTree.empty))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf
  7239411310) (MaskTree.leaf 4258336968)) MaskTree.empty) MaskTree.empty) MaskTree.empty) (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 5815176525) MaskTree.empty) MaskTree.empty)
  MaskTree.empty) MaskTree.empty))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.leaf 4250075992) (MaskTree.leaf 4526535034)) MaskTree.empty) (MaskTree.node (MaskTree.node
  (MaskTree.leaf 6410052274) (MaskTree.leaf 5604749194)) MaskTree.empty)) MaskTree.empty) MaskTree.empty)
  (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 5161845619) (MaskTree.leaf
  4526535048)) MaskTree.empty) MaskTree.empty) MaskTree.empty) MaskTree.empty)))) StepTree.empty))) (StepTree.node
  (StepTree.node StepTree.empty (StepTree.node (StepTree.leaf (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 5346496607) (MaskTree.leaf
  5346496701)) (MaskTree.node (MaskTree.leaf 3199307953) (MaskTree.leaf 5400019979))) (MaskTree.node (MaskTree.node
  (MaskTree.leaf 3184624305) (MaskTree.leaf 5473413131)) (MaskTree.node (MaskTree.leaf 7399626852) (MaskTree.leaf
  7399627091)))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 5345747537) MaskTree.empty)
  (MaskTree.node (MaskTree.leaf 5800969291) MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.leaf
  5874362443) MaskTree.empty) (MaskTree.node (MaskTree.leaf 5655971563) MaskTree.empty)))) (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 5346435665) MaskTree.empty) (MaskTree.node
  (MaskTree.leaf 5802574923) MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.leaf 5875968075)
  MaskTree.empty) (MaskTree.node (MaskTree.leaf 5655742187) MaskTree.empty))) (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.leaf 6035878988) MaskTree.empty) (MaskTree.node (MaskTree.leaf 246543669)
  MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.leaf 231845685) MaskTree.empty) (MaskTree.node
  (MaskTree.leaf 8339150993) MaskTree.empty))))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.leaf 3115442353) (MaskTree.leaf 5450339339)) MaskTree.empty) (MaskTree.node (MaskTree.node
  (MaskTree.leaf 7452035684) (MaskTree.leaf 7452035923)) MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.leaf 5851288651) MaskTree.empty) MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.leaf
  5691607275) MaskTree.empty) MaskTree.empty))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.leaf 5852894283) MaskTree.empty) MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.leaf
  5691377899) MaskTree.empty) MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf
  263316789) MaskTree.empty) MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.leaf 8391559825)
  MaskTree.empty) MaskTree.empty))))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.leaf 3174141105) (MaskTree.leaf 5479703051)) (MaskTree.node (MaskTree.leaf
  7408013412) (MaskTree.leaf 7408013651))) MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf
  5880652363) MaskTree.empty) (MaskTree.node (MaskTree.leaf 5662261483) MaskTree.empty)) MaskTree.empty))
  (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 5882257995) MaskTree.empty)
  (MaskTree.node (MaskTree.leaf 5662032107) MaskTree.empty)) MaskTree.empty) (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.leaf 233942325) MaskTree.empty) (MaskTree.node (MaskTree.leaf 8347537553)
  MaskTree.empty)) MaskTree.empty))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.leaf 7475105892) (MaskTree.leaf 7475106131)) MaskTree.empty) MaskTree.empty) (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.leaf 5712580843) MaskTree.empty) MaskTree.empty) MaskTree.empty)) (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 5712351467) MaskTree.empty) MaskTree.empty)
  MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 8414630033) MaskTree.empty)
  MaskTree.empty) MaskTree.empty)))))) StepTree.empty)) StepTree.empty)) (StepTree.node (StepTree.node (StepTree.node
  StepTree.empty (StepTree.node (StepTree.leaf (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 5346496578) (MaskTree.leaf 4273016969)) (MaskTree.node
  (MaskTree.leaf 3370806125) (MaskTree.leaf 4328174682))) (MaskTree.node (MaskTree.node (MaskTree.leaf
  3473566573) (MaskTree.leaf 4416255066)) (MaskTree.node (MaskTree.leaf 3473566585) (MaskTree.leaf
  4416255161)))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 5488985771) (MaskTree.leaf
  3180957836)) (MaskTree.node (MaskTree.leaf 2268546748) (MaskTree.leaf 2180695726))) (MaskTree.node (MaskTree.node
  (MaskTree.leaf 2180466364) (MaskTree.leaf 2268776110)) (MaskTree.node (MaskTree.leaf 2400835846) (MaskTree.leaf
  2268776132))))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 2796523677)
  MaskTree.empty) (MaskTree.node (MaskTree.leaf 4328085232) MaskTree.empty)) (MaskTree.node (MaskTree.node
  (MaskTree.leaf 4416165616) MaskTree.empty) (MaskTree.node (MaskTree.leaf 2400868086) MaskTree.empty)))
  (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 2644217965) MaskTree.empty) (MaskTree.node
  (MaskTree.leaf 2298107635) MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.leaf 2400868083)
  MaskTree.empty) (MaskTree.node (MaskTree.leaf 2400868091) MaskTree.empty))))) (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 5712347680) MaskTree.empty) MaskTree.empty)
  MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 5712577246) MaskTree.empty)
  MaskTree.empty) MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf
  5712347877) MaskTree.empty) MaskTree.empty) MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.leaf 8414626428) MaskTree.empty) MaskTree.empty) MaskTree.empty)))) (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 5712351264) MaskTree.empty)
  MaskTree.empty) MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 5712580830)
  MaskTree.empty) MaskTree.empty) MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.leaf 5712351461) MaskTree.empty) MaskTree.empty) MaskTree.empty) (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.leaf 8414630012) MaskTree.empty) MaskTree.empty) MaskTree.empty))) (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 7475105859) MaskTree.empty)
  MaskTree.empty) MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 8414629977)
  MaskTree.empty) MaskTree.empty) MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.leaf 4809527469) MaskTree.empty) MaskTree.empty) MaskTree.empty) (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.leaf 8414630032) MaskTree.empty) MaskTree.empty) MaskTree.empty))))))
  StepTree.empty)) StepTree.empty) (StepTree.node (StepTree.node StepTree.empty (StepTree.node (StepTree.leaf
  (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.leaf 5346496613) (MaskTree.leaf 5346496705)) (MaskTree.node (MaskTree.leaf 6715000356) (MaskTree.leaf
  6715000366))) (MaskTree.node (MaskTree.node (MaskTree.leaf 6729680420) (MaskTree.leaf 6729680430)) (MaskTree.node
  (MaskTree.leaf 7399626854) (MaskTree.leaf 5252147907)))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf
  7474876523) MaskTree.empty) (MaskTree.node (MaskTree.leaf 6715000642) MaskTree.empty)) (MaskTree.node (MaskTree.node
  (MaskTree.leaf 6729680706) MaskTree.empty) (MaskTree.node (MaskTree.leaf 3508492397) MaskTree.empty))))
  (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 7475105899) MaskTree.empty)
  (MaskTree.node (MaskTree.leaf 6714541890) MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.leaf
  6729221954) MaskTree.empty) (MaskTree.node (MaskTree.leaf 3508263021) MaskTree.empty))) (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.leaf 8414630002) MaskTree.empty) (MaskTree.node (MaskTree.leaf
  7117555567) MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.leaf 7132235631) MaskTree.empty) (MaskTree.node
  (MaskTree.leaf 8339150996) MaskTree.empty))))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.leaf 6786286116) (MaskTree.leaf 6786286126)) MaskTree.empty) MaskTree.empty) (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.leaf 6786286402) MaskTree.empty) MaskTree.empty) MaskTree.empty
  )) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 6785827650)
  MaskTree.empty) MaskTree.empty) MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf
  7188841327) MaskTree.empty) MaskTree.empty) MaskTree.empty)))) (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 6786289700) (MaskTree.leaf 6786289710))
  MaskTree.empty) MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 6786289986)
  MaskTree.empty) MaskTree.empty) MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.leaf 6785831234) MaskTree.empty) MaskTree.empty) MaskTree.empty) (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.leaf 7188844911) MaskTree.empty) MaskTree.empty) MaskTree.empty))) (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 7475105894) (MaskTree.leaf
  5346496707)) MaskTree.empty) MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf
  3583971437) MaskTree.empty) MaskTree.empty) MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.leaf 3583742061) MaskTree.empty) MaskTree.empty) MaskTree.empty) (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.leaf 8414630036) MaskTree.empty) MaskTree.empty) MaskTree.empty
  )))))) StepTree.empty)) (StepTree.node (StepTree.node (StepTree.leaf (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 6803030535) (MaskTree.leaf
  3199307903)) (MaskTree.node (MaskTree.leaf 8399949977) (MaskTree.leaf 8399950168))) (MaskTree.node (MaskTree.node
  (MaskTree.leaf 8414630041) (MaskTree.leaf 8414630232)) (MaskTree.node (MaskTree.leaf 8414630147) (MaskTree.leaf
  360346494)))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 6803030839) (MaskTree.leaf
  7474873163)) (MaskTree.node (MaskTree.leaf 1433628960) (MaskTree.leaf 1404243834))) (MaskTree.node (MaskTree.node
  (MaskTree.leaf 1404268832) (MaskTree.leaf 1433603962)) (MaskTree.node (MaskTree.leaf 1972203913) (MaskTree.leaf
  8414630284))))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 7475105849)
  MaskTree.empty) (MaskTree.node (MaskTree.leaf 5921875566) MaskTree.empty)) (MaskTree.node (MaskTree.node
  (MaskTree.leaf 6024636014) MaskTree.empty) (MaskTree.node (MaskTree.leaf 6024636155) MaskTree.empty)))
  (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 7071404346) MaskTree.empty) (MaskTree.node
  (MaskTree.leaf 8399950024) MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.leaf 8414630088)
  MaskTree.empty) (MaskTree.node (MaskTree.leaf 880112520) MaskTree.empty))))) (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 7474872912) MaskTree.empty) MaskTree.empty)
  MaskTree.empty) MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf
  8414629947) MaskTree.empty) MaskTree.empty) MaskTree.empty) MaskTree.empty))) (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 7475105846) (MaskTree.leaf
  7475106117)) MaskTree.empty) MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf
  8414629970) (MaskTree.leaf 8414630221)) MaskTree.empty) MaskTree.empty)) MaskTree.empty) (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 5022384865) MaskTree.empty)
  MaskTree.empty) MaskTree.empty) MaskTree.empty) MaskTree.empty)))) StepTree.empty) StepTree.empty)))))
  (StepTree.node (StepTree.node (StepTree.node (StepTree.node (StepTree.node StepTree.empty (StepTree.node
  (StepTree.leaf (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.leaf 6418141245) (MaskTree.leaf 4273016964)) (MaskTree.node (MaskTree.leaf
  2125570166) (MaskTree.leaf 2125570182))) (MaskTree.node (MaskTree.node (MaskTree.leaf 7469113461) (MaskTree.leaf
  2110890117)) (MaskTree.node (MaskTree.leaf 1051828862) (MaskTree.leaf 1051828871)))) (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.leaf 7474618485) (MaskTree.leaf 2107220101)) (MaskTree.node (MaskTree.leaf
  1049993854) (MaskTree.leaf 1049993863))) (MaskTree.node (MaskTree.node (MaskTree.leaf 7470461109) (MaskTree.leaf
  7470461283)) (MaskTree.node (MaskTree.leaf 8414630164) (MaskTree.leaf 8414630287))))) (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.leaf 7475077182) MaskTree.empty) (MaskTree.node (MaskTree.leaf
  1049535215) MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.leaf 1118785073) MaskTree.empty) (MaskTree.node
  (MaskTree.leaf 6464457528) MaskTree.empty))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf
  1115115057) MaskTree.empty) (MaskTree.node (MaskTree.leaf 6466292536) MaskTree.empty)) (MaskTree.node (MaskTree.node
  (MaskTree.leaf 1123204114) MaskTree.empty) (MaskTree.node (MaskTree.leaf 8414601496) MaskTree.empty))))
  ) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 7475105854)
  MaskTree.empty) (MaskTree.node (MaskTree.leaf 1049449199) MaskTree.empty)) (MaskTree.node (MaskTree.node
  (MaskTree.leaf 1118727729) MaskTree.empty) (MaskTree.node (MaskTree.leaf 6464371512) MaskTree.empty)))
  (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 1115057713) MaskTree.empty) (MaskTree.node
  (MaskTree.leaf 6466206520) MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.leaf 1123146770)
  MaskTree.empty) (MaskTree.node (MaskTree.leaf 8414630168) MaskTree.empty)))) (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.leaf 5191205716) MaskTree.empty) (MaskTree.node (MaskTree.leaf
  1157280770) MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.leaf 1200313928) MaskTree.empty) (MaskTree.node
  (MaskTree.leaf 184203271) MaskTree.empty))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf
  1196643912) MaskTree.empty) (MaskTree.node (MaskTree.leaf 182368263) MaskTree.empty)) (MaskTree.node (MaskTree.node
  (MaskTree.leaf 264947270) MaskTree.empty) (MaskTree.node (MaskTree.leaf 264947280) MaskTree.empty))))))
  (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf
  2024910162) MaskTree.empty) MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.leaf 7469113463)
  MaskTree.empty) MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 7474618487
  ) MaskTree.empty) MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.leaf 8414630071)
  MaskTree.empty) MaskTree.empty))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf
  7475077184) MaskTree.empty) MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.leaf 1118785089)
  MaskTree.empty) MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 1115115073
  ) MaskTree.empty) MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.leaf 264943766)
  MaskTree.empty) MaskTree.empty)))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.leaf 7475105856) MaskTree.empty) MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.leaf
  1118727745) MaskTree.empty) MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf
  1115057729) MaskTree.empty) MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.leaf 264886422)
  MaskTree.empty) MaskTree.empty))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf
  1116692034) MaskTree.empty) MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.leaf 263861280)
  MaskTree.empty) MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 265696288)
  MaskTree.empty) MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.leaf 265696290) MaskTree.empty)
  MaskTree.empty))))))) StepTree.empty)) (StepTree.node StepTree.empty (StepTree.node (StepTree.leaf (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf
  3199307949) (MaskTree.leaf 3461771653)) (MaskTree.node (MaskTree.leaf 3199307955) (MaskTree.leaf
  2255909772))) (MaskTree.node (MaskTree.node (MaskTree.leaf 3184627891) (MaskTree.leaf 2211869580)) (MaskTree.node
  (MaskTree.leaf 8414630148) (MaskTree.leaf 2257974157)))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf
  3583971472) MaskTree.empty) (MaskTree.node (MaskTree.leaf 6035649789) MaskTree.empty)) (MaskTree.node (MaskTree.node
  (MaskTree.leaf 6020969725) MaskTree.empty) (MaskTree.node (MaskTree.leaf 8414400779) MaskTree.empty))))
  (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 3583742096) MaskTree.empty)
  (MaskTree.node (MaskTree.leaf 6035879165) MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.leaf
  6021199101) MaskTree.empty) (MaskTree.node (MaskTree.leaf 8414630155) MaskTree.empty))) (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.leaf 8414630004) MaskTree.empty) (MaskTree.node (MaskTree.leaf
  1957523747) MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.leaf 5070664995) MaskTree.empty) (MaskTree.node
  (MaskTree.leaf 8414630183) MaskTree.empty))))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.leaf 6418137699) (MaskTree.leaf 4541190015)) MaskTree.empty) MaskTree.empty)
  MaskTree.empty) MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.leaf 6418141283) (MaskTree.leaf 4541215103)) MaskTree.empty) MaskTree.empty)
  MaskTree.empty) MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.leaf 7475105896) (MaskTree.leaf 4541215123)) MaskTree.empty) MaskTree.empty) MaskTree.empty)
  MaskTree.empty)))) StepTree.empty))) (StepTree.node (StepTree.node StepTree.empty (StepTree.node (StepTree.leaf
  (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.leaf 7475105882) (MaskTree.leaf 7475106126)) (MaskTree.node (MaskTree.leaf 5550215014) (MaskTree.leaf
  2255888265))) (MaskTree.node (MaskTree.node (MaskTree.leaf 7471206574) (MaskTree.leaf 4535455614)) (MaskTree.node
  (MaskTree.leaf 2379321227) (MaskTree.leaf 2257952650)))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf
  7474876521) MaskTree.empty) (MaskTree.node (MaskTree.leaf 8414400749) MaskTree.empty)) (MaskTree.node (MaskTree.node
  (MaskTree.leaf 6020969721) MaskTree.empty) (MaskTree.node (MaskTree.leaf 8414400777) MaskTree.empty))))
  (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 7475105897) MaskTree.empty)
  (MaskTree.node (MaskTree.leaf 8414630125) MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.leaf
  6021199097) MaskTree.empty) (MaskTree.node (MaskTree.leaf 8414630153) MaskTree.empty))) (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.leaf 5960396432) MaskTree.empty) (MaskTree.node (MaskTree.leaf
  8414630141) MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.leaf 5070664989) MaskTree.empty) (MaskTree.node
  (MaskTree.leaf 8414630179) MaskTree.empty))))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.leaf 7475105888) (MaskTree.leaf 4541190013)) (MaskTree.node (MaskTree.leaf
  5146251582) (MaskTree.leaf 2394001288))) MaskTree.empty) MaskTree.empty) MaskTree.empty)) (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 7475105884) (MaskTree.leaf
  6418141431)) MaskTree.empty) MaskTree.empty) MaskTree.empty) MaskTree.empty) (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 7475105891) (MaskTree.leaf 4541190034))
  MaskTree.empty) MaskTree.empty) MaskTree.empty) MaskTree.empty)))) StepTree.empty)) StepTree.empty)) (StepTree.node
  (StepTree.node (StepTree.node StepTree.empty (StepTree.node (StepTree.leaf (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 4273016897) (MaskTree.leaf
  4273016968)) (MaskTree.node (MaskTree.leaf 3199307864) (MaskTree.leaf 4328174665))) (MaskTree.node (MaskTree.node
  (MaskTree.leaf 7068418711) (MaskTree.leaf 3184627855)) (MaskTree.node (MaskTree.leaf 1972203907) (MaskTree.leaf
  4328174766)))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 7070257303) (MaskTree.leaf
  3180954255)) (MaskTree.node (MaskTree.leaf 4416990083) (MaskTree.leaf 4326336174))) (MaskTree.node (MaskTree.node
  (MaskTree.leaf 1939173727) (MaskTree.leaf 8414630242)) (MaskTree.node (MaskTree.leaf 1417113798) (MaskTree.leaf
  330527481))))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 2928644329)
  MaskTree.empty) (MaskTree.node (MaskTree.leaf 8414630124) MaskTree.empty)) (MaskTree.node (MaskTree.node
  (MaskTree.leaf 7068418901) MaskTree.empty) (MaskTree.node (MaskTree.leaf 1404702543) MaskTree.empty)))
  (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 7070257493) MaskTree.empty) (MaskTree.node
  (MaskTree.leaf 1406562639) MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.leaf 8414630089)
  MaskTree.empty) (MaskTree.node (MaskTree.leaf 1417113800) MaskTree.empty))))) (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 7068418710) MaskTree.empty) MaskTree.empty)
  MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 7070257305) MaskTree.empty)
  MaskTree.empty) MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf
  2781840027) MaskTree.empty) MaskTree.empty) MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.leaf 7070257496) MaskTree.empty) MaskTree.empty) MaskTree.empty)))) (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 7070257302) MaskTree.empty)
  MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.leaf 7068418713) MaskTree.empty) MaskTree.empty
  )) MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf
  2776338587) MaskTree.empty) MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.leaf 7068418904)
  MaskTree.empty) MaskTree.empty)) MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.leaf 4627861542) MaskTree.empty) MaskTree.empty) MaskTree.empty)
  MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 3570896992)
  MaskTree.empty) MaskTree.empty) MaskTree.empty) MaskTree.empty))))) StepTree.empty)) (StepTree.node
  StepTree.empty (StepTree.node (StepTree.leaf (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 5346496629) (MaskTree.leaf 5346496716)) (MaskTree.node
  (MaskTree.leaf 3199307957) (MaskTree.leaf 5391633420))) (MaskTree.node (MaskTree.node (MaskTree.leaf
  4399671819) (MaskTree.leaf 4382991882)) (MaskTree.node (MaskTree.leaf 7399626944) (MaskTree.leaf
  7399627113)))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 6417653846) MaskTree.empty)
  (MaskTree.node (MaskTree.leaf 7393100417) MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.leaf
  3458083411) MaskTree.empty) (MaskTree.node (MaskTree.leaf 242626133) MaskTree.empty)))) (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 6418112598) MaskTree.empty) (MaskTree.node
  (MaskTree.leaf 7393329793) MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.leaf 3457395283)
  MaskTree.empty) (MaskTree.node (MaskTree.leaf 242396757) MaskTree.empty))) (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.leaf 1173466421) MaskTree.empty) (MaskTree.node (MaskTree.leaf 1138127949)
  MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.leaf 1201005876) MaskTree.empty) (MaskTree.node
  (MaskTree.leaf 257288503) MaskTree.empty))))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.leaf 3115442357) (MaskTree.leaf 5441952780)) MaskTree.empty) (MaskTree.node (MaskTree.node
  (MaskTree.leaf 7466719424) (MaskTree.leaf 7466719593)) MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.leaf 7460192897) MaskTree.empty) MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.leaf
  175533653) MaskTree.empty) MaskTree.empty))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.leaf 7460422273) MaskTree.empty) MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.leaf
  175304277) MaskTree.empty) MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf
  1205220429) MaskTree.empty) MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.leaf 240515383)
  MaskTree.empty) MaskTree.empty))))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.leaf 3174141280) MaskTree.empty) (MaskTree.node (MaskTree.leaf 7408013432)
  MaskTree.empty)) MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 4794589255
  ) MaskTree.empty) (MaskTree.node (MaskTree.leaf 183888023) MaskTree.empty)) MaskTree.empty)) (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 4795965511) MaskTree.empty) (MaskTree.node
  (MaskTree.leaf 183429271) MaskTree.empty)) MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.leaf 4795965611) MaskTree.empty) (MaskTree.node (MaskTree.leaf 231863518) MaskTree.empty))
  MaskTree.empty))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf
  7475105912) MaskTree.empty) MaskTree.empty) MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.leaf 250980503) MaskTree.empty) MaskTree.empty) MaskTree.empty)) (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.leaf 250521751) MaskTree.empty) MaskTree.empty) MaskTree.empty)
  (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 265409758) MaskTree.empty) MaskTree.empty)
  MaskTree.empty)))))) StepTree.empty))) (StepTree.node (StepTree.node StepTree.empty (StepTree.node (StepTree.leaf
  (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.leaf 4273016988) (MaskTree.leaf 4273017024)) (MaskTree.node (MaskTree.leaf 3350860929) (MaskTree.leaf
  5509113429))) (MaskTree.node (MaskTree.node (MaskTree.leaf 6632665194) (MaskTree.leaf 6515192480)) (MaskTree.node
  (MaskTree.leaf 4567514434) (MaskTree.leaf 5489935623)))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf
  3466495105) MaskTree.empty) (MaskTree.node (MaskTree.leaf 5668812877) MaskTree.empty)) (MaskTree.node (MaskTree.node
  (MaskTree.leaf 4567553733) MaskTree.empty) (MaskTree.node (MaskTree.leaf 3493776721) MaskTree.empty))))
  (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 7475105898) MaskTree.empty)
  (MaskTree.node (MaskTree.leaf 5096122053) MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.leaf
  8414630050) MaskTree.empty) (MaskTree.node (MaskTree.leaf 3895184628) MaskTree.empty))) (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.leaf 4825591106) MaskTree.empty) (MaskTree.node (MaskTree.leaf
  3886067025) MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.leaf 231616244) MaskTree.empty) (MaskTree.node
  (MaskTree.leaf 8414630180) MaskTree.empty))))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.leaf 3428511936) (MaskTree.leaf 5611848762)) MaskTree.empty) MaskTree.empty) (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.leaf 6299915861) MaskTree.empty) MaskTree.empty) MaskTree.empty
  )) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 7473267360)
  MaskTree.empty) MaskTree.empty) MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf
  6014403847) MaskTree.empty) MaskTree.empty) MaskTree.empty)))) (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 3486916658) (MaskTree.leaf 4423885367))
  MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.leaf 3472236655) (MaskTree.leaf 4478853461))
  MaskTree.empty)) MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf
  7475105903) MaskTree.empty) MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.leaf 8414630053)
  MaskTree.empty) MaskTree.empty)) MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.leaf 4628316727) (MaskTree.leaf 6418141432)) MaskTree.empty) MaskTree.empty)
  MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 5191209301)
  MaskTree.empty) MaskTree.empty) MaskTree.empty) MaskTree.empty))))) StepTree.empty)) (StepTree.node (StepTree.node
  (StepTree.leaf (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.leaf 5346496568) (MaskTree.leaf 4273016958)) (MaskTree.node (MaskTree.leaf
  4434357809) (MaskTree.leaf 6592026184))) (MaskTree.node (MaskTree.node (MaskTree.leaf 6311201948) (MaskTree.leaf
  6311202053)) (MaskTree.node (MaskTree.leaf 5640255539) (MaskTree.leaf 5518288625)))) (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.leaf 6938133067) (MaskTree.leaf 2123735169)) (MaskTree.node (MaskTree.leaf
  1433628907) (MaskTree.leaf 4443722903))) (MaskTree.node (MaskTree.node (MaskTree.leaf 2298107498) (MaskTree.leaf
  883782487)) (MaskTree.node (MaskTree.leaf 328921694) (MaskTree.leaf 7538105487))))) (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.leaf 2796520092) MaskTree.empty) (MaskTree.node (MaskTree.leaf
  5228995240) MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.leaf 8414630049) MaskTree.empty) (MaskTree.node
  (MaskTree.leaf 7538105513) MaskTree.empty))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf
  2644214378) MaskTree.empty) (MaskTree.node (MaskTree.leaf 1204991104) MaskTree.empty)) (MaskTree.node (MaskTree.node
  (MaskTree.leaf 265208992) MaskTree.empty) (MaskTree.node (MaskTree.leaf 265208996) MaskTree.empty)))))
  (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 5346492977)
  MaskTree.empty) MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.leaf 4463721640) MaskTree.empty
  ) MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 1204933867)
  MaskTree.empty) MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.leaf 1404268672) MaskTree.empty
  ) MaskTree.empty))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf
  6036423731) MaskTree.empty) MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.leaf 8414630057)
  MaskTree.empty) MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 263861342)
  MaskTree.empty) MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.leaf 347042468) MaskTree.empty)
  MaskTree.empty))))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.leaf 3243437694) (MaskTree.leaf 8414630200)) MaskTree.empty) MaskTree.empty) (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.leaf 1115057793) (MaskTree.leaf 8414630220)) MaskTree.empty) MaskTree.empty))
  (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 6246141701) MaskTree.empty)
  MaskTree.empty) MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 7070257495)
  MaskTree.empty) MaskTree.empty) MaskTree.empty))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.leaf 6938133064) MaskTree.empty) MaskTree.empty) MaskTree.empty) (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.leaf 4655612567) MaskTree.empty) MaskTree.empty) MaskTree.empty
  )) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 5881168625)
  MaskTree.empty) MaskTree.empty) MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf
  8414630031) MaskTree.empty) MaskTree.empty) MaskTree.empty)))))) StepTree.empty) StepTree.empty)))) (StepTree.node
  (StepTree.node (StepTree.node (StepTree.node StepTree.empty (StepTree.node (StepTree.leaf (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf
  6418141247) (MaskTree.leaf 4273016966)) (MaskTree.node (MaskTree.leaf 4436196379) (MaskTree.leaf
  4328174593))) (MaskTree.node (MaskTree.node (MaskTree.leaf 5391730180) (MaskTree.leaf 1051828878)) (MaskTree.node
  (MaskTree.leaf 3370805832) (MaskTree.leaf 2180695584)))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf
  5400905220) (MaskTree.leaf 1049993870)) (MaskTree.node (MaskTree.leaf 3361630792) (MaskTree.leaf
  2178860576))) (MaskTree.node (MaskTree.node (MaskTree.leaf 2180466212) (MaskTree.leaf 8414630241)) (MaskTree.node
  (MaskTree.leaf 2298075180) (MaskTree.leaf 2180695595))))) (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.leaf 6248001876) MaskTree.empty) (MaskTree.node (MaskTree.leaf 2298107394)
  MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.leaf 2177882163) MaskTree.empty) (MaskTree.node
  (MaskTree.leaf 2298107425) MaskTree.empty))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf
  2172377139) MaskTree.empty) (MaskTree.node (MaskTree.leaf 2296272417) MaskTree.empty)) (MaskTree.node (MaskTree.node
  (MaskTree.leaf 2180466222) MaskTree.empty) (MaskTree.node (MaskTree.leaf 2298107437) MaskTree.empty))))
  ) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 6418137664)
  MaskTree.empty) MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.leaf 2024630619) MaskTree.empty
  ) MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 2020960603)
  MaskTree.empty) MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.leaf 8414626488) MaskTree.empty
  ) MaskTree.empty))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf
  2020272513) MaskTree.empty) MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.leaf 1200314097)
  MaskTree.empty) MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 1196644081
  ) MaskTree.empty) MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.leaf 264947370)
  MaskTree.empty) MaskTree.empty))))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.leaf 6418141248) MaskTree.empty) MaskTree.empty) (MaskTree.node (MaskTree.node
  (MaskTree.leaf 2024623451) MaskTree.empty) MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.leaf 2020953435) MaskTree.empty) MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.leaf
  8414630072) MaskTree.empty) MaskTree.empty))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.leaf 2020265345) MaskTree.empty) MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.leaf
  1200306929) MaskTree.empty) MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf
  1196636913) MaskTree.empty) MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.leaf 264943786)
  MaskTree.empty) MaskTree.empty)))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.leaf 7475105858) MaskTree.empty) MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.leaf
  1200221037) MaskTree.empty) MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf
  1196551021) MaskTree.empty) MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.leaf 264886528)
  MaskTree.empty) MaskTree.empty))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf
  1198217474) MaskTree.empty) MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.leaf 263861338)
  MaskTree.empty) MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 265696346)
  MaskTree.empty) MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.leaf 265696348) MaskTree.empty)
  MaskTree.empty))))))) StepTree.empty)) (StepTree.node StepTree.empty (StepTree.node (StepTree.leaf (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf
  4273016991) (MaskTree.leaf 4443776595)) (MaskTree.node (MaskTree.leaf 4727220819) (MaskTree.leaf
  5518779700))) (MaskTree.node (MaskTree.node (MaskTree.leaf 4258308250) (MaskTree.leaf 5489935471)) (MaskTree.node
  (MaskTree.leaf 6310972527) (MaskTree.leaf 3371361606)))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf
  5247445587) MaskTree.empty) (MaskTree.node (MaskTree.leaf 5668759348) MaskTree.empty)) (MaskTree.node (MaskTree.node
  (MaskTree.leaf 6293636719) MaskTree.empty) (MaskTree.node (MaskTree.leaf 3521276742) MaskTree.empty))))
  (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 5331787859) MaskTree.empty)
  MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.leaf 5875975279) MaskTree.empty) MaskTree.empty
  )) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 5853209908) MaskTree.empty)
  MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.leaf 3940837702) MaskTree.empty) MaskTree.empty
  )))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf
  4249936026) (MaskTree.leaf 5496214639)) (MaskTree.node (MaskTree.leaf 6317251695) (MaskTree.leaf
  3369268550))) MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 6299915887)
  MaskTree.empty) (MaskTree.node (MaskTree.leaf 3519183686) MaskTree.empty)) MaskTree.empty)) (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 5882254447) MaskTree.empty) MaskTree.empty)
  MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 3938744646) MaskTree.empty)
  MaskTree.empty) MaskTree.empty)))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.leaf 4426408531) (MaskTree.leaf 5552103732)) MaskTree.empty) (MaskTree.node (MaskTree.node
  (MaskTree.leaf 6411862127) (MaskTree.leaf 3405144390)) MaskTree.empty)) MaskTree.empty) (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 5971173684) MaskTree.empty) MaskTree.empty)
  (MaskTree.node (MaskTree.node (MaskTree.leaf 3857244486) MaskTree.empty) MaskTree.empty))
  MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf
  6418141295) (MaskTree.leaf 3403051334)) MaskTree.empty) MaskTree.empty) MaskTree.empty) (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 3855151430) MaskTree.empty) MaskTree.empty)
  MaskTree.empty) MaskTree.empty))))) StepTree.empty))) (StepTree.node (StepTree.node StepTree.empty (StepTree.node
  (StepTree.leaf (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.leaf 6418141281) (MaskTree.leaf 5346496702)) (MaskTree.node (MaskTree.leaf
  5228475582) (MaskTree.leaf 1051828918))) (MaskTree.node (MaskTree.node (MaskTree.leaf 6410052273) (MaskTree.leaf
  1051828917)) (MaskTree.node (MaskTree.leaf 933807797) (MaskTree.leaf 1051828919)))) (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.leaf 6299890786) MaskTree.empty) (MaskTree.node (MaskTree.leaf 1201321086)
  MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.leaf 1203385444) MaskTree.empty) (MaskTree.node
  (MaskTree.leaf 261796984) MaskTree.empty)))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.leaf 6300120162) MaskTree.empty) (MaskTree.node (MaskTree.leaf 1201091710) MaskTree.empty)) (MaskTree.node
  (MaskTree.node (MaskTree.leaf 1202926692) MaskTree.empty) (MaskTree.node (MaskTree.leaf 261567608)
  MaskTree.empty))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 7239644261)
  MaskTree.empty) (MaskTree.node (MaskTree.leaf 261796985) MaskTree.empty)) (MaskTree.node (MaskTree.node
  (MaskTree.leaf 181533220) MaskTree.empty) (MaskTree.node (MaskTree.leaf 7235454817) MaskTree.empty)))))
  (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 6418137698) (MaskTree.leaf
  2022533758)) MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.leaf 2024630372) (MaskTree.leaf
  965569144)) MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 259703964)
  MaskTree.empty) MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.leaf 293558322) MaskTree.empty)
  MaskTree.empty))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 259474588)
  MaskTree.empty) MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.leaf 293328946) MaskTree.empty)
  MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 175537203) MaskTree.empty)
  MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.leaf 181533231) MaskTree.empty) MaskTree.empty)
  )))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf
  6418141282) (MaskTree.leaf 2022530174)) MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.leaf
  2024623204) (MaskTree.leaf 965565560)) MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf
  259696796) MaskTree.empty) MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.leaf 293554738)
  MaskTree.empty) MaskTree.empty))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf
  259467420) MaskTree.empty) MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.leaf 293325362)
  MaskTree.empty) MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 175533619)
  MaskTree.empty) MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.leaf 181526063) MaskTree.empty)
  MaskTree.empty)))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf
  7475105893) (MaskTree.leaf 965569145)) MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.leaf
  299812388) (MaskTree.leaf 7471206753)) MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf
  293558323) MaskTree.empty) MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.leaf 299812399)
  MaskTree.empty) MaskTree.empty))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf
  293328947) MaskTree.empty) MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.leaf 299353647)
  MaskTree.empty) MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 8414630034
  ) MaskTree.empty) MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.leaf 8414630107)
  MaskTree.empty) MaskTree.empty))))))) StepTree.empty)) (StepTree.node (StepTree.node (StepTree.leaf (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf
  4273016883) (MaskTree.leaf 4273016955)) (MaskTree.node (MaskTree.leaf 6216978754) (MaskTree.leaf
  8414630255))) (MaskTree.node (MaskTree.node (MaskTree.leaf 7466206814) (MaskTree.leaf 7466207057)) (MaskTree.node
  (MaskTree.leaf 8412795124) (MaskTree.leaf 8412795260)))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf
  7468041822) (MaskTree.leaf 7468042065)) (MaskTree.node (MaskTree.leaf 8414630132) (MaskTree.leaf
  8414630268))) (MaskTree.node (MaskTree.node (MaskTree.leaf 6411077229) (MaskTree.leaf 5484394767)) (MaskTree.node
  (MaskTree.leaf 8414630162) (MaskTree.leaf 8414630283))))) (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.leaf 8414629934) MaskTree.empty) MaskTree.empty) (MaskTree.node (MaskTree.node
  (MaskTree.leaf 8412794992) MaskTree.empty) MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.leaf 8414630000) MaskTree.empty) MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.leaf
  648901363) MaskTree.empty) MaskTree.empty)))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.leaf 7475102263) (MaskTree.leaf 4675572032)) (MaskTree.node (MaskTree.leaf
  3618836809) (MaskTree.leaf 4692316502))) MaskTree.empty) MaskTree.empty) (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.leaf 4745302210) MaskTree.empty) MaskTree.empty) MaskTree.empty
  ) MaskTree.empty))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.leaf 7475105839) MaskTree.empty) (MaskTree.node (MaskTree.leaf 8414630111) MaskTree.empty))
  MaskTree.empty) MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf
  5969080641) MaskTree.empty) MaskTree.empty) MaskTree.empty) MaskTree.empty)) (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 5073768810) MaskTree.empty) (MaskTree.node
  (MaskTree.leaf 2928644462) MaskTree.empty)) MaskTree.empty) MaskTree.empty) (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.leaf 2928644468) MaskTree.empty) MaskTree.empty) MaskTree.empty
  ) MaskTree.empty))))) StepTree.empty) StepTree.empty))) (StepTree.node (StepTree.node (StepTree.node
  StepTree.empty (StepTree.node (StepTree.leaf (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 4273016899) (MaskTree.leaf 4273016970)) (MaskTree.node
  (MaskTree.leaf 3199307865) (MaskTree.leaf 3199307920))) (MaskTree.node (MaskTree.node (MaskTree.leaf
  3184627801) (MaskTree.leaf 3184627856)) (MaskTree.node (MaskTree.leaf 8396279987) (MaskTree.leaf
  1417113885)))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 3180957785) (MaskTree.leaf
  3180957840)) (MaskTree.node (MaskTree.leaf 8399950003) (MaskTree.leaf 1420783901))) (MaskTree.node (MaskTree.node
  (MaskTree.leaf 8414630067) (MaskTree.leaf 1435463965)) (MaskTree.node (MaskTree.leaf 8414630166) (MaskTree.leaf
  8414630289))))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 2662568039)
  MaskTree.empty) (MaskTree.node (MaskTree.leaf 8383434865) MaskTree.empty)) (MaskTree.node (MaskTree.node
  (MaskTree.leaf 8412794993) MaskTree.empty) (MaskTree.node (MaskTree.leaf 898462604) MaskTree.empty))) (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.leaf 8414630001) MaskTree.empty) (MaskTree.node (MaskTree.leaf
  896627596) MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.leaf 867267468) MaskTree.empty) (MaskTree.node
  (MaskTree.leaf 8414630178) MaskTree.empty))))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.leaf 6382355260) MaskTree.empty) MaskTree.empty) MaskTree.empty)
  MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 5747213032)
  MaskTree.empty) MaskTree.empty) MaskTree.empty) MaskTree.empty))) (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 6382358844) MaskTree.empty) MaskTree.empty)
  MaskTree.empty) MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf
  5747216616) MaskTree.empty) MaskTree.empty) MaskTree.empty) MaskTree.empty)) (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 7475105860) MaskTree.empty) MaskTree.empty)
  MaskTree.empty) MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf
  3602092136) MaskTree.empty) MaskTree.empty) MaskTree.empty) MaskTree.empty))))) StepTree.empty))
  StepTree.empty) (StepTree.node (StepTree.node StepTree.empty (StepTree.node (StepTree.leaf (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf
  3199307948) (MaskTree.leaf 3199307970)) (MaskTree.node (MaskTree.leaf 2389897567) (MaskTree.leaf
  3199307977))) (MaskTree.node (MaskTree.node (MaskTree.leaf 2345857375) (MaskTree.leaf 3184627913)) (MaskTree.node
  (MaskTree.leaf 1417318162) (MaskTree.leaf 360346491)))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf
  7474872940) MaskTree.empty) (MaskTree.node (MaskTree.leaf 8399717027) MaskTree.empty)) (MaskTree.node (MaskTree.node
  (MaskTree.leaf 8414397091) MaskTree.empty) (MaskTree.node (MaskTree.leaf 8414397194) MaskTree.empty))))
  (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 7475105900) MaskTree.empty)
  (MaskTree.node (MaskTree.leaf 8399949987) MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.leaf
  8414630051) MaskTree.empty) (MaskTree.node (MaskTree.leaf 8414630154) MaskTree.empty))) (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.leaf 8414630003) MaskTree.empty) (MaskTree.node (MaskTree.leaf
  8399950026) MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.leaf 8414630090) MaskTree.empty) (MaskTree.node
  (MaskTree.leaf 8414630181) MaskTree.empty))))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.leaf 7474872925) (MaskTree.leaf 7474873168)) MaskTree.empty) MaskTree.empty)
  MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 5192356154)
  MaskTree.empty) MaskTree.empty) MaskTree.empty) MaskTree.empty))) (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 7475105885) (MaskTree.leaf 7475106128))
  MaskTree.empty) MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 5191205690)
  MaskTree.empty) MaskTree.empty) MaskTree.empty)) MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.leaf 5290758508) (MaskTree.leaf 4535021925)) MaskTree.empty)
  MaskTree.empty) MaskTree.empty) MaskTree.empty)))) StepTree.empty)) (StepTree.node (StepTree.node (StepTree.leaf
  (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.leaf 7475105844) (MaskTree.leaf 7475106116)) (MaskTree.node (MaskTree.leaf 7238325572) (MaskTree.leaf
  8117358770))) (MaskTree.node (MaskTree.node (MaskTree.leaf 7078744388) (MaskTree.leaf 7470973785)) (MaskTree.node
  (MaskTree.leaf 8262259890) (MaskTree.leaf 1819833738)))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf
  7188780356) (MaskTree.leaf 8150388914)) (MaskTree.node (MaskTree.leaf 7237831001) (MaskTree.leaf
  1707962762))) (MaskTree.node (MaskTree.node (MaskTree.leaf 8414630066) (MaskTree.leaf 1852863882)) (MaskTree.node
  (MaskTree.leaf 1972203914) (MaskTree.leaf 8414630285))))) (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.leaf 4001926981) MaskTree.empty) (MaskTree.node (MaskTree.leaf 4018703693)
  MaskTree.empty)) MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 3936128333
  ) MaskTree.empty) (MaskTree.node (MaskTree.leaf 8414630140) MaskTree.empty)) MaskTree.empty))) (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 4258336827) MaskTree.empty)
  MaskTree.empty) MaskTree.empty) MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.leaf 4803825522) MaskTree.empty) MaskTree.empty) MaskTree.empty) MaskTree.empty))) (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 4115891013) (MaskTree.leaf
  3044249933)) MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.leaf 2647888205) (MaskTree.leaf
  6410052348)) MaskTree.empty)) MaskTree.empty) MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.leaf 5161845618) MaskTree.empty) MaskTree.empty) MaskTree.empty
  ) MaskTree.empty) MaskTree.empty)))) StepTree.empty) StepTree.empty))))))

theorem step7b_valid : checkStepRange 7 27 54 410 canonCodes7 canonCodes8 stepTree7b = true := by
  decide

end Erdos128

end
