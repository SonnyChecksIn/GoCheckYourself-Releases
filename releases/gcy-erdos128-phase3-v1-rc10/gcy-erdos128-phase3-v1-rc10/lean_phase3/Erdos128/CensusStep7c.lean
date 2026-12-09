module

public import Erdos128.CensusCodes

@[expose] public section

namespace Erdos128

/-! # Canonical Census Extension Shard (`k = 7 -> 8`, `i in [54, 81)`) -/

def stepTree7c : StepTree :=
  (StepTree.node (StepTree.node (StepTree.node (StepTree.node (StepTree.node (StepTree.node (StepTree.node
  StepTree.empty (StepTree.leaf (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.leaf 5346496645) (MaskTree.leaf 5346496726)) (MaskTree.node (MaskTree.leaf
  4317895692) (MaskTree.leaf 3199307994))) (MaskTree.node (MaskTree.node (MaskTree.leaf 4332579340) (MaskTree.leaf
  3184624346)) (MaskTree.node (MaskTree.leaf 7399627036) (MaskTree.leaf 7399627159)))) (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.leaf 7474876555) MaskTree.empty) (MaskTree.node (MaskTree.leaf 1051828947)
  MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.leaf 1037145299) MaskTree.empty) (MaskTree.node
  (MaskTree.leaf 7399397665) MaskTree.empty)))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.leaf 7475105931) MaskTree.empty) (MaskTree.node (MaskTree.leaf 1051599571) MaskTree.empty)) (MaskTree.node
  (MaskTree.node (MaskTree.leaf 1036915923) MaskTree.empty) (MaskTree.node (MaskTree.leaf 7399627041)
  MaskTree.empty))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 7475105937)
  MaskTree.empty) (MaskTree.node (MaskTree.leaf 1154854711) MaskTree.empty)) (MaskTree.node (MaskTree.node
  (MaskTree.leaf 1184232759) MaskTree.empty) (MaskTree.node (MaskTree.leaf 1138127954) MaskTree.empty))))
  ) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 3115442531)
  MaskTree.empty) MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.leaf 7466719442) MaskTree.empty
  ) MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 7460192909)
  MaskTree.empty) MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.leaf 257281177) MaskTree.empty)
  MaskTree.empty))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 7460422285
  ) MaskTree.empty) MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.leaf 256822425)
  MaskTree.empty) MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 1190243038
  ) MaskTree.empty) MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.leaf 1184232765)
  MaskTree.empty) MaskTree.empty))))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.leaf 3174141283) MaskTree.empty) (MaskTree.node (MaskTree.leaf 7393329874)
  MaskTree.empty)) MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 7474876557
  ) MaskTree.empty) (MaskTree.node (MaskTree.leaf 183888025) MaskTree.empty)) MaskTree.empty)) (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 7475105933) MaskTree.empty) (MaskTree.node
  (MaskTree.leaf 183429273) MaskTree.empty)) MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.leaf 1204933854) MaskTree.empty) (MaskTree.node (MaskTree.leaf 1154854717) MaskTree.empty))
  MaskTree.empty))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf
  7475105928) MaskTree.empty) MaskTree.empty) MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.leaf 1204991049) MaskTree.empty) MaskTree.empty) MaskTree.empty)) (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.leaf 1205220425) MaskTree.empty) MaskTree.empty) MaskTree.empty
  ) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 1129741401) MaskTree.empty)
  MaskTree.empty) MaskTree.empty))))))) StepTree.empty) (StepTree.node (StepTree.node StepTree.empty (StepTree.leaf
  (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.leaf 4273017096) (MaskTree.leaf 4273017121)) (MaskTree.node (MaskTree.leaf 4146157857) (MaskTree.leaf
  5510952018))) (MaskTree.node (MaskTree.node (MaskTree.leaf 5237234818) MaskTree.empty) (MaskTree.node (MaskTree.leaf
  5655641914) MaskTree.empty))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 5239073410)
  MaskTree.empty) (MaskTree.node (MaskTree.leaf 5666666298) MaskTree.empty)) (MaskTree.node (MaskTree.node
  (MaskTree.leaf 6293636809) MaskTree.empty) (MaskTree.node (MaskTree.leaf 4582233800) MaskTree.empty))))
  (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 2568968372) MaskTree.empty)
  MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.leaf 5808868682) MaskTree.empty) MaskTree.empty
  )) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 5819885898) MaskTree.empty)
  MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.leaf 5819885947) MaskTree.empty) MaskTree.empty
  )))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf
  4424569986) (MaskTree.leaf 5544742202)) MaskTree.empty) MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.leaf 4408054950) MaskTree.empty) MaskTree.empty) MaskTree.empty)) (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.leaf 5697445706) MaskTree.empty) MaskTree.empty) MaskTree.empty
  ) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 5817792887) MaskTree.empty)
  MaskTree.empty) MaskTree.empty)))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.leaf 4426408578) (MaskTree.leaf 5552103738)) MaskTree.empty) (MaskTree.node (MaskTree.node
  (MaskTree.leaf 6294421670) MaskTree.empty) MaskTree.empty)) MaskTree.empty) (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.leaf 5701137226) MaskTree.empty) MaskTree.empty) (MaskTree.node
  (MaskTree.node (MaskTree.leaf 5808607095) MaskTree.empty) MaskTree.empty)) MaskTree.empty)) (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 6418141385) (MaskTree.leaf
  4470567112)) MaskTree.empty) MaskTree.empty) MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.leaf 5701137275) MaskTree.empty) MaskTree.empty) MaskTree.empty)
  MaskTree.empty)))))) StepTree.empty)) (StepTree.node (StepTree.node (StepTree.node StepTree.empty (StepTree.leaf
  (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.leaf 5346496751) (MaskTree.leaf 4273017087)) (MaskTree.node (MaskTree.leaf 5103254328) (MaskTree.leaf
  5391497223))) (MaskTree.node (MaskTree.node (MaskTree.leaf 2297358503) MaskTree.empty) (MaskTree.node (MaskTree.leaf
  5655741985) MaskTree.empty))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 6592026195) (MaskTree.leaf
  2123735251)) (MaskTree.node (MaskTree.leaf 6592026197) (MaskTree.leaf 4443722905))) (MaskTree.node (MaskTree.node
  (MaskTree.leaf 2298107520) MaskTree.empty) (MaskTree.node (MaskTree.leaf 3508488782) MaskTree.empty))))
  (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 6418112680) MaskTree.empty)
  (MaskTree.node (MaskTree.leaf 2123276552) MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.leaf
  7384943273) MaskTree.empty) (MaskTree.node (MaskTree.leaf 3508259419) MaskTree.empty))) (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.leaf 1204991087) MaskTree.empty) (MaskTree.node (MaskTree.leaf
  1204991106) MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.leaf 1183756117) MaskTree.empty) (MaskTree.node
  (MaskTree.leaf 1183756120) MaskTree.empty))))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.leaf 6418141351) MaskTree.empty) MaskTree.empty) (MaskTree.node (MaskTree.node
  (MaskTree.leaf 5808818245) MaskTree.empty) MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.leaf 2344251520) MaskTree.empty) MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.leaf
  1204933868) MaskTree.empty) MaskTree.empty))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.leaf 7475105961) MaskTree.empty) MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.leaf
  5840278768) MaskTree.empty) MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf
  1196346709) MaskTree.empty) MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.leaf 242626376)
  MaskTree.empty) MaskTree.empty))))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.leaf 5199696184) (MaskTree.leaf 5443920391)) MaskTree.empty) MaskTree.empty) (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.leaf 6638170197) (MaskTree.leaf 4475183257)) MaskTree.empty)
  MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 2018430216)
  MaskTree.empty) MaskTree.empty) MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf
  1114828418) MaskTree.empty) MaskTree.empty) MaskTree.empty))) (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.leaf 5697667617) MaskTree.empty) MaskTree.empty) MaskTree.empty
  ) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 3583967822) MaskTree.empty)
  MaskTree.empty) MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf
  3583738459) MaskTree.empty) MaskTree.empty) MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.leaf 1196346712) MaskTree.empty) MaskTree.empty) MaskTree.empty))))))) StepTree.empty) (StepTree.node
  StepTree.empty (StepTree.node (StepTree.leaf (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 5346496633) (MaskTree.leaf 5346496719)) (MaskTree.node
  (MaskTree.leaf 3199307960) (MaskTree.leaf 5401819306))) (MaskTree.node (MaskTree.node (MaskTree.leaf
  3184627896) (MaskTree.leaf 5489899690)) (MaskTree.node (MaskTree.leaf 7399626947) (MaskTree.leaf
  5489899788)))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 7474876539) MaskTree.empty)
  (MaskTree.node (MaskTree.leaf 2268711687) MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.leaf
  2180631303) MaskTree.empty) (MaskTree.node (MaskTree.leaf 1433628915) MaskTree.empty)))) (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 7475105915) MaskTree.empty) (MaskTree.node
  (MaskTree.leaf 2268023559) MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.leaf 2179943175)
  MaskTree.empty) (MaskTree.node (MaskTree.leaf 1434087667) MaskTree.empty))) (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.leaf 6249320815) MaskTree.empty) (MaskTree.node (MaskTree.leaf 1154872662)
  MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.leaf 1184232790) MaskTree.empty) (MaskTree.node
  (MaskTree.leaf 257288537) MaskTree.empty))))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.leaf 3583971372) (MaskTree.leaf 4655616045)) MaskTree.empty) MaskTree.empty) (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.leaf 3583971436) MaskTree.empty) MaskTree.empty) MaskTree.empty
  )) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 3583742060)
  MaskTree.empty) MaskTree.empty) MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf
  3583971443) MaskTree.empty) MaskTree.empty) MaskTree.empty)))) (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 3104955745) MaskTree.empty) MaskTree.empty)
  MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 1129737875) MaskTree.empty)
  MaskTree.empty) MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf
  1129508499) MaskTree.empty) MaskTree.empty) MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.leaf 1129737876) MaskTree.empty) MaskTree.empty) MaskTree.empty))) (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 7475105914) MaskTree.empty) MaskTree.empty)
  MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 7474876540) MaskTree.empty)
  MaskTree.empty) MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf
  7475105916) MaskTree.empty) MaskTree.empty) MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.leaf 8414630037) MaskTree.empty) MaskTree.empty) MaskTree.empty)))))) StepTree.empty)))) (StepTree.node
  (StepTree.node (StepTree.node (StepTree.node StepTree.empty (StepTree.leaf (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 5346496654) (MaskTree.leaf
  5346496730)) (MaskTree.node (MaskTree.leaf 3254436899) (MaskTree.leaf 4325748534))) (MaskTree.node (MaskTree.node
  (MaskTree.leaf 5391400495) (MaskTree.leaf 2125570267)) (MaskTree.node (MaskTree.leaf 3254436957) (MaskTree.leaf
  2180659942)))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 6417653905) MaskTree.empty)
  (MaskTree.node (MaskTree.leaf 4325031735) MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.leaf
  5391662303) MaskTree.empty) (MaskTree.node (MaskTree.leaf 2295512890) MaskTree.empty)))) (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 5346435725) MaskTree.empty) MaskTree.empty)
  (MaskTree.node (MaskTree.node (MaskTree.leaf 4331661988) MaskTree.empty) MaskTree.empty)) (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.leaf 2027074846) MaskTree.empty) MaskTree.empty) (MaskTree.node
  (MaskTree.node (MaskTree.leaf 969852192) MaskTree.empty) MaskTree.empty)))) (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 5346493069) MaskTree.empty) MaskTree.empty)
  (MaskTree.node (MaskTree.node (MaskTree.leaf 4331633316) MaskTree.empty) MaskTree.empty)) (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.leaf 2027017502) MaskTree.empty) MaskTree.empty) (MaskTree.node
  (MaskTree.node (MaskTree.leaf 969823520) MaskTree.empty) MaskTree.empty))) (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.leaf 6388745356) MaskTree.empty) MaskTree.empty) (MaskTree.node
  (MaskTree.node (MaskTree.leaf 256822531) MaskTree.empty) MaskTree.empty)) (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.leaf 968504678) MaskTree.empty) MaskTree.empty) (MaskTree.node (MaskTree.node
  (MaskTree.leaf 1184347454) MaskTree.empty) MaskTree.empty))))) (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 5191012193) MaskTree.empty) (MaskTree.node
  (MaskTree.leaf 3360906879) MaskTree.empty)) MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.leaf 6417653907) MaskTree.empty) (MaskTree.node (MaskTree.leaf 2295512900) MaskTree.empty))
  MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 6418112655)
  MaskTree.empty) MaskTree.empty) MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf
  1204933874) MaskTree.empty) MaskTree.empty) MaskTree.empty))) (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.leaf 6418141327) MaskTree.empty) MaskTree.empty) MaskTree.empty
  ) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 1204991218) MaskTree.empty)
  MaskTree.empty) MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf
  1205220526) MaskTree.empty) MaskTree.empty) MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.leaf 1196833971) MaskTree.empty) MaskTree.empty) MaskTree.empty))))))) StepTree.empty)
  StepTree.empty) (StepTree.node (StepTree.node (StepTree.node StepTree.empty (StepTree.leaf (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf
  7475105977) (MaskTree.leaf 7475106148)) (MaskTree.node (MaskTree.leaf 6621859615) (MaskTree.leaf
  7743561956))) (MaskTree.node (MaskTree.node (MaskTree.leaf 7471206596) MaskTree.empty) (MaskTree.node (MaskTree.leaf
  2934196006) MaskTree.empty))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 7474876612)
  MaskTree.empty) (MaskTree.node (MaskTree.leaf 2923185958) MaskTree.empty)) (MaskTree.node (MaskTree.node
  (MaskTree.leaf 6020969757) MaskTree.empty) (MaskTree.node (MaskTree.leaf 3995321611) MaskTree.empty))))
  (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 7475105988) MaskTree.empty)
  (MaskTree.node (MaskTree.leaf 2921580326) MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.leaf
  6021199133) MaskTree.empty) (MaskTree.node (MaskTree.leaf 3996927243) MaskTree.empty))) (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.leaf 6010189085) MaskTree.empty) (MaskTree.node (MaskTree.leaf
  4007937291) MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.leaf 5954092433) MaskTree.empty) (MaskTree.node
  (MaskTree.leaf 4007937319) MaskTree.empty))))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.leaf 6669824356) (MaskTree.leaf 6418137882)) (MaskTree.node (MaskTree.leaf
  8414630116) (MaskTree.leaf 6621859618))) MaskTree.empty) MaskTree.empty) MaskTree.empty)) (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 7475105978) (MaskTree.leaf
  5478621074)) MaskTree.empty) MaskTree.empty) MaskTree.empty) MaskTree.empty) (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 5612834706) (MaskTree.leaf 7475106152))
  MaskTree.empty) MaskTree.empty) MaskTree.empty) MaskTree.empty))))) StepTree.empty) (StepTree.node
  StepTree.empty (StepTree.node (StepTree.leaf (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 4273017000) (MaskTree.leaf 4273017043)) (MaskTree.node
  (MaskTree.leaf 4316917333) (MaskTree.leaf 5398722871))) (MaskTree.node (MaskTree.node (MaskTree.leaf
  4416197743) (MaskTree.leaf 4382766303)) (MaskTree.node (MaskTree.leaf 6310972615) (MaskTree.leaf
  6310972704)))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 5247445632) MaskTree.empty)
  (MaskTree.node (MaskTree.leaf 5666666304) MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.leaf
  6411077285) MaskTree.empty) (MaskTree.node (MaskTree.leaf 3521276746) MaskTree.empty)))) (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 5331787904) MaskTree.empty) MaskTree.empty)
  (MaskTree.node (MaskTree.node (MaskTree.leaf 4258276005) MaskTree.empty) MaskTree.empty)) (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.leaf 5817792838) MaskTree.empty) MaskTree.empty) (MaskTree.node
  (MaskTree.node (MaskTree.leaf 5853209968) MaskTree.empty) MaskTree.empty)))) (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 4249936218) MaskTree.empty) (MaskTree.node
  (MaskTree.leaf 6317251714) MaskTree.empty)) MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.leaf 6012769621) MaskTree.empty) (MaskTree.node (MaskTree.leaf 3519183695) MaskTree.empty))
  MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 5947268437)
  MaskTree.empty) MaskTree.empty) MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf
  5817792888) MaskTree.empty) MaskTree.empty) MaskTree.empty)))) (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 4418036309) (MaskTree.leaf 5449282359))
  MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.leaf 6411862215) (MaskTree.leaf 6411862304))
  MaskTree.empty)) MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf
  5701137216) MaskTree.empty) MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.leaf 3589301066)
  MaskTree.empty) MaskTree.empty)) MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.leaf 6418141314) MaskTree.empty) MaskTree.empty) MaskTree.empty)
  MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 3587208015)
  MaskTree.empty) MaskTree.empty) MaskTree.empty) MaskTree.empty))))) StepTree.empty))))) (StepTree.node
  (StepTree.node (StepTree.node (StepTree.node (StepTree.node StepTree.empty (StepTree.leaf (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf
  5346496647) (MaskTree.leaf 5346496728)) (MaskTree.node (MaskTree.leaf 3254343830) (MaskTree.leaf
  4328174626))) (MaskTree.node (MaskTree.node (MaskTree.leaf 6311202153) (MaskTree.leaf 6311202199)) (MaskTree.node
  (MaskTree.leaf 3254343850) (MaskTree.leaf 3254436956)))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf
  6417653901) MaskTree.empty) (MaskTree.node (MaskTree.leaf 2298075289) MaskTree.empty)) (MaskTree.node (MaskTree.node
  (MaskTree.leaf 1117122212) MaskTree.empty) (MaskTree.node (MaskTree.leaf 1404268654) MaskTree.empty))))
  (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 6418112653) MaskTree.empty)
  (MaskTree.node (MaskTree.leaf 2297387161) MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.leaf
  1116663460) MaskTree.empty) (MaskTree.node (MaskTree.leaf 1404727406) MaskTree.empty))) (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.leaf 7475105939) MaskTree.empty) (MaskTree.node (MaskTree.leaf
  181784388) MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.leaf 1182150475) MaskTree.empty) (MaskTree.node
  (MaskTree.leaf 257310029) MaskTree.empty))))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.leaf 6418141320) MaskTree.empty) MaskTree.empty) (MaskTree.node (MaskTree.node
  (MaskTree.leaf 4787736655) MaskTree.empty) MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.leaf 7474876559) MaskTree.empty) MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.leaf
  257281368) MaskTree.empty) MaskTree.empty))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.leaf 7475105935) MaskTree.empty) MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.leaf
  256822616) MaskTree.empty) MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf
  1115057788) MaskTree.empty) MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.leaf 246525811)
  MaskTree.empty) MaskTree.empty))))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.leaf 3090275727) MaskTree.empty) MaskTree.empty) MaskTree.empty) (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.leaf 2018889104) MaskTree.empty) MaskTree.empty) MaskTree.empty
  )) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 2018430352)
  MaskTree.empty) MaskTree.empty) MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf
  1204933866) MaskTree.empty) MaskTree.empty) MaskTree.empty))) (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.leaf 4626255915) MaskTree.empty) MaskTree.empty) MaskTree.empty
  ) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 3569291369) MaskTree.empty)
  MaskTree.empty) MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf
  3569061993) MaskTree.empty) MaskTree.empty) MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.leaf 1115057808) MaskTree.empty) MaskTree.empty) MaskTree.empty))))))) StepTree.empty)
  StepTree.empty) (StepTree.node (StepTree.node (StepTree.node StepTree.empty (StepTree.leaf (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf
  4273017090) (MaskTree.leaf 4493504889)) (MaskTree.node (MaskTree.leaf 4729170809) (MaskTree.leaf
  4595078902))) (MaskTree.node (MaskTree.node (MaskTree.leaf 6023492698) MaskTree.empty) (MaskTree.node (MaskTree.leaf
  6023492853) MaskTree.empty))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 6025327706)
  MaskTree.empty) (MaskTree.node (MaskTree.leaf 6025327861) MaskTree.empty)) (MaskTree.node (MaskTree.node
  (MaskTree.leaf 7233160877) MaskTree.empty) (MaskTree.node (MaskTree.leaf 4997723417) MaskTree.empty))))
  (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 6205556572) (MaskTree.leaf
  2209575695)) (MaskTree.node (MaskTree.leaf 2565298447) (MaskTree.leaf 2699515665))) (MaskTree.node (MaskTree.node
  (MaskTree.leaf 2984429414) MaskTree.empty) (MaskTree.node (MaskTree.leaf 2837399310) MaskTree.empty)))
  (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 2971584358) MaskTree.empty) (MaskTree.node
  (MaskTree.leaf 2850244366) MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.leaf 7233160883)
  MaskTree.empty) (MaskTree.node (MaskTree.leaf 2850244381) MaskTree.empty))))) (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 6382355034) (MaskTree.leaf 6382355189))
  MaskTree.empty) MaskTree.empty) MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.leaf 2391732582) (MaskTree.leaf 2374962958)) MaskTree.empty) MaskTree.empty) MaskTree.empty))
  ) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf
  6382358618) (MaskTree.leaf 6382358773)) MaskTree.empty) MaskTree.empty) MaskTree.empty) (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 2391707494) (MaskTree.leaf 2374988046))
  MaskTree.empty) MaskTree.empty) MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.leaf 7475105965) (MaskTree.leaf 4520112409)) MaskTree.empty) MaskTree.empty)
  MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 7475105971)
  (MaskTree.leaf 2374988061)) MaskTree.empty) MaskTree.empty) MaskTree.empty)))))) StepTree.empty) (StepTree.node
  StepTree.empty (StepTree.node (StepTree.leaf (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 5346496638) (MaskTree.leaf 5346496721)) (MaskTree.node
  (MaskTree.leaf 3361627154) (MaskTree.leaf 5401822790))) (MaskTree.node (MaskTree.node (MaskTree.leaf
  6311201984) (MaskTree.leaf 6311202076)) (MaskTree.node (MaskTree.leaf 4567524910) (MaskTree.leaf
  4328085162)))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 6417653889) MaskTree.empty)
  (MaskTree.node (MaskTree.leaf 3361627221) MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.leaf
  2180634784) MaskTree.empty) (MaskTree.node (MaskTree.leaf 3493783664) MaskTree.empty)))) (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 6418112641) MaskTree.empty) (MaskTree.node
  (MaskTree.leaf 3360939093) MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.leaf 2179946656)
  MaskTree.empty) (MaskTree.node (MaskTree.leaf 3493324912) MaskTree.empty))) (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.leaf 1202840898) MaskTree.empty) (MaskTree.node (MaskTree.leaf 181784384)
  MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.leaf 257310025) MaskTree.empty) (MaskTree.node
  (MaskTree.leaf 257310027) MaskTree.empty))))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.leaf 5346493048) MaskTree.empty) MaskTree.empty) (MaskTree.node (MaskTree.node
  (MaskTree.leaf 5117934426) MaskTree.empty) MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.leaf 1202926686) MaskTree.empty) MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.leaf
  257281365) MaskTree.empty) MaskTree.empty))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.leaf 1203385438) MaskTree.empty) MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.leaf
  256822613) MaskTree.empty) MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf
  1205220461) MaskTree.empty) MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.leaf 246525806)
  MaskTree.empty) MaskTree.empty))))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.leaf 3090275604) (MaskTree.leaf 2018630936)) MaskTree.empty) MaskTree.empty) (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.leaf 2018888981) MaskTree.empty) MaskTree.empty) MaskTree.empty
  )) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 2018430229)
  MaskTree.empty) MaskTree.empty) MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf
  265696364) MaskTree.empty) MaskTree.empty) MaskTree.empty))) (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.leaf 5712577068) MaskTree.empty) MaskTree.empty) MaskTree.empty
  ) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 4655612574) MaskTree.empty)
  MaskTree.empty) MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf
  4655383198) MaskTree.empty) MaskTree.empty) MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.leaf 175533692) MaskTree.empty) MaskTree.empty) MaskTree.empty)))))) StepTree.empty)))) (StepTree.node
  (StepTree.node (StepTree.node (StepTree.node StepTree.empty (StepTree.leaf (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 5346496738) (MaskTree.leaf
  3199308015)) (MaskTree.node (MaskTree.leaf 2278675183) (MaskTree.leaf 5513360386))) (MaskTree.node (MaskTree.node
  (MaskTree.leaf 2935063279) MaskTree.empty) (MaskTree.node (MaskTree.leaf 5655971330) MaskTree.empty)))
  (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 6417653919) (MaskTree.leaf 2123735208)) (MaskTree.node
  (MaskTree.leaf 1205191848) (MaskTree.leaf 3365884997))) (MaskTree.node (MaskTree.node (MaskTree.leaf
  1727366312) MaskTree.empty) (MaskTree.node (MaskTree.leaf 3508488773) MaskTree.empty)))) (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 6418112671) (MaskTree.leaf 2123276456)) (MaskTree.node
  (MaskTree.leaf 1204733096) (MaskTree.leaf 3365655621))) (MaskTree.node (MaskTree.node (MaskTree.leaf
  1726907560) MaskTree.empty) (MaskTree.node (MaskTree.leaf 3508259397) MaskTree.empty))) (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.leaf 7475105946) (MaskTree.leaf 7475106138)) (MaskTree.node (MaskTree.leaf
  6571246426) (MaskTree.leaf 3365885007))) (MaskTree.node (MaskTree.node (MaskTree.leaf 7078740826)
  MaskTree.empty) (MaskTree.node (MaskTree.leaf 3508488783) MaskTree.empty))))) (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 2836528367) MaskTree.empty) MaskTree.empty)
  (MaskTree.node (MaskTree.node (MaskTree.leaf 5840507906) MaskTree.empty) MaskTree.empty)) (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.leaf 1645608104) MaskTree.empty) MaskTree.empty) (MaskTree.node
  (MaskTree.node (MaskTree.leaf 3929999429) MaskTree.empty) MaskTree.empty))) (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.leaf 1645149352) MaskTree.empty) MaskTree.empty) (MaskTree.node
  (MaskTree.node (MaskTree.leaf 3929770053) MaskTree.empty) MaskTree.empty)) (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.leaf 6996982618) MaskTree.empty) MaskTree.empty) (MaskTree.node (MaskTree.node
  (MaskTree.leaf 3929999439) MaskTree.empty) MaskTree.empty))))) (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 3039923951) (MaskTree.leaf 5544820738))
  MaskTree.empty) MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 1951764136)
  (MaskTree.leaf 3401531461)) MaskTree.empty) MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.leaf 1951305384) (MaskTree.leaf 3401302085)) MaskTree.empty) MaskTree.empty) (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.leaf 7183601498) (MaskTree.leaf 3401531471)) MaskTree.empty)
  MaskTree.empty))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf
  5962141698) MaskTree.empty) MaskTree.empty) MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.leaf 3848212549) MaskTree.empty) MaskTree.empty) MaskTree.empty)) (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.leaf 3847983173) MaskTree.empty) MaskTree.empty) MaskTree.empty
  ) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 3848212559) MaskTree.empty)
  MaskTree.empty) MaskTree.empty))))))) StepTree.empty) (StepTree.node StepTree.empty (StepTree.node (StepTree.leaf
  (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.leaf 6418141302) (MaskTree.leaf 5346496717)) (MaskTree.node (MaskTree.leaf 3199307958) (MaskTree.leaf
  5401819139))) (MaskTree.node (MaskTree.node (MaskTree.leaf 6465374731) (MaskTree.leaf 6465374732)) (MaskTree.node
  (MaskTree.leaf 6582843922) (MaskTree.leaf 4328077974)))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf
  2172542001) MaskTree.empty) (MaskTree.node (MaskTree.leaf 6180654904) MaskTree.empty)) (MaskTree.node (MaskTree.node
  (MaskTree.leaf 2178796082) MaskTree.empty) (MaskTree.node (MaskTree.leaf 6582844219) MaskTree.empty))))
  (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 2171853873) MaskTree.empty)
  (MaskTree.node (MaskTree.leaf 6180884280) MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.leaf
  2177878578) MaskTree.empty) (MaskTree.node (MaskTree.leaf 6582156091) MaskTree.empty))) (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.leaf 1115057715) MaskTree.empty) (MaskTree.node (MaskTree.leaf
  181794849) MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.leaf 181526071) MaskTree.empty) (MaskTree.node
  (MaskTree.leaf 1201317503) MaskTree.empty))))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.leaf 6418137726) (MaskTree.leaf 6418137855)) MaskTree.empty) (MaskTree.node (MaskTree.node
  (MaskTree.leaf 2024630464) (MaskTree.leaf 2024630482)) MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.leaf 2020960517) MaskTree.empty) MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.leaf
  1117125690) MaskTree.empty) MaskTree.empty))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.leaf 2020272389) MaskTree.empty) MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.leaf
  1116666938) MaskTree.empty) MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf
  1197131436) MaskTree.empty) MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.leaf 265692765)
  MaskTree.empty) MaskTree.empty))))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.leaf 6418141303) MaskTree.empty) MaskTree.empty) (MaskTree.node (MaskTree.node
  (MaskTree.leaf 2024623443) MaskTree.empty) MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.leaf 963730779) MaskTree.empty) MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.leaf
  1201253097) MaskTree.empty) MaskTree.empty))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.leaf 963272027) MaskTree.empty) MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.leaf
  1200564969) MaskTree.empty) MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf
  1199220893) MaskTree.empty) MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.leaf 263316799)
  MaskTree.empty) MaskTree.empty)))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.leaf 7475105913) MaskTree.empty) MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.leaf
  7471206584) MaskTree.empty) MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf
  257571569) MaskTree.empty) MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.leaf 265660571)
  MaskTree.empty) MaskTree.empty))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf
  257112817) MaskTree.empty) MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.leaf 265201819)
  MaskTree.empty) MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 265409765)
  MaskTree.empty) MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.leaf 265409766) MaskTree.empty)
  MaskTree.empty))))))) StepTree.empty))) (StepTree.node (StepTree.node (StepTree.node StepTree.empty (StepTree.leaf
  (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.leaf 4273017093) (MaskTree.leaf 4273017116)) (MaskTree.node (MaskTree.leaf 4146157845) (MaskTree.leaf
  3199308065))) (MaskTree.node (MaskTree.node (MaskTree.leaf 2228613975) MaskTree.empty) (MaskTree.node (MaskTree.leaf
  5655971436) MaskTree.empty))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 4058073943)
  MaskTree.empty) (MaskTree.node (MaskTree.leaf 5668812908) MaskTree.empty)) (MaskTree.node (MaskTree.node
  (MaskTree.leaf 4058073951) MaskTree.empty) (MaskTree.node (MaskTree.leaf 4595071686) MaskTree.empty))))
  (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 7475105989) MaskTree.empty)
  (MaskTree.node (MaskTree.leaf 8414630126) MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.leaf
  1165653236) MaskTree.empty) (MaskTree.node (MaskTree.leaf 4582004387) MaskTree.empty))) (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.leaf 1171140340) MaskTree.empty) (MaskTree.node (MaskTree.leaf
  4593007267) MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.leaf 4733070098) MaskTree.empty) (MaskTree.node
  (MaskTree.leaf 4595071691) MaskTree.empty))))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.leaf 3468559418) (MaskTree.leaf 5428158045)) MaskTree.empty) MaskTree.empty) (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.leaf 3468559490) MaskTree.empty) MaskTree.empty) MaskTree.empty
  )) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 7473267399)
  MaskTree.empty) MaskTree.empty) MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf
  244232010) MaskTree.empty) MaskTree.empty) MaskTree.empty)))) (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 3472236602) (MaskTree.leaf 5424509533))
  MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.leaf 3472236674) MaskTree.empty) MaskTree.empty
  )) MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf
  7475105991) MaskTree.empty) MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.leaf 242414922)
  MaskTree.empty) MaskTree.empty)) MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.leaf 7475105986) (MaskTree.leaf 4351029947)) MaskTree.empty) MaskTree.empty)
  MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 7475105993)
  MaskTree.empty) MaskTree.empty) MaskTree.empty) MaskTree.empty)))))) StepTree.empty) (StepTree.node
  StepTree.empty (StepTree.node (StepTree.leaf (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 7475105923) (MaskTree.leaf 5346496724)) (MaskTree.node
  (MaskTree.leaf 7393616592) (MaskTree.leaf 1051828949))) (MaskTree.node (MaskTree.node (MaskTree.leaf
  7467016912) (MaskTree.leaf 1037148885)) (MaskTree.node (MaskTree.leaf 7400207643) (MaskTree.leaf
  7400207765)))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 7474356868) MaskTree.empty)
  (MaskTree.node (MaskTree.leaf 7409382605) MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.leaf
  7468102861) MaskTree.empty) (MaskTree.node (MaskTree.leaf 7417808663) MaskTree.empty)))) (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 7475044996) MaskTree.empty) (MaskTree.node
  (MaskTree.leaf 7410300109) MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.leaf 7469020365)
  MaskTree.empty) (MaskTree.node (MaskTree.leaf 7418955543) MaskTree.empty))) (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.leaf 7474525318) MaskTree.empty) (MaskTree.node (MaskTree.leaf 1140220931)
  MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.leaf 1198941187) MaskTree.empty) (MaskTree.node
  (MaskTree.leaf 1198941200) MaskTree.empty))))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.leaf 7475102340) MaskTree.empty) (MaskTree.node (MaskTree.leaf 7410386125)
  MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.leaf 7469106381) MaskTree.empty) (MaskTree.node
  (MaskTree.leaf 7419070231) MaskTree.empty))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf
  7474611334) MaskTree.empty) (MaskTree.node (MaskTree.leaf 1140278275) MaskTree.empty)) (MaskTree.node (MaskTree.node
  (MaskTree.leaf 1198998531) MaskTree.empty) (MaskTree.node (MaskTree.leaf 1198998544) MaskTree.empty))))
  (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 7475070086) MaskTree.empty)
  (MaskTree.node (MaskTree.leaf 1140507651) MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.leaf
  1199227907) MaskTree.empty) (MaskTree.node (MaskTree.leaf 1199227920) MaskTree.empty))) (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.leaf 1204922881) MaskTree.empty) (MaskTree.node (MaskTree.leaf
  1204922893) MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.leaf 1190242829) MaskTree.empty) (MaskTree.node
  (MaskTree.leaf 246525455) MaskTree.empty)))))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.leaf 7475105924) MaskTree.empty) (MaskTree.node (MaskTree.leaf
  7410393293) MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.leaf 7469113549) MaskTree.empty) (MaskTree.node
  (MaskTree.leaf 7419080983) MaskTree.empty))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf
  7474618502) MaskTree.empty) (MaskTree.node (MaskTree.leaf 1140271107) MaskTree.empty)) (MaskTree.node (MaskTree.node
  (MaskTree.leaf 1198991363) MaskTree.empty) (MaskTree.node (MaskTree.leaf 1198991376) MaskTree.empty))))
  (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 7475077254) MaskTree.empty)
  (MaskTree.node (MaskTree.leaf 1140500483) MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.leaf
  1199220739) MaskTree.empty) (MaskTree.node (MaskTree.leaf 1199220752) MaskTree.empty))) (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.leaf 1204933633) MaskTree.empty) (MaskTree.node (MaskTree.leaf
  1204933645) MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.leaf 1190253581) MaskTree.empty) (MaskTree.node
  (MaskTree.leaf 246543375) MaskTree.empty))))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.leaf 7475105926) MaskTree.empty) (MaskTree.node (MaskTree.leaf 1140414467)
  MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.leaf 1199134723) MaskTree.empty) (MaskTree.node
  (MaskTree.leaf 1199134736) MaskTree.empty))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf
  1204990977) MaskTree.empty) (MaskTree.node (MaskTree.leaf 1204990989) MaskTree.empty)) (MaskTree.node (MaskTree.node
  (MaskTree.leaf 1190310925) MaskTree.empty) (MaskTree.node (MaskTree.leaf 246658063) MaskTree.empty))))
  (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 1205220353) MaskTree.empty)
  (MaskTree.node (MaskTree.leaf 1205220365) MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.leaf
  1190540301) MaskTree.empty) (MaskTree.node (MaskTree.leaf 247346191) MaskTree.empty))) (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.leaf 1130321949) MaskTree.empty) (MaskTree.node (MaskTree.leaf 232666132)
  MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.leaf 247346196) MaskTree.empty) (MaskTree.node
  (MaskTree.leaf 247346198) MaskTree.empty)))))))) StepTree.empty)))))) (StepTree.node (StepTree.node (StepTree.node
  (StepTree.node (StepTree.node (StepTree.node StepTree.empty (StepTree.leaf (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 6418141318) (MaskTree.leaf
  5346496727)) (MaskTree.node (MaskTree.leaf 3254343683) (MaskTree.leaf 4326339590))) (MaskTree.node (MaskTree.node
  (MaskTree.leaf 5391730186) (MaskTree.leaf 1051828954)) (MaskTree.node (MaskTree.leaf 3254343750) (MaskTree.leaf
  2180695586)))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 6417392270) MaskTree.empty)
  (MaskTree.node (MaskTree.leaf 4325103111) MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.leaf
  2176796207) MaskTree.empty) (MaskTree.node (MaskTree.leaf 2296240185) MaskTree.empty)))) (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 6418080398) MaskTree.empty) (MaskTree.node
  (MaskTree.leaf 4326249991) MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.leaf 2176566831)
  MaskTree.empty) (MaskTree.node (MaskTree.leaf 2295322681) MaskTree.empty))) (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.leaf 7475105938) MaskTree.empty) (MaskTree.node (MaskTree.leaf 2296272436)
  MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.leaf 1198941505) MaskTree.empty) (MaskTree.node
  (MaskTree.leaf 1198941509) MaskTree.empty))))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.leaf 6418137735) MaskTree.empty) MaskTree.empty) (MaskTree.node (MaskTree.node
  (MaskTree.leaf 2024630633) MaskTree.empty) MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.leaf 2020960646) MaskTree.empty) MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.leaf
  1198998683) MaskTree.empty) MaskTree.empty))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.leaf 2020272518) MaskTree.empty) MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.leaf
  1199228059) MaskTree.empty) MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf
  1204923109) MaskTree.empty) MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.leaf 1204923111)
  MaskTree.empty) MaskTree.empty))))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.leaf 6418141319) MaskTree.empty) MaskTree.empty) (MaskTree.node (MaskTree.node
  (MaskTree.leaf 2024623465) MaskTree.empty) MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.leaf 2020953478) MaskTree.empty) MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.leaf
  1198991515) MaskTree.empty) MaskTree.empty))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.leaf 2020265350) MaskTree.empty) MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.leaf
  1199220891) MaskTree.empty) MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf
  1204933861) MaskTree.empty) MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.leaf 1204933863)
  MaskTree.empty) MaskTree.empty)))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.leaf 7475105929) MaskTree.empty) MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.leaf
  1199134976) MaskTree.empty) MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf
  1204991066) MaskTree.empty) MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.leaf 1204991072)
  MaskTree.empty) MaskTree.empty))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf
  1205220442) MaskTree.empty) MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.leaf 1205220448)
  MaskTree.empty) MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 1197131437
  ) MaskTree.empty) MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.leaf 263861347)
  MaskTree.empty) MaskTree.empty)))))))) StepTree.empty) StepTree.empty) (StepTree.node (StepTree.node (StepTree.node
  StepTree.empty (StepTree.leaf (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.leaf 4273017089) (MaskTree.leaf 3199308037)) (MaskTree.node (MaskTree.leaf
  3072448773) (MaskTree.leaf 3199308040))) (MaskTree.node (MaskTree.node (MaskTree.leaf 2833632517)
  MaskTree.empty) (MaskTree.node (MaskTree.leaf 6983341740) MaskTree.empty))) (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.leaf 2822629637) MaskTree.empty) (MaskTree.node (MaskTree.leaf 6994344620)
  MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.leaf 7233160876) MaskTree.empty) (MaskTree.node
  (MaskTree.leaf 6293636877) MaskTree.empty)))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.leaf 7475105967) (MaskTree.leaf 3180269765)) (MaskTree.node (MaskTree.leaf 2938324677) (MaskTree.leaf
  6863804596))) (MaskTree.node (MaskTree.node (MaskTree.leaf 2699508421) MaskTree.empty) (MaskTree.node (MaskTree.leaf
  7231322463) MaskTree.empty))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 2688505541)
  MaskTree.empty) (MaskTree.node (MaskTree.leaf 7233161055) MaskTree.empty)) (MaskTree.node (MaskTree.node
  (MaskTree.leaf 6876646239) MaskTree.empty) (MaskTree.node (MaskTree.leaf 7233161058) MaskTree.empty))))
  ) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 2241458949)
  (MaskTree.leaf 6520905388)) MaskTree.empty) MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.leaf 2822629640) MaskTree.empty) MaskTree.empty) MaskTree.empty)) (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.leaf 2222420677) (MaskTree.leaf 7473267551)) MaskTree.empty)
  MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 7475105972) MaskTree.empty)
  MaskTree.empty) MaskTree.empty)))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.leaf 2245107461) (MaskTree.leaf 6517256876)) MaskTree.empty) (MaskTree.node (MaskTree.node
  (MaskTree.leaf 2833632520) MaskTree.empty) MaskTree.empty)) MaskTree.empty) (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.leaf 2226069189) (MaskTree.leaf 7475106143)) MaskTree.empty) (MaskTree.node
  (MaskTree.node (MaskTree.leaf 7473267380) MaskTree.empty) MaskTree.empty)) MaskTree.empty)) (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 7475105964) (MaskTree.leaf
  6418141453)) MaskTree.empty) MaskTree.empty) MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.leaf 6636794207) (MaskTree.leaf 7475106146)) MaskTree.empty) MaskTree.empty)
  MaskTree.empty)))))) StepTree.empty) (StepTree.node StepTree.empty (StepTree.node (StepTree.leaf (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf
  6418141309) (MaskTree.leaf 5346496720)) (MaskTree.node (MaskTree.leaf 2125570238) (MaskTree.leaf
  1051828941))) (MaskTree.node (MaskTree.node (MaskTree.leaf 7469113533) (MaskTree.leaf 1051828940)) (MaskTree.node
  (MaskTree.leaf 1051828927) (MaskTree.leaf 1051828942)))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf
  6417392245) MaskTree.empty) (MaskTree.node (MaskTree.leaf 7390734974) MaskTree.empty)) (MaskTree.node (MaskTree.node
  (MaskTree.leaf 1184347147) MaskTree.empty) (MaskTree.node (MaskTree.leaf 242730002) MaskTree.empty))))
  (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 6418080373) MaskTree.empty)
  (MaskTree.node (MaskTree.leaf 7391193726) MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.leaf
  1184805899) MaskTree.empty) (MaskTree.node (MaskTree.leaf 243188754) MaskTree.empty))) (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.leaf 1173480452) MaskTree.empty) (MaskTree.node (MaskTree.leaf 190500424)
  MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.leaf 1173480465) MaskTree.empty) (MaskTree.node
  (MaskTree.leaf 181812771) MaskTree.empty))))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.leaf 6418137717) MaskTree.empty) (MaskTree.node (MaskTree.leaf 7391222398)
  MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.leaf 1184748555) MaskTree.empty) (MaskTree.node
  (MaskTree.leaf 243160082) MaskTree.empty))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf
  1173566468) MaskTree.empty) (MaskTree.node (MaskTree.leaf 190471752) MaskTree.empty)) (MaskTree.node (MaskTree.node
  (MaskTree.leaf 1173566481) MaskTree.empty) (MaskTree.node (MaskTree.leaf 181784099) MaskTree.empty))))
  (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 1174025220) MaskTree.empty)
  (MaskTree.node (MaskTree.leaf 190013000) MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.leaf
  1174025233) MaskTree.empty) (MaskTree.node (MaskTree.leaf 181325347) MaskTree.empty))) (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.leaf 1199227945) MaskTree.empty) (MaskTree.node (MaskTree.leaf 231845596)
  MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.leaf 263302451) MaskTree.empty) (MaskTree.node
  (MaskTree.leaf 263302454) MaskTree.empty)))))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.leaf 2024910014) (MaskTree.leaf 967945421)) MaskTree.empty) (MaskTree.node
  (MaskTree.node (MaskTree.leaf 7469113535) (MaskTree.leaf 967945422)) MaskTree.empty)) (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.leaf 7474618494) MaskTree.empty) MaskTree.empty) (MaskTree.node (MaskTree.node
  (MaskTree.leaf 175623186) MaskTree.empty) MaskTree.empty))) (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.leaf 7475077246) MaskTree.empty) MaskTree.empty) (MaskTree.node (MaskTree.node
  (MaskTree.leaf 176081938) MaskTree.empty) MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.leaf 257607240) MaskTree.empty) MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.leaf
  265696291) MaskTree.empty) MaskTree.empty)))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.leaf 7475105918) MaskTree.empty) MaskTree.empty) (MaskTree.node (MaskTree.node
  (MaskTree.leaf 176053266) MaskTree.empty) MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.leaf 257578568) MaskTree.empty) MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.leaf
  265667619) MaskTree.empty) MaskTree.empty))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.leaf 257119816) MaskTree.empty) MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.leaf
  265208867) MaskTree.empty) MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf
  265399004) MaskTree.empty) MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.leaf 246525750)
  MaskTree.empty) MaskTree.empty))))))) StepTree.empty)))) (StepTree.node (StepTree.node (StepTree.node (StepTree.node
  StepTree.empty (StepTree.leaf (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.leaf 5346496658) (MaskTree.leaf 5346496731)) (MaskTree.node (MaskTree.leaf
  3254150465) (MaskTree.leaf 4327304043))) (MaskTree.node (MaskTree.node (MaskTree.leaf 3342424385) (MaskTree.leaf
  4416255339)) (MaskTree.node (MaskTree.leaf 3342424400) (MaskTree.leaf 2268776309)))) (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.leaf 5331006611) MaskTree.empty) MaskTree.empty) (MaskTree.node (MaskTree.node
  (MaskTree.leaf 3325909323) MaskTree.empty) MaskTree.empty))) (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.leaf 5331235987) MaskTree.empty) MaskTree.empty) (MaskTree.node (MaskTree.node
  (MaskTree.leaf 3324762443) MaskTree.empty) MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.leaf 6388200596) MaskTree.empty) MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.leaf
  4399650649) MaskTree.empty) MaskTree.empty)))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.leaf 5346493075) MaskTree.empty) (MaskTree.node (MaskTree.leaf 3252057419)
  MaskTree.empty)) MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 970339620)
  MaskTree.empty) MaskTree.empty) MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.leaf 970110244) MaskTree.empty) MaskTree.empty) MaskTree.empty) (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.leaf 961670027) MaskTree.empty) MaskTree.empty) MaskTree.empty)))) (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 5346496659)
  MaskTree.empty) (MaskTree.node (MaskTree.leaf 3252039499) MaskTree.empty)) MaskTree.empty) (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.leaf 970336036) MaskTree.empty) MaskTree.empty) MaskTree.empty)
  ) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 970106660) MaskTree.empty)
  MaskTree.empty) MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 961666443)
  MaskTree.empty) MaskTree.empty) MaskTree.empty))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.leaf 6418141332) MaskTree.empty) (MaskTree.node (MaskTree.leaf 4325766489)
  MaskTree.empty)) MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 976930699)
  MaskTree.empty) MaskTree.empty) MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.leaf 976701323) MaskTree.empty) MaskTree.empty) MaskTree.empty) (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.leaf 1205220612) MaskTree.empty) MaskTree.empty) MaskTree.empty)))))))
  StepTree.empty) StepTree.empty) (StepTree.node (StepTree.node (StepTree.node StepTree.empty (StepTree.leaf
  (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.leaf 6418141374) (MaskTree.leaf 6418141467)) (MaskTree.node (MaskTree.leaf 3199308051) (MaskTree.leaf
  1051829015))) (MaskTree.node (MaskTree.node (MaskTree.leaf 6410052277) MaskTree.empty) (MaskTree.node (MaskTree.leaf
  6292031252) MaskTree.empty))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 6417392309)
  MaskTree.empty) (MaskTree.node (MaskTree.leaf 6295701268) MaskTree.empty)) (MaskTree.node (MaskTree.node
  (MaskTree.leaf 1116699172) MaskTree.empty) (MaskTree.node (MaskTree.leaf 179436588) MaskTree.empty))))
  (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 6418080437) MaskTree.empty)
  (MaskTree.node (MaskTree.leaf 6295930644) MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.leaf
  1117387300) MaskTree.empty) (MaskTree.node (MaskTree.leaf 179207212) MaskTree.empty))) (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.leaf 1121057316) MaskTree.empty) (MaskTree.node (MaskTree.leaf 175537196)
  MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.leaf 1205220454) MaskTree.empty) (MaskTree.node
  (MaskTree.leaf 265696378) MaskTree.empty))))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.leaf 6418137791) (MaskTree.leaf 2022533841)) MaskTree.empty) (MaskTree.node (MaskTree.node
  (MaskTree.leaf 965569216) MaskTree.empty) MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.leaf 963734208) MaskTree.empty) MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.leaf
  1116699191) MaskTree.empty) MaskTree.empty))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.leaf 963275456) MaskTree.empty) MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.leaf
  1117387319) MaskTree.empty) MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf
  1121057335) MaskTree.empty) MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.leaf 260922730)
  MaskTree.empty) MaskTree.empty))))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.leaf 6418141375) (MaskTree.leaf 2022530257)) MaskTree.empty) (MaskTree.node (MaskTree.node
  (MaskTree.leaf 965565632) MaskTree.empty) MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.leaf 963730624) MaskTree.empty) MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.leaf
  1116692023) MaskTree.empty) MaskTree.empty))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.leaf 963271872) MaskTree.empty) MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.leaf
  1117380151) MaskTree.empty) MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf
  1121050167) MaskTree.empty) MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.leaf 260926314)
  MaskTree.empty) MaskTree.empty)))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.leaf 7475105985) (MaskTree.leaf 965569231)) MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.leaf
  299812398) MaskTree.empty) MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf
  301647406) MaskTree.empty) MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.leaf 263316801)
  MaskTree.empty) MaskTree.empty))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf
  301418030) MaskTree.empty) MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.leaf 263087425)
  MaskTree.empty) MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 259417409)
  MaskTree.empty) MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.leaf 260926315) MaskTree.empty)
  MaskTree.empty)))))))) StepTree.empty) (StepTree.node StepTree.empty (StepTree.node (StepTree.leaf (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf
  4273017001) (MaskTree.leaf 3264705188)) (MaskTree.node (MaskTree.leaf 3253390677) (MaskTree.leaf
  4325748590))) (MaskTree.node (MaskTree.node (MaskTree.leaf 4178205959) (MaskTree.leaf 4178205984)) (MaskTree.node
  (MaskTree.leaf 6326699357) (MaskTree.leaf 6326699401)))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf
  3963682055) MaskTree.empty) (MaskTree.node (MaskTree.leaf 4327128394) MaskTree.empty)) (MaskTree.node (MaskTree.node
  (MaskTree.leaf 5756897110) MaskTree.empty) (MaskTree.node (MaskTree.leaf 3609414494) MaskTree.empty))))
  (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 3848047957) MaskTree.empty)
  MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.leaf 4787572042) MaskTree.empty) MaskTree.empty
  )) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 5968557405) MaskTree.empty)
  MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.leaf 3859262302) MaskTree.empty) MaskTree.empty
  )))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf
  4273013412) MaskTree.empty) MaskTree.empty) MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.leaf 3963682080) MaskTree.empty) MaskTree.empty) MaskTree.empty)) (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.leaf 4625829742) MaskTree.empty) MaskTree.empty) MaskTree.empty
  ) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 5968557449) MaskTree.empty)
  MaskTree.empty) MaskTree.empty)))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.leaf 5401883760) (MaskTree.leaf 5476807499)) (MaskTree.node (MaskTree.leaf
  3360878281) (MaskTree.leaf 3252039546))) MaskTree.empty) MaskTree.empty) (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.leaf 5191012041) MaskTree.empty) MaskTree.empty) MaskTree.empty
  ) MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf
  6351160139) MaskTree.empty) MaskTree.empty) MaskTree.empty) MaskTree.empty) (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.leaf 3568865146) MaskTree.empty) MaskTree.empty) MaskTree.empty
  ) MaskTree.empty))))) StepTree.empty))))) (StepTree.node (StepTree.node (StepTree.node (StepTree.node (StepTree.node
  StepTree.empty (StepTree.leaf (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.leaf 5346496649) (MaskTree.leaf 5346496729)) (MaskTree.node (MaskTree.leaf
  3254343936) (MaskTree.leaf 4328174684))) (MaskTree.node (MaskTree.node (MaskTree.leaf 3342424320) (MaskTree.leaf
  4416255068)) (MaskTree.node (MaskTree.leaf 3342424332) (MaskTree.leaf 4416255162)))) (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.leaf 7474876556) MaskTree.empty) (MaskTree.node (MaskTree.leaf 2298075395)
  MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.leaf 2400835843) MaskTree.empty) (MaskTree.node
  (MaskTree.leaf 1433628923) MaskTree.empty)))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.leaf 7475105932) MaskTree.empty) (MaskTree.node (MaskTree.leaf 2297387267) MaskTree.empty)) (MaskTree.node
  (MaskTree.node (MaskTree.leaf 2400147715) MaskTree.empty) (MaskTree.node (MaskTree.leaf 1434087675)
  MaskTree.empty))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 7475105940)
  MaskTree.empty) (MaskTree.node (MaskTree.leaf 1154872665) MaskTree.empty)) (MaskTree.node (MaskTree.node
  (MaskTree.leaf 1184232793) MaskTree.empty) (MaskTree.node (MaskTree.leaf 2400868092) MaskTree.empty))))
  ) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 5712577067)
  MaskTree.empty) MaskTree.empty) MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf
  5712577258) MaskTree.empty) MaskTree.empty) MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.leaf 5712347882) MaskTree.empty) MaskTree.empty) MaskTree.empty) (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.leaf 7475102357) MaskTree.empty) MaskTree.empty) MaskTree.empty
  )))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf
  5712580651) MaskTree.empty) MaskTree.empty) MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.leaf 5712580842) MaskTree.empty) MaskTree.empty) MaskTree.empty)) (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.leaf 5712351466) MaskTree.empty) MaskTree.empty) MaskTree.empty
  ) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 7475105941) MaskTree.empty)
  MaskTree.empty) MaskTree.empty))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.leaf 7475105930) MaskTree.empty) MaskTree.empty) MaskTree.empty) (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.leaf 7474876560) MaskTree.empty) MaskTree.empty) MaskTree.empty)) (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 7475105936) MaskTree.empty) MaskTree.empty)
  MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 3583971444) MaskTree.empty)
  MaskTree.empty) MaskTree.empty))))))) StepTree.empty) StepTree.empty) (StepTree.node (StepTree.node (StepTree.node
  StepTree.empty (StepTree.leaf (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.leaf 6418141366) (MaskTree.leaf 6418141463)) (MaskTree.node (MaskTree.leaf
  6296056087) (MaskTree.leaf 5518600208))) (MaskTree.node (MaskTree.node (MaskTree.leaf 2177878546)
  MaskTree.empty) (MaskTree.node (MaskTree.leaf 6292124440) MaskTree.empty))) (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.leaf 2172373522) MaskTree.empty) (MaskTree.node (MaskTree.leaf 6295794456)
  MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.leaf 1116724270) MaskTree.empty) (MaskTree.node
  (MaskTree.leaf 179300397) MaskTree.empty)))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.leaf 2297641490) (MaskTree.leaf 6418080536)) MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.leaf
  2297641530) MaskTree.empty) MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf
  2292136506) MaskTree.empty) MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.leaf 1205216962)
  MaskTree.empty) MaskTree.empty)))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.leaf 2297555474) (MaskTree.leaf 6418137880)) MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.leaf
  2297555514) MaskTree.empty) MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf
  2292050490) MaskTree.empty) MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.leaf 1205159618)
  MaskTree.empty) MaskTree.empty))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf
  1358314542) (MaskTree.leaf 301643821)) MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.leaf
  2022397634) MaskTree.empty) MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf
  2018727618) MaskTree.empty) MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.leaf 969590608)
  MaskTree.empty) MaskTree.empty))))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.leaf 6418141367) MaskTree.empty) MaskTree.empty) (MaskTree.node (MaskTree.node
  (MaskTree.leaf 6294220984) MaskTree.empty) MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.leaf 6296055992) MaskTree.empty) MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.leaf
  1205184707) MaskTree.empty) MaskTree.empty))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.leaf 6418112696) MaskTree.empty) MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.leaf
  265399032) MaskTree.empty) MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf
  261729016) MaskTree.empty) MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.leaf 261023092)
  MaskTree.empty) MaskTree.empty)))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.leaf 6418141368) MaskTree.empty) MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.leaf
  265370360) MaskTree.empty) MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf
  261700344) MaskTree.empty) MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.leaf 261051764)
  MaskTree.empty) MaskTree.empty))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf
  2020300995) MaskTree.empty) MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.leaf 968504692)
  MaskTree.empty) MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 970339700)
  MaskTree.empty) MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.leaf 970339701) MaskTree.empty)
  MaskTree.empty)))))))) StepTree.empty) (StepTree.node StepTree.empty (StepTree.node (StepTree.leaf (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf
  4273016999) (MaskTree.leaf 4273017042)) (MaskTree.node (MaskTree.leaf 5106924364) (MaskTree.leaf
  5519295641))) (MaskTree.node (MaskTree.node (MaskTree.leaf 6632665216) (MaskTree.leaf 6515192484)) (MaskTree.node
  (MaskTree.leaf 4416197895) (MaskTree.leaf 5519295747)))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf
  3180954444) MaskTree.empty) (MaskTree.node (MaskTree.leaf 5668816536) MaskTree.empty)) (MaskTree.node (MaskTree.node
  (MaskTree.leaf 8414630068) MaskTree.empty) (MaskTree.node (MaskTree.leaf 3521333936) MaskTree.empty))))
  (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 7475105920) MaskTree.empty)
  (MaskTree.node (MaskTree.leaf 5794195636) MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.leaf
  7473267365) MaskTree.empty) (MaskTree.node (MaskTree.leaf 1404702538) MaskTree.empty))) (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.leaf 5074879751) MaskTree.empty) (MaskTree.node (MaskTree.leaf
  3771181744) MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.leaf 1183756106) MaskTree.empty) (MaskTree.node
  (MaskTree.leaf 1154395826) MaskTree.empty))))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.leaf 3428511954) MaskTree.empty) MaskTree.empty) MaskTree.empty) (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.leaf 6012769433) MaskTree.empty) MaskTree.empty) MaskTree.empty
  )) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 7473267364)
  MaskTree.empty) MaskTree.empty) MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf
  6012769539) MaskTree.empty) MaskTree.empty) MaskTree.empty)))) (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 4418036539) (MaskTree.leaf 6632665215))
  MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.leaf 6632665218) (MaskTree.leaf 4478853464))
  MaskTree.empty)) MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf
  7475105922) MaskTree.empty) MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.leaf 8414630054)
  MaskTree.empty) MaskTree.empty)) MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.leaf 7475105919) MaskTree.empty) MaskTree.empty) MaskTree.empty)
  MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 5191209304)
  MaskTree.empty) MaskTree.empty) MaskTree.empty) MaskTree.empty))))) StepTree.empty)))) (StepTree.node (StepTree.node
  (StepTree.node (StepTree.node StepTree.empty (StepTree.leaf (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 3199308017) (MaskTree.leaf
  3199308024)) (MaskTree.node (MaskTree.leaf 3773361027) (MaskTree.leaf 4470796623))) (MaskTree.node (MaskTree.node
  (MaskTree.leaf 3589472911) MaskTree.empty) (MaskTree.node (MaskTree.leaf 4984645362) MaskTree.empty)))
  (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 5610565969) (MaskTree.leaf 7474873181)) (MaskTree.node
  (MaskTree.leaf 2390126972) (MaskTree.leaf 2222650206))) (MaskTree.node (MaskTree.node (MaskTree.leaf
  4578563876) MaskTree.empty) (MaskTree.node (MaskTree.leaf 4981079435) MaskTree.empty)))) (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 7475105950) MaskTree.empty) (MaskTree.node
  (MaskTree.leaf 4011370694) MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.leaf 5939985532)
  MaskTree.empty) (MaskTree.node (MaskTree.leaf 4984645390) MaskTree.empty))) (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.leaf 7475105955) MaskTree.empty) (MaskTree.node (MaskTree.leaf 4011370698)
  MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.leaf 8414630091) MaskTree.empty) (MaskTree.node
  (MaskTree.leaf 878048009) MaskTree.empty))))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.leaf 7474873002) (MaskTree.leaf 3180954299)) MaskTree.empty) MaskTree.empty)
  MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 5085111918)
  MaskTree.empty) MaskTree.empty) MaskTree.empty) MaskTree.empty))) (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 7475105947) (MaskTree.leaf 4518965620))
  MaskTree.empty) MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 2344226592)
  (MaskTree.leaf 2373611898)) MaskTree.empty) MaskTree.empty)) MaskTree.empty) (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 5290758375) (MaskTree.leaf 3445256573))
  MaskTree.empty) MaskTree.empty) MaskTree.empty) MaskTree.empty))))) StepTree.empty) (StepTree.node
  StepTree.empty (StepTree.node (StepTree.leaf (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 5346496631) (MaskTree.leaf 5346496718)) (MaskTree.node
  (MaskTree.leaf 3199307959) (MaskTree.leaf 5401819286))) (MaskTree.node (MaskTree.node (MaskTree.leaf
  5252144467) (MaskTree.leaf 5252144489)) (MaskTree.node (MaskTree.leaf 2125570232) (MaskTree.leaf
  5401819392)))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 6417653847) MaskTree.empty)
  (MaskTree.node (MaskTree.leaf 6180654924) MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.leaf
  175533696) MaskTree.empty) (MaskTree.node (MaskTree.leaf 1404268622) MaskTree.empty)))) (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 6418112599) MaskTree.empty) (MaskTree.node
  (MaskTree.leaf 6180884300) MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.leaf 175304320)
  MaskTree.empty) (MaskTree.node (MaskTree.leaf 1404727374) MaskTree.empty))) (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.leaf 1115057787) MaskTree.empty) (MaskTree.node (MaskTree.leaf 1154872472)
  MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.leaf 1201005888) MaskTree.empty) (MaskTree.node
  (MaskTree.leaf 1201005892) MaskTree.empty))))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.leaf 6418141304) (MaskTree.leaf 5346493138)) MaskTree.empty) (MaskTree.node (MaskTree.node
  (MaskTree.leaf 6244077402) (MaskTree.leaf 1522483279)) MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.leaf 5192356183) MaskTree.empty) MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.leaf
  175533698) MaskTree.empty) MaskTree.empty))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.leaf 5191209303) MaskTree.empty) MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.leaf
  175304322) MaskTree.empty) MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf
  1205220460) MaskTree.empty) MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.leaf 1184232762)
  MaskTree.empty) MaskTree.empty))))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.leaf 5107146595) MaskTree.empty) MaskTree.empty) MaskTree.empty) (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.leaf 2172280461) MaskTree.empty) MaskTree.empty) MaskTree.empty
  )) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 2171821709)
  MaskTree.empty) MaskTree.empty) MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf
  1115057804) MaskTree.empty) MaskTree.empty) MaskTree.empty))) (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.leaf 2018631009) MaskTree.empty) MaskTree.empty) MaskTree.empty
  ) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 1115057807) MaskTree.empty)
  MaskTree.empty) MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf
  1114828431) MaskTree.empty) MaskTree.empty) MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.leaf 265409770) MaskTree.empty) MaskTree.empty) MaskTree.empty)))))) StepTree.empty))) (StepTree.node
  (StepTree.node (StepTree.node StepTree.empty (StepTree.leaf (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 3199308045) (MaskTree.leaf
  6501888699)) (MaskTree.node (MaskTree.leaf 6619590854) (MaskTree.leaf 6619590856))) (MaskTree.node (MaskTree.node
  (MaskTree.leaf 3184628066) MaskTree.empty) (MaskTree.node (MaskTree.leaf 6619590859) MaskTree.empty)))
  (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 7474873030) MaskTree.empty) (MaskTree.node
  (MaskTree.leaf 5786518730) MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.leaf 7474873035)
  MaskTree.empty) (MaskTree.node (MaskTree.leaf 5786518821) MaskTree.empty)))) (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.leaf 7475105990) MaskTree.empty) (MaskTree.node (MaskTree.leaf
  5787658442) MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.leaf 7475105995) MaskTree.empty) (MaskTree.node
  (MaskTree.leaf 5787658533) MaskTree.empty))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf
  7475105994) MaskTree.empty) (MaskTree.node (MaskTree.leaf 8414630142) MaskTree.empty)) (MaskTree.node (MaskTree.node
  (MaskTree.leaf 6021199141) MaskTree.empty) (MaskTree.node (MaskTree.leaf 8414630184) MaskTree.empty))))
  ) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 7474873019)
  (MaskTree.leaf 7474873189)) MaskTree.empty) MaskTree.empty) MaskTree.empty) (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.leaf 7475105992) MaskTree.empty) MaskTree.empty) MaskTree.empty
  ) MaskTree.empty))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.leaf 7475105979) (MaskTree.leaf 7475106149)) MaskTree.empty) MaskTree.empty) (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.leaf 7474873032) MaskTree.empty) MaskTree.empty) MaskTree.empty))
  MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf
  6619591013) (MaskTree.leaf 4233793920)) MaskTree.empty) MaskTree.empty) MaskTree.empty) MaskTree.empty)
  )))) StepTree.empty) (StepTree.node StepTree.empty (StepTree.node (StepTree.leaf (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 6418141316) (MaskTree.leaf
  5346496725)) (MaskTree.node (MaskTree.leaf 2125570253) (MaskTree.leaf 2125570263))) (MaskTree.node (MaskTree.node
  (MaskTree.leaf 7469113548) (MaskTree.leaf 2110890198)) (MaskTree.node (MaskTree.leaf 1051828945) (MaskTree.leaf
  1051828952)))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 7474618501) MaskTree.empty)
  (MaskTree.node (MaskTree.leaf 1049993983) MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.leaf
  1117240332) MaskTree.empty) (MaskTree.node (MaskTree.leaf 7386577688) MaskTree.empty)))) (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 7475077253) MaskTree.empty) (MaskTree.node
  (MaskTree.leaf 1049535231) MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.leaf 1117699084)
  MaskTree.empty) (MaskTree.node (MaskTree.leaf 7387265816) MaskTree.empty))) (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.leaf 7474819214) MaskTree.empty) (MaskTree.node (MaskTree.leaf 1154872327)
  MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.leaf 1198941219) MaskTree.empty) (MaskTree.node
  (MaskTree.leaf 1198941238) MaskTree.empty))))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.leaf 7475105925) MaskTree.empty) (MaskTree.node (MaskTree.leaf 1049449215)
  MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.leaf 1117641740) MaskTree.empty) (MaskTree.node
  (MaskTree.leaf 7387323160) MaskTree.empty))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf
  7474876558) MaskTree.empty) (MaskTree.node (MaskTree.leaf 1154987015) MaskTree.empty)) (MaskTree.node (MaskTree.node
  (MaskTree.leaf 1198998563) MaskTree.empty) (MaskTree.node (MaskTree.leaf 1198998582) MaskTree.empty))))
  (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 7475105934) MaskTree.empty)
  (MaskTree.node (MaskTree.leaf 1155445767) MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.leaf
  1199227939) MaskTree.empty) (MaskTree.node (MaskTree.leaf 1199227958) MaskTree.empty))) (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.leaf 1204923100) MaskTree.empty) (MaskTree.node (MaskTree.leaf
  1204923104) MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.leaf 246525753) MaskTree.empty) (MaskTree.node
  (MaskTree.leaf 231845601) MaskTree.empty)))))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.leaf 2024910183) MaskTree.empty) MaskTree.empty) (MaskTree.node
  (MaskTree.node (MaskTree.leaf 7469113550) MaskTree.empty) MaskTree.empty)) (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.leaf 7474618503) MaskTree.empty) MaskTree.empty) (MaskTree.node (MaskTree.node
  (MaskTree.leaf 1198991510) MaskTree.empty) MaskTree.empty))) (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.leaf 7475077255) MaskTree.empty) MaskTree.empty) (MaskTree.node (MaskTree.node
  (MaskTree.leaf 1199220886) MaskTree.empty) MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.leaf 1204933664) MaskTree.empty) MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.leaf
  1204933670) MaskTree.empty) MaskTree.empty)))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.leaf 7475105927) MaskTree.empty) MaskTree.empty) (MaskTree.node (MaskTree.node
  (MaskTree.leaf 1199134870) MaskTree.empty) MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.leaf 1204991008) MaskTree.empty) MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.leaf
  1204991014) MaskTree.empty) MaskTree.empty))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.leaf 1205220384) MaskTree.empty) MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.leaf
  1205220390) MaskTree.empty) MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf
  1115344451) MaskTree.empty) MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.leaf 246525756)
  MaskTree.empty) MaskTree.empty))))))) StepTree.empty)))))))

theorem step7c_valid : checkStepRange 7 54 81 410 canonCodes7 canonCodes8 stepTree7c = true := by
  decide

end Erdos128

end
