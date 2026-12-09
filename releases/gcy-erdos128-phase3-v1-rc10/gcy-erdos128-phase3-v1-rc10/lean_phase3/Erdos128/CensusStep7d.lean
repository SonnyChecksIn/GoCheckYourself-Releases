module

public import Erdos128.CensusCodes

@[expose] public section

namespace Erdos128

/-! # Canonical Census Extension Shard (`k = 7 -> 8`, `i in [81, 107)`) -/

def stepTree7d : StepTree :=
  (StepTree.node (StepTree.node (StepTree.node (StepTree.node (StepTree.node (StepTree.node
  StepTree.empty (StepTree.node StepTree.empty (StepTree.leaf (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 4273017179) (MaskTree.leaf
  4273017193)) (MaskTree.node (MaskTree.leaf 3350860941) MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.leaf
  5424509534) (MaskTree.leaf 5489935524)) (MaskTree.node (MaskTree.leaf 3352699539) MaskTree.empty))) (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.leaf 3771181719) MaskTree.empty) (MaskTree.node (MaskTree.leaf
  4578563806) MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.leaf 6293636959) MaskTree.empty) (MaskTree.node
  (MaskTree.leaf 3504822514) MaskTree.empty)))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.leaf 7475106042) MaskTree.empty) (MaskTree.node (MaskTree.leaf 5096122142) MaskTree.empty)) (MaskTree.node
  (MaskTree.node (MaskTree.leaf 5776074996) MaskTree.empty) (MaskTree.node (MaskTree.leaf 5892490532)
  MaskTree.empty))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 4825591121)
  MaskTree.empty) (MaskTree.node (MaskTree.leaf 4825591142) MaskTree.empty)) (MaskTree.node (MaskTree.node
  (MaskTree.leaf 2713959075) MaskTree.empty) (MaskTree.node (MaskTree.leaf 2565298413) MaskTree.empty))))
  ) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 5106924216)
  (MaskTree.leaf 5442838171)) MaskTree.empty) MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.leaf 4710705742) MaskTree.empty) MaskTree.empty) MaskTree.empty)) (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.leaf 7473267463) MaskTree.empty) MaskTree.empty) MaskTree.empty
  ) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 4710705840) MaskTree.empty)
  MaskTree.empty) MaskTree.empty)))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.leaf 3445256425) (MaskTree.leaf 4342084415)) MaskTree.empty) (MaskTree.node (MaskTree.node
  (MaskTree.leaf 2362831189) (MaskTree.leaf 3270697800)) MaskTree.empty)) MaskTree.empty) (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 2346086726) MaskTree.empty) MaskTree.empty)
  (MaskTree.node (MaskTree.node (MaskTree.leaf 2346086730) MaskTree.empty) MaskTree.empty))
  MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf
  7475106040) (MaskTree.leaf 3268604750)) MaskTree.empty) MaskTree.empty) MaskTree.empty) (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 2346086735) MaskTree.empty) MaskTree.empty)
  MaskTree.empty) MaskTree.empty))))))) StepTree.empty) (StepTree.node (StepTree.node StepTree.empty (StepTree.node
  StepTree.empty (StepTree.leaf (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.leaf 4273017222) (MaskTree.leaf 4273017239)) (MaskTree.node (MaskTree.leaf
  4146157968) MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.leaf 5251914895) MaskTree.empty) (MaskTree.node
  (MaskTree.leaf 4567546602) MaskTree.empty))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf
  5255588495) MaskTree.empty) (MaskTree.node (MaskTree.leaf 4578563818) MaskTree.empty)) (MaskTree.node (MaskTree.node
  (MaskTree.leaf 6293636962) MaskTree.empty) (MaskTree.node (MaskTree.leaf 3504822521) MaskTree.empty))))
  (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 7475106078) MaskTree.empty)
  (MaskTree.node (MaskTree.leaf 7475106089) MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.leaf
  7473267492) MaskTree.empty) (MaskTree.node (MaskTree.leaf 3493808877) MaskTree.empty))) (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.leaf 7475106084) MaskTree.empty) (MaskTree.node (MaskTree.leaf
  3504822509) MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.leaf 2716023499) MaskTree.empty) (MaskTree.node
  (MaskTree.leaf 3504822525) MaskTree.empty))))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.leaf 3299548827) (MaskTree.leaf 4336328422)) MaskTree.empty) MaskTree.empty) (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.leaf 2360971096) MaskTree.empty) MaskTree.empty) MaskTree.empty
  )) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 7473267488)
  MaskTree.empty) MaskTree.empty) MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf
  214871730) MaskTree.empty) MaskTree.empty) MaskTree.empty)))) (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 3294065307) (MaskTree.leaf 4340019942))
  MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.leaf 2362831192) MaskTree.empty) MaskTree.empty
  )) MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf
  7475106080) MaskTree.empty) MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.leaf 209384626)
  MaskTree.empty) MaskTree.empty)) MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.leaf 3294065339) (MaskTree.leaf 3266540279)) MaskTree.empty) MaskTree.empty)
  MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 2356637896)
  MaskTree.empty) MaskTree.empty) MaskTree.empty) MaskTree.empty))))))) (StepTree.node (StepTree.node
  StepTree.empty (StepTree.leaf (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.leaf 4273017144) (MaskTree.leaf 4273017164)) (MaskTree.node (MaskTree.leaf
  4547271960) MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.leaf 4178206011) (MaskTree.leaf
  5406410318)) (MaskTree.node (MaskTree.leaf 6326699065) MaskTree.empty))) (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.leaf 2843373653) (MaskTree.leaf 1750200071)) (MaskTree.node (MaskTree.leaf
  5754965281) MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.leaf 5268498032) (MaskTree.leaf
  5406410483)) (MaskTree.node (MaskTree.leaf 578253422) MaskTree.empty)))) (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.leaf 2834510421) (MaskTree.leaf 1875779847)) MaskTree.empty) (MaskTree.node
  (MaskTree.node (MaskTree.leaf 2834510466) (MaskTree.leaf 425381711)) MaskTree.empty)) (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.leaf 1607868615) (MaskTree.leaf 1624158045)) MaskTree.empty) (MaskTree.node (MaskTree.node
  (MaskTree.leaf 1607868617) (MaskTree.leaf 525525882)) MaskTree.empty)))) (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 4273013563) (MaskTree.leaf 5429236814))
  MaskTree.empty) MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 2843373698)
  (MaskTree.leaf 529998671)) MaskTree.empty) MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.leaf 5298750576) (MaskTree.leaf 5429236979)) MaskTree.empty) MaskTree.empty) (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.leaf 1481830089) (MaskTree.leaf 433467258)) MaskTree.empty)
  MaskTree.empty)))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.leaf 4541189912) MaskTree.empty) (MaskTree.node (MaskTree.leaf 5928251446) MaskTree.empty))
  MaskTree.empty) MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf
  5747019553) MaskTree.empty) MaskTree.empty) MaskTree.empty) MaskTree.empty)) (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 6351159865) MaskTree.empty) MaskTree.empty)
  MaskTree.empty) MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf
  570078318) MaskTree.empty) MaskTree.empty) MaskTree.empty) MaskTree.empty)))))) StepTree.empty))) (StepTree.node
  (StepTree.node (StepTree.node StepTree.empty (StepTree.node StepTree.empty (StepTree.leaf (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf
  4273017217) (MaskTree.leaf 3199308166)) (MaskTree.node (MaskTree.leaf 3072448902) MaskTree.empty)) (MaskTree.node
  (MaskTree.node (MaskTree.leaf 4970079985) MaskTree.empty) (MaskTree.node (MaskTree.leaf 4567546597)
  MaskTree.empty))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 4981079281)
  MaskTree.empty) (MaskTree.node (MaskTree.leaf 4578563813) MaskTree.empty)) (MaskTree.node (MaskTree.node
  (MaskTree.leaf 7233160973) MaskTree.empty) (MaskTree.node (MaskTree.leaf 3504822517) MaskTree.empty))))
  (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 5786396999) (MaskTree.leaf
  3180269854)) (MaskTree.node (MaskTree.leaf 2938324766) MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.leaf
  2565269841) MaskTree.empty) (MaskTree.node (MaskTree.leaf 2554284786) MaskTree.empty))) (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.leaf 2554252625) MaskTree.empty) (MaskTree.node (MaskTree.leaf
  2565298418) MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.leaf 2716023494) MaskTree.empty) (MaskTree.node
  (MaskTree.leaf 2565298425) MaskTree.empty))))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.leaf 4392296177) (MaskTree.leaf 4336328421)) MaskTree.empty) MaskTree.empty) (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.leaf 4356513371) MaskTree.empty) MaskTree.empty) MaskTree.empty
  )) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 2211640145) (MaskTree.leaf
  2207719154)) MaskTree.empty) MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf
  2581809840) MaskTree.empty) MaskTree.empty) MaskTree.empty)))) (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 4386812657) (MaskTree.leaf 4340019941))
  MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.leaf 4351029851) MaskTree.empty) MaskTree.empty
  )) MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf
  2207948625) (MaskTree.leaf 2209575666)) MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.leaf
  2568968368) MaskTree.empty) MaskTree.empty)) MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.leaf 7475106061) (MaskTree.leaf 3266540277)) MaskTree.empty)
  MaskTree.empty) MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf
  2356637894) (MaskTree.leaf 2209575673)) MaskTree.empty) MaskTree.empty) MaskTree.empty))))))) (StepTree.node
  (StepTree.node StepTree.empty (StepTree.leaf (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 7475106004) (MaskTree.leaf 6418141488)) (MaskTree.node
  (MaskTree.leaf 7393616686) (MaskTree.leaf 1051829041))) (MaskTree.node (MaskTree.node (MaskTree.leaf
  7467016917) MaskTree.empty) (MaskTree.node (MaskTree.leaf 7400207661) MaskTree.empty))) (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.leaf 7474356949) MaskTree.empty) (MaskTree.node (MaskTree.leaf
  7409382701) MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.leaf 7468102871) MaskTree.empty) (MaskTree.node
  (MaskTree.leaf 1135862793) MaskTree.empty)))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.leaf 7475045077) MaskTree.empty) (MaskTree.node (MaskTree.leaf 7410300205) MaskTree.empty)) (MaskTree.node
  (MaskTree.node (MaskTree.leaf 7469020375) MaskTree.empty) (MaskTree.node (MaskTree.leaf 1136550921)
  MaskTree.empty))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 7474525399)
  MaskTree.empty) (MaskTree.node (MaskTree.leaf 1140220937) MaskTree.empty)) (MaskTree.node (MaskTree.node
  (MaskTree.leaf 1183676934) MaskTree.empty) (MaskTree.node (MaskTree.leaf 1200450063) MaskTree.empty))))
  ) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 7475102421)
  MaskTree.empty) (MaskTree.node (MaskTree.leaf 7410386221) MaskTree.empty)) (MaskTree.node (MaskTree.node
  (MaskTree.leaf 7469106391) MaskTree.empty) (MaskTree.node (MaskTree.leaf 1136608265) MaskTree.empty)))
  (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 7474611415) MaskTree.empty) (MaskTree.node
  (MaskTree.leaf 1140278281) MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.leaf 1183820294)
  MaskTree.empty) (MaskTree.node (MaskTree.leaf 1200564751) MaskTree.empty)))) (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.leaf 7475070167) MaskTree.empty) (MaskTree.node (MaskTree.leaf
  1140507657) MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.leaf 1184737798) MaskTree.empty) (MaskTree.node
  (MaskTree.leaf 1201252879) MaskTree.empty))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf
  1190242822) MaskTree.empty) (MaskTree.node (MaskTree.leaf 1204922895) MaskTree.empty)) (MaskTree.node (MaskTree.node
  (MaskTree.leaf 1190242836) MaskTree.empty) (MaskTree.node (MaskTree.leaf 1190242840) MaskTree.empty))))
  )) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf
  7475106005) MaskTree.empty) (MaskTree.node (MaskTree.leaf 7410393389) MaskTree.empty)) (MaskTree.node (MaskTree.node
  (MaskTree.leaf 7469113559) MaskTree.empty) (MaskTree.node (MaskTree.leaf 1136601097) MaskTree.empty)))
  (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 7474618583) MaskTree.empty) (MaskTree.node
  (MaskTree.leaf 1140271113) MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.leaf 1183831046)
  MaskTree.empty) (MaskTree.node (MaskTree.leaf 1200575503) MaskTree.empty)))) (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.leaf 7475077335) MaskTree.empty) (MaskTree.node (MaskTree.leaf
  1140500489) MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.leaf 1184748550) MaskTree.empty) (MaskTree.node
  (MaskTree.leaf 1201263631) MaskTree.empty))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf
  1190253574) MaskTree.empty) (MaskTree.node (MaskTree.leaf 1204933647) MaskTree.empty)) (MaskTree.node (MaskTree.node
  (MaskTree.leaf 1190253588) MaskTree.empty) (MaskTree.node (MaskTree.leaf 1190253592) MaskTree.empty))))
  ) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 7475106007)
  MaskTree.empty) (MaskTree.node (MaskTree.leaf 1140414473) MaskTree.empty)) (MaskTree.node (MaskTree.node
  (MaskTree.leaf 1184805894) MaskTree.empty) (MaskTree.node (MaskTree.leaf 1201320975) MaskTree.empty)))
  (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 1190310918) MaskTree.empty) (MaskTree.node
  (MaskTree.leaf 1204990991) MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.leaf 1190310932)
  MaskTree.empty) (MaskTree.node (MaskTree.leaf 1190310936) MaskTree.empty)))) (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.leaf 1190540294) MaskTree.empty) (MaskTree.node (MaskTree.leaf
  1205220367) MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.leaf 1190540308) MaskTree.empty) (MaskTree.node
  (MaskTree.leaf 1190540312) MaskTree.empty))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf
  1186870292) MaskTree.empty) (MaskTree.node (MaskTree.leaf 1186870296) MaskTree.empty)) (MaskTree.node (MaskTree.node
  (MaskTree.leaf 1123730974) MaskTree.empty) (MaskTree.node (MaskTree.leaf 234501146) MaskTree.empty)))))
  )))) StepTree.empty)) (StepTree.node StepTree.empty (StepTree.node (StepTree.node StepTree.empty (StepTree.leaf
  (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.leaf 4273017172) (MaskTree.leaf 3199308123)) (MaskTree.node (MaskTree.leaf 3619291790)
  MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.leaf 7118125107) (MaskTree.leaf 5251914921)) (MaskTree.node
  (MaskTree.leaf 3486916754) MaskTree.empty))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf
  5115296328) MaskTree.empty) (MaskTree.node (MaskTree.leaf 4712781020) MaskTree.empty)) (MaskTree.node (MaskTree.node
  (MaskTree.leaf 5115296428) MaskTree.empty) (MaskTree.node (MaskTree.leaf 2699515621) MaskTree.empty))))
  (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 5920614197) (MaskTree.leaf
  3180269818)) (MaskTree.node (MaskTree.leaf 1603962001) MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.leaf
  2699487042) (MaskTree.leaf 801483015)) (MaskTree.node (MaskTree.leaf 532288659) MaskTree.empty))) (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.leaf 2850240589) MaskTree.empty) (MaskTree.node (MaskTree.leaf
  2699515614) MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.leaf 2850240620) MaskTree.empty) (MaskTree.node
  (MaskTree.leaf 2699515626) MaskTree.empty))))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.leaf 4031150713) (MaskTree.leaf 6535585521)) MaskTree.empty) MaskTree.empty) (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.leaf 4981204513) MaskTree.empty) MaskTree.empty) MaskTree.empty
  )) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 2825353339) (MaskTree.leaf
  7473267587)) MaskTree.empty) MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf
  2850244248) MaskTree.empty) MaskTree.empty) MaskTree.empty)))) (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 2259787611) (MaskTree.leaf 6649409693))
  MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.leaf 5756273321) (MaskTree.leaf 1755260656))
  MaskTree.empty)) MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf
  1606560506) (MaskTree.leaf 665265852)) MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.leaf
  667265799) (MaskTree.leaf 1759357187)) MaskTree.empty)) MaskTree.empty)) (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 7475106033) (MaskTree.leaf 7475106169))
  MaskTree.empty) MaskTree.empty) MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.leaf 658893699) (MaskTree.leaf 568239790)) MaskTree.empty) MaskTree.empty) MaskTree.empty))))
  )) StepTree.empty)))) (StepTree.node (StepTree.node (StepTree.node (StepTree.node StepTree.empty (StepTree.node
  StepTree.empty (StepTree.leaf (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.leaf 3199308141) (MaskTree.leaf 3199308150)) (MaskTree.node (MaskTree.leaf
  5909722185) MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.leaf 5924402249) MaskTree.empty) (MaskTree.node
  (MaskTree.leaf 5923241049) MaskTree.empty))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf
  5577076924) (MaskTree.leaf 4520087416)) (MaskTree.node (MaskTree.leaf 5909722354) MaskTree.empty)) (MaskTree.node
  (MaskTree.node (MaskTree.leaf 5924402418) MaskTree.empty) (MaskTree.node (MaskTree.leaf 4984749235)
  MaskTree.empty)))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf
  5577969340) (MaskTree.leaf 4521030008)) (MaskTree.node (MaskTree.leaf 5909489394) MaskTree.empty)) (MaskTree.node
  (MaskTree.node (MaskTree.leaf 5924169458) MaskTree.empty) (MaskTree.node (MaskTree.leaf 4983613107)
  MaskTree.empty))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 2356842258) (MaskTree.leaf
  2239394683)) (MaskTree.node (MaskTree.leaf 1951330507) MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.leaf
  1921970379) MaskTree.empty) (MaskTree.node (MaskTree.leaf 861303549) MaskTree.empty))))) (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 7474873088) (MaskTree.leaf
  4485222222)) MaskTree.empty) MaskTree.empty) MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.leaf 7475106051) (MaskTree.leaf 2239394686)) MaskTree.empty) MaskTree.empty)
  MaskTree.empty))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.leaf 7475106048) (MaskTree.leaf 4485476686)) MaskTree.empty) MaskTree.empty) (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.leaf 7474873091) (MaskTree.leaf 2238914430)) MaskTree.empty) MaskTree.empty))
  MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf
  5290758240) (MaskTree.leaf 4485476708)) MaskTree.empty) MaskTree.empty) MaskTree.empty) MaskTree.empty)
  ))))) (StepTree.node (StepTree.node StepTree.empty (StepTree.leaf (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 6418141392) (MaskTree.leaf
  6418141486)) (MaskTree.node (MaskTree.leaf 2125570331) (MaskTree.leaf 1051829037))) (MaskTree.node (MaskTree.node
  (MaskTree.leaf 6410052300) MaskTree.empty) (MaskTree.node (MaskTree.leaf 7385230033) MaskTree.empty)))
  (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 6417392332) MaskTree.empty) (MaskTree.node
  (MaskTree.leaf 7390735057) MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.leaf 1167057930)
  MaskTree.empty) (MaskTree.node (MaskTree.leaf 1135816262) MaskTree.empty)))) (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.leaf 6418080460) MaskTree.empty) (MaskTree.node (MaskTree.leaf
  7391193809) MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.leaf 1167975434) MaskTree.empty) (MaskTree.node
  (MaskTree.leaf 1136275014) MaskTree.empty))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf
  1173480458) MaskTree.empty) (MaskTree.node (MaskTree.leaf 1138110022) MaskTree.empty)) (MaskTree.node (MaskTree.node
  (MaskTree.leaf 1200446771) MaskTree.empty) (MaskTree.node (MaskTree.leaf 1200446777) MaskTree.empty))))
  ) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 6418137804)
  MaskTree.empty) (MaskTree.node (MaskTree.leaf 7391222481) MaskTree.empty)) (MaskTree.node (MaskTree.node
  (MaskTree.leaf 1168061450) MaskTree.empty) (MaskTree.node (MaskTree.leaf 1136217670) MaskTree.empty)))
  (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 1173566474) MaskTree.empty) (MaskTree.node
  (MaskTree.leaf 1138052678) MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.leaf 1200532787)
  MaskTree.empty) (MaskTree.node (MaskTree.leaf 1200532793) MaskTree.empty)))) (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.leaf 1174025226) MaskTree.empty) (MaskTree.node (MaskTree.leaf
  1137364550) MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.leaf 1200991539) MaskTree.empty) (MaskTree.node
  (MaskTree.leaf 1200991545) MaskTree.empty))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf
  1202826547) MaskTree.empty) (MaskTree.node (MaskTree.leaf 1202826553) MaskTree.empty)) (MaskTree.node (MaskTree.node
  (MaskTree.leaf 1205220394) MaskTree.empty) (MaskTree.node (MaskTree.leaf 231845597) MaskTree.empty)))))
  ) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf
  2024910107) (MaskTree.leaf 967945517)) MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.leaf
  7469113553) MaskTree.empty) MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf
  7474618577) MaskTree.empty) MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.leaf 1202923078)
  MaskTree.empty) MaskTree.empty))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf
  7475077329) MaskTree.empty) MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.leaf 1203381830)
  MaskTree.empty) MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 1205216838
  ) MaskTree.empty) MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.leaf 1183670073)
  MaskTree.empty) MaskTree.empty)))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.leaf 7475106001) MaskTree.empty) MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.leaf
  1203324486) MaskTree.empty) MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf
  1205159494) MaskTree.empty) MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.leaf 1183756089)
  MaskTree.empty) MaskTree.empty))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf
  1204471366) MaskTree.empty) MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.leaf 1184214841)
  MaskTree.empty) MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 1186049849
  ) MaskTree.empty) MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.leaf 265399005)
  MaskTree.empty) MaskTree.empty)))))))) StepTree.empty)) (StepTree.node (StepTree.node StepTree.empty (StepTree.node
  StepTree.empty (StepTree.leaf (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.leaf 7475106096) (MaskTree.leaf 7475106201)) (MaskTree.node (MaskTree.leaf
  7393616689) MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.leaf 7467017009) MaskTree.empty) (MaskTree.node
  (MaskTree.leaf 7400207666) MaskTree.empty))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf
  7474357041) MaskTree.empty) (MaskTree.node (MaskTree.leaf 7409382706) MaskTree.empty)) (MaskTree.node (MaskTree.node
  (MaskTree.leaf 7468102962) MaskTree.empty) (MaskTree.node (MaskTree.leaf 1147922952) MaskTree.empty))))
  (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 7475045169) MaskTree.empty)
  (MaskTree.node (MaskTree.leaf 7410300210) MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.leaf
  7469020466) MaskTree.empty) (MaskTree.node (MaskTree.leaf 1149069832) MaskTree.empty))) (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.leaf 7474525490) MaskTree.empty) (MaskTree.node (MaskTree.leaf
  1156409864) MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.leaf 1200450056) MaskTree.empty) (MaskTree.node
  (MaskTree.leaf 1200450070) MaskTree.empty))))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.leaf 7475102513) MaskTree.empty) (MaskTree.node (MaskTree.leaf 7410386226)
  MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.leaf 7469106482) MaskTree.empty) (MaskTree.node
  (MaskTree.leaf 1149184520) MaskTree.empty))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf
  7474611506) MaskTree.empty) (MaskTree.node (MaskTree.leaf 1156524552) MaskTree.empty)) (MaskTree.node (MaskTree.node
  (MaskTree.leaf 1200564744) MaskTree.empty) (MaskTree.node (MaskTree.leaf 1200564758) MaskTree.empty))))
  (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 7475070258) MaskTree.empty)
  (MaskTree.node (MaskTree.leaf 1157212680) MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.leaf
  1201252872) MaskTree.empty) (MaskTree.node (MaskTree.leaf 1201252886) MaskTree.empty))) (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.leaf 1204922888) MaskTree.empty) (MaskTree.node (MaskTree.leaf
  1204922902) MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.leaf 1190242838) MaskTree.empty) (MaskTree.node
  (MaskTree.leaf 1204922906) MaskTree.empty)))))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.leaf 7475106097) MaskTree.empty) (MaskTree.node (MaskTree.leaf
  7410393394) MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.leaf 7469113650) MaskTree.empty) (MaskTree.node
  (MaskTree.leaf 1149195272) MaskTree.empty))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf
  7474618674) MaskTree.empty) (MaskTree.node (MaskTree.leaf 1156535304) MaskTree.empty)) (MaskTree.node (MaskTree.node
  (MaskTree.leaf 1200575496) MaskTree.empty) (MaskTree.node (MaskTree.leaf 1200575510) MaskTree.empty))))
  (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 7475077426) MaskTree.empty)
  (MaskTree.node (MaskTree.leaf 1157223432) MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.leaf
  1201263624) MaskTree.empty) (MaskTree.node (MaskTree.leaf 1201263638) MaskTree.empty))) (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.leaf 1204933640) MaskTree.empty) (MaskTree.node (MaskTree.leaf
  1204933654) MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.leaf 1190253590) MaskTree.empty) (MaskTree.node
  (MaskTree.leaf 1204933658) MaskTree.empty))))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.leaf 7475106098) MaskTree.empty) (MaskTree.node (MaskTree.leaf 1157280776)
  MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.leaf 1201320968) MaskTree.empty) (MaskTree.node
  (MaskTree.leaf 1201320982) MaskTree.empty))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf
  1204990984) MaskTree.empty) (MaskTree.node (MaskTree.leaf 1204990998) MaskTree.empty)) (MaskTree.node (MaskTree.node
  (MaskTree.leaf 1190310934) MaskTree.empty) (MaskTree.node (MaskTree.leaf 1204991002) MaskTree.empty))))
  (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 1205220360) MaskTree.empty)
  (MaskTree.node (MaskTree.leaf 1205220374) MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.leaf
  1190540310) MaskTree.empty) (MaskTree.node (MaskTree.leaf 1205220378) MaskTree.empty))) (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.leaf 1186870294) MaskTree.empty) (MaskTree.node (MaskTree.leaf
  1203385370) MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.leaf 1174025242) MaskTree.empty) (MaskTree.node
  (MaskTree.leaf 1205220383) MaskTree.empty)))))))))) (StepTree.node (StepTree.node StepTree.empty (StepTree.leaf
  (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.leaf 7475106021) (MaskTree.leaf 7475106164)) (MaskTree.node (MaskTree.leaf 3618836604)
  MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.leaf 7471206642) (MaskTree.leaf 7471206778)) (MaskTree.node
  (MaskTree.leaf 3925354699) MaskTree.empty))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf
  7474876658) (MaskTree.leaf 7474876794)) (MaskTree.node (MaskTree.leaf 3923519691) MaskTree.empty)) (MaskTree.node
  (MaskTree.node (MaskTree.leaf 1435438987) (MaskTree.leaf 380510090)) (MaskTree.node (MaskTree.leaf
  1940983589) MaskTree.empty)))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf
  7475106026) MaskTree.empty) (MaskTree.node (MaskTree.leaf 3602092181) MaskTree.empty)) (MaskTree.node (MaskTree.node
  (MaskTree.leaf 7473271021) MaskTree.empty) (MaskTree.node (MaskTree.leaf 1939173641) MaskTree.empty)))
  (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 7475106029) MaskTree.empty) (MaskTree.node
  (MaskTree.leaf 1941008649) MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.leaf 5740152614)
  MaskTree.empty) (MaskTree.node (MaskTree.leaf 1941008651) MaskTree.empty))))) (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 7475106023) (MaskTree.leaf 3452596581)) (MaskTree.node
  (MaskTree.leaf 6300697459) MaskTree.empty)) MaskTree.empty) MaskTree.empty) MaskTree.empty)) (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 7475106022) (MaskTree.leaf
  7475106165)) MaskTree.empty) MaskTree.empty) MaskTree.empty) MaskTree.empty) (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 7475106024) (MaskTree.leaf 3436540287))
  MaskTree.empty) MaskTree.empty) MaskTree.empty) MaskTree.empty))))) StepTree.empty))) (StepTree.node (StepTree.node
  (StepTree.node StepTree.empty (StepTree.node StepTree.empty (StepTree.leaf (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 7475106073) (MaskTree.leaf
  7475106194)) (MaskTree.node (MaskTree.leaf 2394026262) MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.leaf
  7471206685) MaskTree.empty) (MaskTree.node (MaskTree.leaf 6632665355) MaskTree.empty))) (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.leaf 7474876701) MaskTree.empty) (MaskTree.node (MaskTree.leaf
  6638170379) MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.leaf 7472812323) MaskTree.empty) (MaskTree.node
  (MaskTree.leaf 7472812330) MaskTree.empty)))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.leaf 7475106077) MaskTree.empty) (MaskTree.node (MaskTree.leaf 6638629131) MaskTree.empty)) (MaskTree.node
  (MaskTree.node (MaskTree.leaf 7473271075) MaskTree.empty) (MaskTree.node (MaskTree.leaf 7473271082)
  MaskTree.empty))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 7475106083)
  MaskTree.empty) (MaskTree.node (MaskTree.leaf 7475106090) MaskTree.empty)) (MaskTree.node (MaskTree.node
  (MaskTree.leaf 5886985511) MaskTree.empty) (MaskTree.node (MaskTree.leaf 8414630187) MaskTree.empty))))
  ) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 7475106074)
  (MaskTree.leaf 7475106196)) (MaskTree.node (MaskTree.leaf 2394026274) MaskTree.empty)) MaskTree.empty)
  MaskTree.empty) MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.leaf 6535585682) (MaskTree.leaf 7475106195)) MaskTree.empty) MaskTree.empty)
  MaskTree.empty) MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.leaf 6535585684) (MaskTree.leaf 7475106198)) MaskTree.empty) MaskTree.empty) MaskTree.empty)
  MaskTree.empty)))))) (StepTree.node (StepTree.node StepTree.empty (StepTree.leaf (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 6418141399) (MaskTree.leaf
  6418141490)) (MaskTree.node (MaskTree.leaf 3254343689) (MaskTree.leaf 4328174600))) (MaskTree.node (MaskTree.node
  (MaskTree.leaf 6410052314) MaskTree.empty) (MaskTree.node (MaskTree.leaf 3254343760) MaskTree.empty)))
  (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 6417392346) MaskTree.empty) (MaskTree.node
  (MaskTree.leaf 3252508752) MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.leaf 7472812251)
  MaskTree.empty) (MaskTree.node (MaskTree.leaf 2298075195) MaskTree.empty)))) (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.leaf 6418080474) MaskTree.empty) (MaskTree.node (MaskTree.leaf
  3251361872) MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.leaf 7473271003) MaskTree.empty) (MaskTree.node
  (MaskTree.leaf 2297387067) MaskTree.empty))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf
  7475106011) MaskTree.empty) (MaskTree.node (MaskTree.leaf 2290047035) MaskTree.empty)) (MaskTree.node (MaskTree.node
  (MaskTree.leaf 1200450411) MaskTree.empty) (MaskTree.node (MaskTree.leaf 1200450418) MaskTree.empty))))
  ) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 6418137816)
  MaskTree.empty) MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.leaf 2024630679) MaskTree.empty
  ) MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 2020960663)
  MaskTree.empty) MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.leaf 1200564966) MaskTree.empty
  ) MaskTree.empty))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf
  2020272535) MaskTree.empty) MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.leaf 1201253094)
  MaskTree.empty) MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 1204923110
  ) MaskTree.empty) MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.leaf 1204923112)
  MaskTree.empty) MaskTree.empty))))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.leaf 6418141400) MaskTree.empty) MaskTree.empty) (MaskTree.node (MaskTree.node
  (MaskTree.leaf 2024623511) MaskTree.empty) MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.leaf 2020953495) MaskTree.empty) MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.leaf
  1200575718) MaskTree.empty) MaskTree.empty))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.leaf 2020265367) MaskTree.empty) MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.leaf
  1201263846) MaskTree.empty) MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf
  1204933862) MaskTree.empty) MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.leaf 1204933864)
  MaskTree.empty) MaskTree.empty)))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.leaf 7475106009) MaskTree.empty) MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.leaf
  1201321052) MaskTree.empty) MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf
  1204991068) MaskTree.empty) MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.leaf 1204991075)
  MaskTree.empty) MaskTree.empty))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf
  1205220444) MaskTree.empty) MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.leaf 1205220451)
  MaskTree.empty) MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 1203385443
  ) MaskTree.empty) MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.leaf 1205220456)
  MaskTree.empty) MaskTree.empty)))))))) StepTree.empty)) (StepTree.node StepTree.empty (StepTree.node (StepTree.node
  StepTree.empty (StepTree.leaf (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.leaf 7475106037) (MaskTree.leaf 7475106173)) (MaskTree.node (MaskTree.leaf
  6621884686) MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.leaf 7471206670) (MaskTree.leaf
  7471206792)) (MaskTree.node (MaskTree.leaf 6632640293) MaskTree.empty))) (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.leaf 7474876665) MaskTree.empty) (MaskTree.node (MaskTree.leaf 6638170377)
  MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.leaf 7472812297) MaskTree.empty) (MaskTree.node
  (MaskTree.leaf 3923519784) MaskTree.empty)))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.leaf 7475106041) MaskTree.empty) (MaskTree.node (MaskTree.leaf 6638629129) MaskTree.empty)) (MaskTree.node
  (MaskTree.node (MaskTree.leaf 7473271049) MaskTree.empty) (MaskTree.node (MaskTree.leaf 3921914152)
  MaskTree.empty))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 7475106045)
  MaskTree.empty) (MaskTree.node (MaskTree.leaf 6035879179) MaskTree.empty)) (MaskTree.node (MaskTree.node
  (MaskTree.leaf 5886985483) MaskTree.empty) (MaskTree.node (MaskTree.leaf 8414630186) MaskTree.empty))))
  ) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 6655144317)
  (MaskTree.leaf 7475106176)) (MaskTree.node (MaskTree.leaf 6621884808) MaskTree.empty)) MaskTree.empty)
  MaskTree.empty) MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.leaf 7475106039) (MaskTree.leaf 7475106175)) MaskTree.empty) MaskTree.empty)
  MaskTree.empty) MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.leaf 6655144319) (MaskTree.leaf 4541190036)) MaskTree.empty) MaskTree.empty) MaskTree.empty)
  MaskTree.empty))))) StepTree.empty))))) (StepTree.node (StepTree.node (StepTree.node (StepTree.node (StepTree.node
  StepTree.empty (StepTree.node StepTree.empty (StepTree.leaf (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 7475106038) (MaskTree.leaf
  7475106174)) (MaskTree.node (MaskTree.leaf 7239411582) MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.leaf
  7470973713) (MaskTree.leaf 7470973834)) (MaskTree.node (MaskTree.leaf 7235454858) MaskTree.empty))) (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.leaf 7123806078) MaskTree.empty) (MaskTree.node (MaskTree.leaf
  4014238092) MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.leaf 7136364426) MaskTree.empty) (MaskTree.node
  (MaskTree.leaf 7235454861) MaskTree.empty)))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.leaf 7475106043) MaskTree.empty) (MaskTree.node (MaskTree.leaf 5918664584) MaskTree.empty))
  MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 5935179656) MaskTree.empty)
  (MaskTree.node (MaskTree.leaf 5926807330) MaskTree.empty)) MaskTree.empty))) (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 7239411451) (MaskTree.leaf 5449282440))
  MaskTree.empty) MaskTree.empty) MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.leaf 7475106044) MaskTree.empty) MaskTree.empty) MaskTree.empty) MaskTree.empty))) (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 6535585662) (MaskTree.leaf
  4250076044)) MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.leaf 6665670538) (MaskTree.leaf
  7470973837)) MaskTree.empty)) MaskTree.empty) MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.leaf 5583499656) (MaskTree.leaf 5575242018)) MaskTree.empty)
  MaskTree.empty) MaskTree.empty) MaskTree.empty)))))) (StepTree.node (StepTree.node StepTree.empty (StepTree.leaf
  (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.leaf 6418141389) (MaskTree.leaf 6418141485)) (MaskTree.node (MaskTree.leaf 3199308055) (MaskTree.leaf
  5401819145))) (MaskTree.node (MaskTree.node (MaskTree.leaf 2178796044) MaskTree.empty) (MaskTree.node (MaskTree.leaf
  1051829016) MaskTree.empty))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 2180631052)
  MaskTree.empty) (MaskTree.node (MaskTree.leaf 1049994008) MaskTree.empty)) (MaskTree.node (MaskTree.node
  (MaskTree.leaf 1116692015) MaskTree.empty) (MaskTree.node (MaskTree.leaf 179433017) MaskTree.empty))))
  (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 2179942924) MaskTree.empty)
  (MaskTree.node (MaskTree.leaf 1049535256) MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.leaf
  1117380143) MaskTree.empty) (MaskTree.node (MaskTree.leaf 179203641) MaskTree.empty))) (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.leaf 1121050159) MaskTree.empty) (MaskTree.node (MaskTree.leaf 175533625)
  MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.leaf 1200450410) MaskTree.empty) (MaskTree.node
  (MaskTree.leaf 1200450417) MaskTree.empty))))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.leaf 6418137809) (MaskTree.leaf 6418137903)) MaskTree.empty) (MaskTree.node (MaskTree.node
  (MaskTree.leaf 2024630556) MaskTree.empty) MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.leaf 2020960540) MaskTree.empty) MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.leaf
  1202926685) MaskTree.empty) MaskTree.empty))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.leaf 2020272412) MaskTree.empty) MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.leaf
  1203385437) MaskTree.empty) MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf
  1205220445) MaskTree.empty) MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.leaf 1200450412)
  MaskTree.empty) MaskTree.empty))))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.leaf 6418141390) MaskTree.empty) MaskTree.empty) (MaskTree.node (MaskTree.node
  (MaskTree.leaf 965565801) MaskTree.empty) MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.leaf 963730793) MaskTree.empty) MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.leaf
  1200547135) MaskTree.empty) MaskTree.empty))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.leaf 963272041) MaskTree.empty) MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.leaf
  1201005887) MaskTree.empty) MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf
  1202840895) MaskTree.empty) MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.leaf 1205216871)
  MaskTree.empty) MaskTree.empty)))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.leaf 7475105999) MaskTree.empty) MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.leaf
  1203321002) MaskTree.empty) MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf
  1205156010) MaskTree.empty) MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.leaf 261051623)
  MaskTree.empty) MaskTree.empty))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf
  1204467882) MaskTree.empty) MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.leaf 261739751)
  MaskTree.empty) MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 265409767)
  MaskTree.empty) MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.leaf 265409768) MaskTree.empty)
  MaskTree.empty)))))))) StepTree.empty)) (StepTree.node (StepTree.node StepTree.empty (StepTree.node
  StepTree.empty (StepTree.leaf (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.leaf 3199308167) (MaskTree.leaf 5478642536)) (MaskTree.node (MaskTree.leaf
  3199308177) MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.leaf 3184628113) MaskTree.empty) (MaskTree.node
  (MaskTree.leaf 7437947175) MaskTree.empty))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf
  3180958097) MaskTree.empty) (MaskTree.node (MaskTree.leaf 7443452199) MaskTree.empty)) (MaskTree.node (MaskTree.node
  (MaskTree.leaf 7472812327) MaskTree.empty) (MaskTree.node (MaskTree.leaf 6035649835) MaskTree.empty))))
  (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 3180269969) MaskTree.empty)
  (MaskTree.node (MaskTree.leaf 7443910951) MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.leaf
  7473271079) MaskTree.empty) (MaskTree.node (MaskTree.leaf 6035879211) MaskTree.empty))) (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.leaf 7475106087) MaskTree.empty) (MaskTree.node (MaskTree.leaf
  6026704171) MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.leaf 5938623787) MaskTree.empty) (MaskTree.node
  (MaskTree.leaf 8414630188) MaskTree.empty))))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.leaf 6418137960) (MaskTree.leaf 6418138006)) MaskTree.empty) MaskTree.empty)
  MaskTree.empty) MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.leaf 6418141544) (MaskTree.leaf 6418141590)) MaskTree.empty) MaskTree.empty)
  MaskTree.empty) MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.leaf 5612859798) (MaskTree.leaf 7475106200)) MaskTree.empty) MaskTree.empty) MaskTree.empty)
  MaskTree.empty)))))) (StepTree.node (StepTree.node StepTree.empty (StepTree.leaf (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 7475106016) (MaskTree.leaf
  7475106161)) (MaskTree.node (MaskTree.leaf 7240221553) MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.leaf
  7028969789) (MaskTree.leaf 7471206771)) (MaskTree.node (MaskTree.leaf 7236322163) MaskTree.empty))) (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.leaf 7025299773) (MaskTree.leaf 7474876787)) (MaskTree.node (MaskTree.leaf
  7239992179) MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.leaf 7028511038) (MaskTree.leaf
  1452183432)) (MaskTree.node (MaskTree.leaf 1921970568) MaskTree.empty)))) (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.leaf 7024382269) (MaskTree.leaf 7475106163)) (MaskTree.node (MaskTree.leaf
  7240221555) MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.leaf 7028969790) (MaskTree.leaf
  1452642184)) (MaskTree.node (MaskTree.leaf 1922429320) MaskTree.empty))) (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.leaf 7025299774) (MaskTree.leaf 1454477192)) (MaskTree.node (MaskTree.leaf
  1924264328) MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.leaf 7475106020) (MaskTree.leaf
  1924239138)) (MaskTree.node (MaskTree.leaf 1454502178) MaskTree.empty))))) (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 7240221409) MaskTree.empty) (MaskTree.node
  (MaskTree.leaf 7240221554) MaskTree.empty)) MaskTree.empty) MaskTree.empty) MaskTree.empty)) (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 7475106017) (MaskTree.leaf
  7475106162)) MaskTree.empty) MaskTree.empty) MaskTree.empty) MaskTree.empty) (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 7475106019) MaskTree.empty) MaskTree.empty)
  MaskTree.empty) MaskTree.empty) MaskTree.empty))))) StepTree.empty))) (StepTree.node (StepTree.node (StepTree.node
  StepTree.empty (StepTree.node StepTree.empty (StepTree.leaf (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 4273017218) (MaskTree.leaf
  5442859705)) (MaskTree.node (MaskTree.leaf 5920732345) MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.leaf
  6023492793) MaskTree.empty) (MaskTree.node (MaskTree.leaf 6023492889) MaskTree.empty))) (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.leaf 6025327801) MaskTree.empty) (MaskTree.node (MaskTree.leaf
  6025327897) MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.leaf 5937247513) MaskTree.empty) (MaskTree.node
  (MaskTree.leaf 7233161095) MaskTree.empty)))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.leaf 7475106064) (MaskTree.leaf 3180269855)) (MaskTree.node (MaskTree.leaf 2938324767)
  MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.leaf 2850244383) MaskTree.empty) (MaskTree.node
  (MaskTree.leaf 7132235542) MaskTree.empty))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf
  2837399327) MaskTree.empty) (MaskTree.node (MaskTree.leaf 7145080598) MaskTree.empty)) (MaskTree.node (MaskTree.node
  (MaskTree.leaf 7233160982) MaskTree.empty) (MaskTree.node (MaskTree.leaf 7233161105) MaskTree.empty))))
  ) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 6382355129)
  (MaskTree.leaf 6382355225)) MaskTree.empty) MaskTree.empty) MaskTree.empty) (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.leaf 2374988063) (MaskTree.leaf 6669799190)) MaskTree.empty)
  MaskTree.empty) MaskTree.empty))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.leaf 6382358713) (MaskTree.leaf 6382358809)) MaskTree.empty) MaskTree.empty)
  MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 2374962975)
  (MaskTree.leaf 6669824278)) MaskTree.empty) MaskTree.empty) MaskTree.empty)) (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 5577077017) (MaskTree.leaf 7475106183))
  MaskTree.empty) MaskTree.empty) MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.leaf 7475106070) (MaskTree.leaf 7475106193)) MaskTree.empty) MaskTree.empty) MaskTree.empty))
  ))))) (StepTree.node (StepTree.node StepTree.empty (StepTree.leaf (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 6418141397) (MaskTree.leaf
  6418141489)) (MaskTree.node (MaskTree.leaf 2125570349) (MaskTree.leaf 2125570354))) (MaskTree.node (MaskTree.node
  (MaskTree.leaf 7469113558) MaskTree.empty) (MaskTree.node (MaskTree.leaf 1051829039) MaskTree.empty)))
  (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 7474618582) MaskTree.empty) (MaskTree.node
  (MaskTree.leaf 1049994031) MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.leaf 7470461146)
  MaskTree.empty) (MaskTree.node (MaskTree.leaf 1135816272) MaskTree.empty)))) (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.leaf 7475077334) MaskTree.empty) (MaskTree.node (MaskTree.leaf
  1049535279) MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.leaf 7471149274) MaskTree.empty) (MaskTree.node
  (MaskTree.leaf 1136275024) MaskTree.empty))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf
  7474819290) MaskTree.empty) (MaskTree.node (MaskTree.leaf 1138110032) MaskTree.empty)) (MaskTree.node (MaskTree.node
  (MaskTree.leaf 1183670070) MaskTree.empty) (MaskTree.node (MaskTree.leaf 1200450273) MaskTree.empty))))
  ) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 7475106006)
  MaskTree.empty) (MaskTree.node (MaskTree.leaf 1049449263) MaskTree.empty)) (MaskTree.node (MaskTree.node
  (MaskTree.leaf 7471206618) MaskTree.empty) (MaskTree.node (MaskTree.leaf 1136217680) MaskTree.empty)))
  (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 7474876634) MaskTree.empty) (MaskTree.node
  (MaskTree.leaf 1138052688) MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.leaf 1183756086)
  MaskTree.empty) (MaskTree.node (MaskTree.leaf 1200564961) MaskTree.empty)))) (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.leaf 7475106010) MaskTree.empty) (MaskTree.node (MaskTree.leaf
  1137364560) MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.leaf 1184214838) MaskTree.empty) (MaskTree.node
  (MaskTree.leaf 1201253089) MaskTree.empty))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf
  1186049846) MaskTree.empty) (MaskTree.node (MaskTree.leaf 1204923105) MaskTree.empty)) (MaskTree.node (MaskTree.node
  (MaskTree.leaf 1204923101) MaskTree.empty) (MaskTree.node (MaskTree.leaf 1204923107) MaskTree.empty))))
  )) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf
  2024910229) MaskTree.empty) MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.leaf 7469113560)
  MaskTree.empty) MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 7474618584
  ) MaskTree.empty) MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.leaf 1200575522)
  MaskTree.empty) MaskTree.empty))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf
  7475077336) MaskTree.empty) MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.leaf 1201263650)
  MaskTree.empty) MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 1204933666
  ) MaskTree.empty) MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.leaf 1183670076)
  MaskTree.empty) MaskTree.empty)))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.leaf 7475106008) MaskTree.empty) MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.leaf
  1201320994) MaskTree.empty) MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf
  1204991010) MaskTree.empty) MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.leaf 1183756092)
  MaskTree.empty) MaskTree.empty))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf
  1205220386) MaskTree.empty) MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.leaf 1184214844)
  MaskTree.empty) MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 1186049852
  ) MaskTree.empty) MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.leaf 1121336900)
  MaskTree.empty) MaskTree.empty)))))))) StepTree.empty)) (StepTree.node StepTree.empty (StepTree.node (StepTree.node
  StepTree.empty (StepTree.leaf (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.leaf 7475106032) (MaskTree.leaf 7475106168)) (MaskTree.node (MaskTree.leaf
  5920732488) MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.leaf 7470973683) (MaskTree.leaf
  7470973819)) (MaskTree.node (MaskTree.leaf 5920732538) MaskTree.empty))) (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.leaf 5937247560) MaskTree.empty) (MaskTree.node (MaskTree.leaf 5926807153)
  MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.leaf 5937247610) MaskTree.empty) (MaskTree.node
  (MaskTree.leaf 5889150348) MaskTree.empty)))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.leaf 7475106035) (MaskTree.leaf 7475106171)) (MaskTree.node (MaskTree.leaf 5918664570)
  MaskTree.empty)) MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 5935179642
  ) MaskTree.empty) (MaskTree.node (MaskTree.leaf 5893286284) MaskTree.empty)) MaskTree.empty))) (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 4258337027) (MaskTree.leaf
  3453055369)) MaskTree.empty) MaskTree.empty) MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.leaf 6298306905) (MaskTree.leaf 4526535050)) MaskTree.empty) MaskTree.empty)
  MaskTree.empty))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.leaf 4250075907) (MaskTree.leaf 3444772745)) MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.leaf
  6294192473) (MaskTree.leaf 4518252426)) MaskTree.empty)) MaskTree.empty) MaskTree.empty) (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 6300700990) (MaskTree.leaf
  5165977828)) MaskTree.empty) MaskTree.empty) MaskTree.empty) MaskTree.empty))))) StepTree.empty)))) (StepTree.node
  (StepTree.node (StepTree.node (StepTree.node StepTree.empty (StepTree.node StepTree.empty (StepTree.leaf
  (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.leaf 3199308153) (MaskTree.leaf 5424968526)) (MaskTree.node (MaskTree.leaf 5909489326)
  MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.leaf 5924169390) MaskTree.empty) (MaskTree.node
  (MaskTree.leaf 5923137203) MaskTree.empty))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf
  7474873103) (MaskTree.leaf 7474873225)) (MaskTree.node (MaskTree.leaf 6023604107) MaskTree.empty)) (MaskTree.node
  (MaskTree.node (MaskTree.leaf 5920843659) MaskTree.empty) (MaskTree.node (MaskTree.leaf 5790188804)
  MaskTree.empty)))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf
  7475106054) MaskTree.empty) (MaskTree.node (MaskTree.leaf 5909489422) MaskTree.empty)) (MaskTree.node (MaskTree.node
  (MaskTree.leaf 5924169486) MaskTree.empty) (MaskTree.node (MaskTree.leaf 5923137302) MaskTree.empty)))
  (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 7475106058) MaskTree.empty) (MaskTree.node
  (MaskTree.leaf 4011370789) MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.leaf 3908610341)
  MaskTree.empty) (MaskTree.node (MaskTree.leaf 2837166347) MaskTree.empty))))) (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 7474873100) (MaskTree.leaf 5424968573))
  MaskTree.empty) MaskTree.empty) MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.leaf 5085112059) MaskTree.empty) MaskTree.empty) MaskTree.empty) MaskTree.empty))) (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 5559185742) (MaskTree.leaf
  7475106181)) MaskTree.empty) MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf
  6669569929) (MaskTree.leaf 7474873228)) MaskTree.empty) MaskTree.empty)) MaskTree.empty) (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 5559185789) (MaskTree.leaf
  5290758426)) MaskTree.empty) MaskTree.empty) MaskTree.empty) MaskTree.empty)))))) (StepTree.node (StepTree.node
  StepTree.empty (StepTree.leaf (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.leaf 5346496767) (MaskTree.leaf 5346496815)) (MaskTree.node (MaskTree.leaf
  3199308056) (MaskTree.leaf 5401822800))) (MaskTree.node (MaskTree.node (MaskTree.leaf 6311202002)
  MaskTree.empty) (MaskTree.node (MaskTree.leaf 5655971373) MaskTree.empty))) (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.leaf 6417653971) MaskTree.empty) (MaskTree.node (MaskTree.leaf 2123735329)
  MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.leaf 2180634788) MaskTree.empty) (MaskTree.node
  (MaskTree.leaf 3508488814) MaskTree.empty)))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.leaf 6418112723) MaskTree.empty) (MaskTree.node (MaskTree.leaf 2123276577) MaskTree.empty)) (MaskTree.node
  (MaskTree.node (MaskTree.leaf 2179946660) MaskTree.empty) (MaskTree.node (MaskTree.leaf 3508259438)
  MaskTree.empty))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 1171387615)
  MaskTree.empty) (MaskTree.node (MaskTree.leaf 183881018) MaskTree.empty)) (MaskTree.node (MaskTree.node
  (MaskTree.leaf 1196547438) MaskTree.empty) (MaskTree.node (MaskTree.leaf 1196547443) MaskTree.empty))))
  ) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 6418141394)
  MaskTree.empty) MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.leaf 5809047631) MaskTree.empty
  ) MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 2226778788)
  MaskTree.empty) MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.leaf 1181921096) MaskTree.empty
  ) MaskTree.empty))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf
  2226090660) MaskTree.empty) MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.leaf 1182150472)
  MaskTree.empty) MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 1186049902
  ) MaskTree.empty) MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.leaf 1205220465)
  MaskTree.empty) MaskTree.empty))))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.leaf 3090275608) (MaskTree.leaf 5429097040)) MaskTree.empty) MaskTree.empty) (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.leaf 2018888993) MaskTree.empty) MaskTree.empty) MaskTree.empty
  )) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 2018430241)
  MaskTree.empty) MaskTree.empty) MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf
  244708666) MaskTree.empty) MaskTree.empty) MaskTree.empty))) (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.leaf 5697897005) MaskTree.empty) MaskTree.empty) MaskTree.empty
  ) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 3583967854) MaskTree.empty)
  MaskTree.empty) MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf
  3583738478) MaskTree.empty) MaskTree.empty) MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.leaf 1186049907) MaskTree.empty) MaskTree.empty) MaskTree.empty))))))) StepTree.empty)) (StepTree.node
  StepTree.empty (StepTree.node (StepTree.node StepTree.empty (StepTree.leaf (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 4273017155) (MaskTree.leaf
  4273017171)) (MaskTree.node (MaskTree.leaf 3618836619) MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.leaf
  6665695467) (MaskTree.leaf 5622084736)) (MaskTree.node (MaskTree.leaf 3486687377) MaskTree.empty))) (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.leaf 6667505387) (MaskTree.leaf 5633091200)) (MaskTree.node (MaskTree.leaf
  3483010193) MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.leaf 5756896965) (MaskTree.leaf
  4045232308)) (MaskTree.node (MaskTree.leaf 5756897054) MaskTree.empty)))) (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.leaf 7475106027) MaskTree.empty) (MaskTree.node (MaskTree.leaf
  3618836625) MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.leaf 6024639685) MaskTree.empty) (MaskTree.node
  (MaskTree.leaf 6024639774) MaskTree.empty))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf
  6035646149) MaskTree.empty) (MaskTree.node (MaskTree.leaf 6035646238) MaskTree.empty)) (MaskTree.node (MaskTree.node
  (MaskTree.leaf 7475106030) MaskTree.empty) (MaskTree.node (MaskTree.leaf 8414630185) MaskTree.empty))))
  ) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 3461542227)
  (MaskTree.leaf 6667505385)) MaskTree.empty) MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.leaf 5763176064) (MaskTree.leaf 5611848940)) MaskTree.empty) MaskTree.empty)) (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 5898769536) MaskTree.empty) MaskTree.empty)
  MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 3915147444) MaskTree.empty)
  MaskTree.empty) MaskTree.empty)))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.leaf 3465187155) (MaskTree.leaf 6665695465)) MaskTree.empty) (MaskTree.node (MaskTree.node
  (MaskTree.leaf 5755843200) (MaskTree.leaf 6665695468)) MaskTree.empty)) MaskTree.empty) (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 5902443136) MaskTree.empty) MaskTree.empty)
  (MaskTree.node (MaskTree.node (MaskTree.leaf 3924315316) MaskTree.empty) MaskTree.empty))
  MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf
  7475106025) (MaskTree.leaf 7475106166)) MaskTree.empty) MaskTree.empty) MaskTree.empty) (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 7475106028) MaskTree.empty) MaskTree.empty)
  MaskTree.empty) MaskTree.empty)))))) StepTree.empty))) (StepTree.node (StepTree.node (StepTree.node
  StepTree.empty (StepTree.node StepTree.empty (StepTree.leaf (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 6418141543) (MaskTree.leaf
  6418141589)) (MaskTree.node (MaskTree.leaf 3199308174) MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.leaf
  6410052451) MaskTree.empty) (MaskTree.node (MaskTree.leaf 6292031375) MaskTree.empty))) (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.leaf 6417392483) MaskTree.empty) (MaskTree.node (MaskTree.leaf
  6295701391) MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.leaf 6293636961) MaskTree.empty) (MaskTree.node
  (MaskTree.leaf 1116666923) MaskTree.empty)))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.leaf 6418080611) MaskTree.empty) (MaskTree.node (MaskTree.leaf 6295930767) MaskTree.empty)) (MaskTree.node
  (MaskTree.node (MaskTree.leaf 6294095713) MaskTree.empty) (MaskTree.node (MaskTree.leaf 1117125675)
  MaskTree.empty))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 6295930721)
  MaskTree.empty) (MaskTree.node (MaskTree.leaf 1118960683) MaskTree.empty)) (MaskTree.node (MaskTree.node
  (MaskTree.leaf 1205220474) MaskTree.empty) (MaskTree.node (MaskTree.leaf 1205220490) MaskTree.empty))))
  ) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 2022533838)
  (MaskTree.leaf 2022533848)) MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.leaf 965569234)
  MaskTree.empty) MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 963734226)
  MaskTree.empty) MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.leaf 265696383) MaskTree.empty)
  MaskTree.empty))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 963275474)
  MaskTree.empty) MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.leaf 265467007) MaskTree.empty)
  MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 261796991) MaskTree.empty)
  MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.leaf 260922737) MaskTree.empty) MaskTree.empty)
  )))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf
  2022530254) (MaskTree.leaf 2022530264)) MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.leaf
  965565650) MaskTree.empty) MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf
  963730642) MaskTree.empty) MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.leaf 265692799)
  MaskTree.empty) MaskTree.empty))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf
  963271890) MaskTree.empty) MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.leaf 265463423)
  MaskTree.empty) MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 261793407)
  MaskTree.empty) MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.leaf 260926321) MaskTree.empty)
  MaskTree.empty)))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf
  2022533839) (MaskTree.leaf 2022533849)) MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.leaf
  1352619565) MaskTree.empty) MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf
  1358124589) MaskTree.empty) MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.leaf 263316805)
  MaskTree.empty) MaskTree.empty))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf
  1358583341) MaskTree.empty) MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.leaf 263087429)
  MaskTree.empty) MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 259417413)
  MaskTree.empty) MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.leaf 260926322) MaskTree.empty)
  MaskTree.empty))))))))) (StepTree.node (StepTree.node StepTree.empty (StepTree.leaf (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 7475106012) (MaskTree.leaf
  7475106154)) (MaskTree.node (MaskTree.leaf 3621130362) MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.leaf
  7471206622) (MaskTree.leaf 7471206766)) (MaskTree.node (MaskTree.leaf 2681606268) MaskTree.empty))) (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.leaf 7474876638) (MaskTree.leaf 7474876782)) (MaskTree.node (MaskTree.leaf
  2679771260) MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.leaf 1787760486) (MaskTree.leaf
  380739465)) (MaskTree.node (MaskTree.leaf 1921970446) MaskTree.empty)))) (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.leaf 7475106014) (MaskTree.leaf 7475106158)) (MaskTree.node (MaskTree.leaf
  2679312508) MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.leaf 1788448614) (MaskTree.leaf
  380510089)) (MaskTree.node (MaskTree.leaf 1922429198) MaskTree.empty))) (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.leaf 1792118630) (MaskTree.leaf 376840073)) (MaskTree.node (MaskTree.leaf 1924264206)
  MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.leaf 1924239135) (MaskTree.leaf 2106417380)) (MaskTree.node
  (MaskTree.leaf 1454502166) MaskTree.empty))))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.leaf 6300697401) (MaskTree.leaf 7475106156)) (MaskTree.node (MaskTree.leaf
  6300697457) MaskTree.empty)) MaskTree.empty) MaskTree.empty) MaskTree.empty)) (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 6300700982) (MaskTree.leaf
  7475106155)) MaskTree.empty) MaskTree.empty) MaskTree.empty) MaskTree.empty) (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 7475106013) (MaskTree.leaf 3184627944))
  MaskTree.empty) MaskTree.empty) MaskTree.empty) MaskTree.empty))))) StepTree.empty)) (StepTree.node
  StepTree.empty (StepTree.node (StepTree.node StepTree.empty (StepTree.leaf (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 6418141522) (MaskTree.leaf
  5346496871)) (MaskTree.node (MaskTree.leaf 5228475751) MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.leaf
  6410052448) (MaskTree.leaf 1051829091)) (MaskTree.node (MaskTree.leaf 933807971) MaskTree.empty))) (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.leaf 1201321079) MaskTree.empty) (MaskTree.node (MaskTree.leaf
  1201321095) MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.leaf 1203385464) MaskTree.empty) (MaskTree.node
  (MaskTree.leaf 1203385480) MaskTree.empty)))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.leaf 1201091703) MaskTree.empty) (MaskTree.node (MaskTree.leaf 1201091719) MaskTree.empty)) (MaskTree.node
  (MaskTree.node (MaskTree.leaf 1202926712) MaskTree.empty) (MaskTree.node (MaskTree.leaf 1202926728)
  MaskTree.empty))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 1201321081)
  MaskTree.empty) (MaskTree.node (MaskTree.leaf 1201321097) MaskTree.empty)) (MaskTree.node (MaskTree.node
  (MaskTree.leaf 1115061292) MaskTree.empty) (MaskTree.node (MaskTree.leaf 179436587) MaskTree.empty)))))
  (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 2022533751) (MaskTree.leaf
  2022533767)) MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.leaf 2024630392) (MaskTree.leaf
  2024630408)) MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 259703975)
  MaskTree.empty) MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.leaf 1889359675) MaskTree.empty
  ) MaskTree.empty))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf
  259474599) MaskTree.empty) MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.leaf 1888212795)
  MaskTree.empty) MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 1121308193
  ) MaskTree.empty) MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.leaf 1115061305)
  MaskTree.empty) MaskTree.empty))))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.leaf 2022530167) (MaskTree.leaf 2022530183)) MaskTree.empty) (MaskTree.node (MaskTree.node
  (MaskTree.leaf 2024623224) (MaskTree.leaf 2024623240)) MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.leaf 259696807) MaskTree.empty) MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.leaf
  1889352507) MaskTree.empty) MaskTree.empty))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.leaf 259467431) MaskTree.empty) MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.leaf
  1888205627) MaskTree.empty) MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf
  1121318945) MaskTree.empty) MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.leaf 1115057721)
  MaskTree.empty) MaskTree.empty)))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.leaf 2022533753) (MaskTree.leaf 2022533769)) MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.leaf
  1350522924) (MaskTree.leaf 297748011)) MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf
  1356060193) MaskTree.empty) MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.leaf 1350522937)
  MaskTree.empty) MaskTree.empty))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf
  1356748321) MaskTree.empty) MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.leaf 1350293561)
  MaskTree.empty) MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 1356748340
  ) MaskTree.empty) MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.leaf 1350522939)
  MaskTree.empty) MaskTree.empty)))))))) StepTree.empty))))))

theorem step7d_valid : checkStepRange 7 81 107 410 canonCodes7 canonCodes8 stepTree7d = true := by
  decide

end Erdos128

end
