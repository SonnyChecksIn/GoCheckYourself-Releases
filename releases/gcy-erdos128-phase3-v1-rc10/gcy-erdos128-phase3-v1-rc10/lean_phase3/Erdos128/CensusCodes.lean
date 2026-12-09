module

public import Erdos128.CensusCore

@[expose] public section

namespace Erdos128

/-!
# Canonical Triangle-Free Graph Codes (`k = 0..8`: `1,1,2,3,7,14,38,107,410`)

Bit-packed canonical graph codes matching `verify_bundle.py` / `cert_full_0253.json`
(`host 61 = 14712832`, `0..409` indexing).
-/

def canonCodes0 : NatTree :=
  (NatTree.leaf 0)

def canonCodes1 : NatTree :=
  (NatTree.leaf 0)

def canonCodes2 : NatTree :=
  (NatTree.node (NatTree.leaf 0) (NatTree.leaf 1))

def canonCodes3 : NatTree :=
  (NatTree.node (NatTree.node (NatTree.leaf 0) (NatTree.leaf 6)) (NatTree.node (NatTree.leaf 2)
  NatTree.empty))

def canonCodes4 : NatTree :=
  (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 0) (NatTree.leaf 26)) (NatTree.node (NatTree.leaf
  18) (NatTree.leaf 56))) (NatTree.node (NatTree.node (NatTree.leaf 8) (NatTree.leaf 30)) (NatTree.node (NatTree.leaf
  24) NatTree.empty)))

def canonCodes5 : NatTree :=
  (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 0) (NatTree.leaf 392)) (NatTree.node
  (NatTree.leaf 200) (NatTree.leaf 472))) (NatTree.node (NatTree.node (NatTree.leaf 136) (NatTree.leaf
  448)) (NatTree.node (NatTree.leaf 216) NatTree.empty))) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf
  64) (NatTree.leaf 410)) (NatTree.node (NatTree.leaf 210) (NatTree.leaf 960))) (NatTree.node (NatTree.node
  (NatTree.leaf 192) (NatTree.leaf 456)) (NatTree.node (NatTree.leaf 222) NatTree.empty))))

def canonCodes6 : NatTree :=
  (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 0) (NatTree.leaf
  15552)) (NatTree.node (NatTree.leaf 6344) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.leaf
  3282) NatTree.empty) (NatTree.node (NatTree.leaf 12480) NatTree.empty))) (NatTree.node (NatTree.node (NatTree.node
  (NatTree.leaf 3072) (NatTree.leaf 28894)) (NatTree.node (NatTree.leaf 7360) NatTree.empty)) (NatTree.node
  (NatTree.node (NatTree.leaf 4232) NatTree.empty) (NatTree.node (NatTree.leaf 14400) NatTree.empty)))) (NatTree.node
  (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 1246) (NatTree.leaf 28864)) (NatTree.node (NatTree.leaf
  7232) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.leaf 3294) NatTree.empty) (NatTree.node (NatTree.leaf
  12510) NatTree.empty))) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 3208) NatTree.empty) (NatTree.node
  (NatTree.leaf 7384) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.leaf 5256) NatTree.empty) (NatTree.node
  (NatTree.leaf 15360) NatTree.empty))))) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node
  (NatTree.leaf 1024) (NatTree.leaf 20690)) (NatTree.node (NatTree.leaf 7168) NatTree.empty)) (NatTree.node
  (NatTree.node (NatTree.leaf 3288) NatTree.empty) (NatTree.node (NatTree.leaf 12498) NatTree.empty))) (NatTree.node
  (NatTree.node (NatTree.node (NatTree.leaf 3136) (NatTree.leaf 31744)) (NatTree.node (NatTree.leaf 7368)
  NatTree.empty)) (NatTree.node (NatTree.node (NatTree.leaf 4312) NatTree.empty) (NatTree.node (NatTree.leaf
  14536) NatTree.empty)))) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 2112) (NatTree.leaf
  28882)) (NatTree.node (NatTree.leaf 7304) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.leaf
  3482) NatTree.empty) (NatTree.node (NatTree.leaf 13504) NatTree.empty))) (NatTree.node (NatTree.node (NatTree.node
  (NatTree.leaf 3264) NatTree.empty) (NatTree.node (NatTree.leaf 10440) NatTree.empty)) (NatTree.node (NatTree.node
  (NatTree.leaf 6208) NatTree.empty) (NatTree.node (NatTree.leaf 15424) NatTree.empty))))))

def canonCodes7 : NatTree :=
  (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf
  0) (NatTree.leaf 493632)) (NatTree.node (NatTree.leaf 229376) (NatTree.leaf 1445000))) (NatTree.node (NatTree.node
  (NatTree.leaf 101592) (NatTree.leaf 924808)) (NatTree.node (NatTree.leaf 396504) NatTree.empty))) (NatTree.node
  (NatTree.node (NatTree.node (NatTree.leaf 66782) (NatTree.leaf 724032)) (NatTree.node (NatTree.leaf
  265626) (NatTree.leaf 1969288))) (NatTree.node (NatTree.node (NatTree.leaf 134554) (NatTree.leaf
  1087688)) (NatTree.node (NatTree.leaf 429248) NatTree.empty)))) (NatTree.node (NatTree.node (NatTree.node
  (NatTree.node (NatTree.leaf 34014) (NatTree.leaf 497728)) (NatTree.node (NatTree.leaf 232512) (NatTree.leaf
  1838216))) (NatTree.node (NatTree.node (NatTree.leaf 134280) (NatTree.leaf 1015808)) (NatTree.node (NatTree.leaf
  399560) NatTree.empty))) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 100416) (NatTree.leaf
  918750)) (NatTree.node (NatTree.leaf 396352) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.leaf
  197632) (NatTree.leaf 1313928)) (NatTree.node (NatTree.leaf 464008) NatTree.empty))))) (NatTree.node (NatTree.node
  (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 3482) (NatTree.leaf 494656)) (NatTree.node (NatTree.leaf
  231488) (NatTree.leaf 1576146))) (NatTree.node (NatTree.node (NatTree.leaf 132318) (NatTree.leaf 984064
  )) (NatTree.node (NatTree.leaf 396698) NatTree.empty))) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf
  99328) (NatTree.leaf 789720)) (NatTree.node (NatTree.leaf 395328) (NatTree.leaf 2064384))) (NatTree.node
  (NatTree.node (NatTree.leaf 167048) (NatTree.leaf 1180894)) (NatTree.node (NatTree.leaf 461888)
  NatTree.empty)))) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 37080) (NatTree.leaf
  592960)) (NatTree.node (NatTree.leaf 232640) (NatTree.leaf 1967326))) (NatTree.node (NatTree.node (NatTree.leaf
  134354) (NatTree.leaf 1018880)) (NatTree.node (NatTree.leaf 429056) NatTree.empty))) (NatTree.node (NatTree.node
  (NatTree.node (NatTree.leaf 101512) (NatTree.leaf 920712)) (NatTree.node (NatTree.leaf 396480)
  NatTree.empty)) (NatTree.node (NatTree.node (NatTree.leaf 199890) (NatTree.leaf 1443038)) (NatTree.node
  (NatTree.leaf 491520) NatTree.empty)))))) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node
  (NatTree.node (NatTree.leaf 1246) (NatTree.leaf 494592)) (NatTree.node (NatTree.leaf 230400) (NatTree.leaf
  1445274))) (NatTree.node (NatTree.node (NatTree.leaf 101598) (NatTree.leaf 953344)) (NatTree.node (NatTree.leaf
  396510) NatTree.empty))) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 98304) (NatTree.leaf
  789640)) (NatTree.node (NatTree.leaf 394462) (NatTree.leaf 1969374))) (NatTree.node (NatTree.node (NatTree.leaf
  165952) (NatTree.leaf 1115358)) (NatTree.node (NatTree.leaf 459776) NatTree.empty)))) (NatTree.node (NatTree.node
  (NatTree.node (NatTree.node (NatTree.leaf 36050) (NatTree.leaf 504000)) (NatTree.node (NatTree.leaf
  232584) (NatTree.leaf 1838296))) (NatTree.node (NatTree.node (NatTree.leaf 134336) (NatTree.leaf
  1016832)) (NatTree.node (NatTree.leaf 428096) NatTree.empty))) (NatTree.node (NatTree.node (NatTree.node
  (NatTree.leaf 101376) (NatTree.leaf 920576)) (NatTree.node (NatTree.leaf 396424) NatTree.empty)) (NatTree.node
  (NatTree.node (NatTree.leaf 199744) (NatTree.leaf 1314202)) (NatTree.node (NatTree.leaf 465096)
  NatTree.empty))))) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf
  32768) (NatTree.leaf 494784)) (NatTree.node (NatTree.leaf 232448) (NatTree.leaf 1707218))) (NatTree.node
  (NatTree.node (NatTree.leaf 133184) (NatTree.leaf 986176)) (NatTree.node (NatTree.leaf 398472)
  NatTree.empty))) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 99550) (NatTree.leaf 826368))
  (NatTree.node (NatTree.leaf 396288) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.leaf 168152) (NatTree.leaf
  1182856)) (NatTree.node (NatTree.leaf 461960) NatTree.empty)))) (NatTree.node (NatTree.node (NatTree.node
  (NatTree.node (NatTree.leaf 66560) (NatTree.leaf 658642)) (NatTree.node (NatTree.leaf 232664) (NatTree.leaf
  1969152))) (NatTree.node (NatTree.node (NatTree.leaf 134360) (NatTree.leaf 1049822)) (NatTree.node (NatTree.leaf
  429120) NatTree.empty))) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 101568) (NatTree.leaf
  920786)) (NatTree.node (NatTree.leaf 396498) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.leaf
  200090) (NatTree.leaf 1444864)) (NatTree.node (NatTree.leaf 492544) NatTree.empty)))))))

def canonCodes8 : NatTree :=
  (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node
  (NatTree.node (NatTree.leaf 0) (NatTree.leaf 100699346)) (NatTree.node (NatTree.leaf 29494408) (NatTree.leaf
  226559198))) (NatTree.node (NatTree.node (NatTree.leaf 14779392) (NatTree.leaf 142609818)) (NatTree.node
  (NatTree.leaf 58820672) NatTree.empty))) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf
  8389854) (NatTree.leaf 125996168)) (NatTree.node (NatTree.leaf 42110088) NatTree.empty)) (NatTree.node
  (NatTree.node (NatTree.leaf 25232606) (NatTree.leaf 184747008)) (NatTree.node (NatTree.leaf 71304414)
  NatTree.empty)))) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 4230354) (NatTree.leaf
  117574872)) (NatTree.node (NatTree.leaf 31689920) (NatTree.leaf 251889728))) (NatTree.node (NatTree.node
  (NatTree.leaf 18910418) (NatTree.leaf 159419602)) (NatTree.node (NatTree.leaf 62947328) NatTree.empty))
  ) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 10552320) (NatTree.leaf 132120576)) (NatTree.node
  (NatTree.leaf 50466202) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.leaf 25333976) (NatTree.leaf
  201592218)) (NatTree.node (NatTree.leaf 83889562) NatTree.empty))))) (NatTree.node (NatTree.node (NatTree.node
  (NatTree.node (NatTree.node (NatTree.leaf 2131166) (NatTree.leaf 109283392)) (NatTree.node (NatTree.leaf
  31557696) (NatTree.leaf 251790558))) (NatTree.node (NatTree.node (NatTree.leaf 16878728) (NatTree.leaf
  151127262)) (NatTree.node (NatTree.leaf 58920146) NatTree.empty))) (NatTree.node (NatTree.node (NatTree.node
  (NatTree.leaf 8489984) (NatTree.leaf 126749906)) (NatTree.node (NatTree.leaf 46303296) NatTree.empty))
  (NatTree.node (NatTree.node (NatTree.leaf 25267422) (NatTree.leaf 193037534)) (NatTree.node (NatTree.leaf
  75597022) NatTree.empty)))) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf
  6358238) (NatTree.leaf 121865216)) (NatTree.node (NatTree.leaf 33688986) (NatTree.leaf 260148446))) (NatTree.node
  (NatTree.node (NatTree.leaf 23300160) (NatTree.leaf 167972050)) (NatTree.node (NatTree.leaf 65111040)
  NatTree.empty))) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 12682240) (NatTree.leaf
  136514624)) (NatTree.node (NatTree.leaf 52661248) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.leaf
  27363392) (NatTree.leaf 218107290)) (NatTree.node (NatTree.leaf 92376200) NatTree.empty)))))) (NatTree.node
  (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 37080) (NatTree.leaf
  101059806)) (NatTree.node (NatTree.leaf 31490048) (NatTree.leaf 235277722))) (NatTree.node (NatTree.node
  (NatTree.leaf 14781656) (NatTree.leaf 146804122)) (NatTree.node (NatTree.leaf 58852574) NatTree.empty))
  ) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 8425688) (NatTree.leaf 126225544)) (NatTree.node
  (NatTree.leaf 44207240) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.leaf 25266240) (NatTree.leaf
  192939230)) (NatTree.node (NatTree.leaf 72221918) NatTree.empty)))) (NatTree.node (NatTree.node (NatTree.node
  (NatTree.node (NatTree.leaf 6292702) (NatTree.leaf 117670912)) (NatTree.node (NatTree.leaf 31853760) (NatTree.leaf
  260113630))) (NatTree.node (NatTree.node (NatTree.leaf 21137472) (NatTree.leaf 167872576)) (NatTree.node
  (NatTree.leaf 65011712) NatTree.empty))) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf
  12586394) (NatTree.leaf 134221210)) (NatTree.node (NatTree.leaf 50793608) NatTree.empty)) (NatTree.node
  (NatTree.node (NatTree.leaf 25562334) (NatTree.leaf 209716446)) (NatTree.node (NatTree.leaf 84054232)
  NatTree.empty))))) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf
  2264200) (NatTree.leaf 117476562)) (NatTree.node (NatTree.leaf 31591616) (NatTree.leaf 251858130))) (NatTree.node
  (NatTree.node (NatTree.leaf 16911552) (NatTree.leaf 153291840)) (NatTree.node (NatTree.leaf 60883968)
  NatTree.empty))) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 8522962) (NatTree.leaf
  127798494)) (NatTree.node (NatTree.leaf 50433160) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.leaf
  25300178) (NatTree.leaf 201393374)) (NatTree.node (NatTree.leaf 75730056) NatTree.empty)))) (NatTree.node
  (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 6392832) (NatTree.leaf 125929536)) (NatTree.node
  (NatTree.leaf 42043456) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.leaf 25199838) (NatTree.leaf
  184586456)) (NatTree.node (NatTree.leaf 67110110) NatTree.empty))) (NatTree.node (NatTree.node (NatTree.node
  (NatTree.leaf 14680064) (NatTree.leaf 140510430)) (NatTree.node (NatTree.leaf 58757336) NatTree.empty))
  (NatTree.node (NatTree.node (NatTree.leaf 27495616) (NatTree.leaf 218271960)) (NatTree.node (NatTree.leaf
  92474778) NatTree.empty))))))) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node
  (NatTree.node (NatTree.leaf 3482) (NatTree.leaf 100764864)) (NatTree.node (NatTree.leaf 29527176) (NatTree.leaf
  234982592))) (NatTree.node (NatTree.node (NatTree.leaf 14781440) (NatTree.leaf 142643416)) (NatTree.node
  (NatTree.leaf 58821768) NatTree.empty))) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf
  8422622) (NatTree.leaf 126061784)) (NatTree.node (NatTree.leaf 42339464) NatTree.empty)) (NatTree.node
  (NatTree.node (NatTree.leaf 25265152) (NatTree.leaf 184781960)) (NatTree.node (NatTree.leaf 71402496)
  NatTree.empty)))) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 4361352) (NatTree.leaf
  117608664)) (NatTree.node (NatTree.leaf 31853568) (NatTree.leaf 260048094))) (NatTree.node (NatTree.node
  (NatTree.leaf 19074258) (NatTree.leaf 159481856)) (NatTree.node (NatTree.leaf 63014976) NatTree.empty))
  ) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 10620040) (NatTree.leaf 132218880)) (NatTree.node
  (NatTree.leaf 50531738) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.leaf 25562304) (NatTree.leaf
  205554910)) (NatTree.node (NatTree.leaf 84018398) NatTree.empty))))) (NatTree.node (NatTree.node (NatTree.node
  (NatTree.node (NatTree.node (NatTree.leaf 2134232) (NatTree.leaf 109448402)) (NatTree.node (NatTree.leaf
  31558848) (NatTree.leaf 251792794))) (NatTree.node (NatTree.node (NatTree.leaf 16910400) (NatTree.leaf
  151129498)) (NatTree.node (NatTree.leaf 59116754) NatTree.empty))) (NatTree.node (NatTree.node (NatTree.node
  (NatTree.leaf 8490200) (NatTree.leaf 127272158)) (NatTree.node (NatTree.leaf 50367698) NatTree.empty))
  (NatTree.node (NatTree.node (NatTree.leaf 25300104) (NatTree.leaf 201327838)) (NatTree.node (NatTree.leaf
  75629790) NatTree.empty)))) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf
  6391006) (NatTree.leaf 125895902)) (NatTree.node (NatTree.leaf 38145088) NatTree.empty)) (NatTree.node
  (NatTree.node (NatTree.leaf 25167070) (NatTree.leaf 172362816)) (NatTree.node (NatTree.leaf 65209344)
  NatTree.empty))) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 12749960) (NatTree.leaf
  138546586)) (NatTree.node (NatTree.leaf 58754270) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.leaf
  27364544) (NatTree.leaf 218236126)) (NatTree.node (NatTree.leaf 92408968) NatTree.empty)))))) (NatTree.node
  (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 2098398) (NatTree.leaf
  109186258)) (NatTree.node (NatTree.leaf 31555584) (NatTree.leaf 243370048))) (NatTree.node (NatTree.node
  (NatTree.leaf 16813266) (NatTree.leaf 150998426)) (NatTree.node (NatTree.leaf 58854610) NatTree.empty))
  ) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 8455390) (NatTree.leaf 126225624)) (NatTree.node
  (NatTree.leaf 44502152) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.leaf 25267392) (NatTree.leaf
  192975064)) (NatTree.node (NatTree.leaf 75531486) NatTree.empty)))) (NatTree.node (NatTree.node (NatTree.node
  (NatTree.node (NatTree.leaf 6325470) (NatTree.leaf 117673176)) (NatTree.node (NatTree.leaf 33590482) (NatTree.leaf
  260146398))) (NatTree.node (NatTree.node (NatTree.leaf 23201856) (NatTree.leaf 167906714)) (NatTree.node
  (NatTree.leaf 65078272) NatTree.empty))) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf
  12618962) (NatTree.leaf 136316126)) (NatTree.node (NatTree.leaf 52658176) NatTree.empty)) (NatTree.node
  (NatTree.node (NatTree.leaf 27361280) (NatTree.leaf 209816712)) (NatTree.node (NatTree.leaf 92278170)
  NatTree.empty))))) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf
  4227072) (NatTree.leaf 117572830)) (NatTree.node (NatTree.leaf 31654912) (NatTree.leaf 251887616))) (NatTree.node
  (NatTree.node (NatTree.leaf 16911770) (NatTree.leaf 159384798)) (NatTree.node (NatTree.leaf 60916736)
  NatTree.empty))) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 8556760) (NatTree.leaf
  130056192)) (NatTree.node (NatTree.leaf 50463966) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.leaf
  25300378) (NatTree.leaf 201458910)) (NatTree.node (NatTree.leaf 76418184) NatTree.empty)))) (NatTree.node
  (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 6393048) (NatTree.leaf 125963400)) (NatTree.node
  (NatTree.leaf 42077394) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.leaf 25202904) (NatTree.leaf
  184683930)) (NatTree.node (NatTree.leaf 67241182) NatTree.empty))) (NatTree.node (NatTree.node (NatTree.node
  (NatTree.leaf 14746624) (NatTree.leaf 140774810)) (NatTree.node (NatTree.leaf 58818560) NatTree.empty))
  (NatTree.node (NatTree.node (NatTree.leaf 29459456) (NatTree.leaf 226495898)) (NatTree.node (NatTree.leaf
  93195474) NatTree.empty)))))))) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node
  (NatTree.node (NatTree.node (NatTree.leaf 1246) (NatTree.leaf 100763712)) (NatTree.node (NatTree.leaf
  29526080) (NatTree.leaf 234981440))) (NatTree.node (NatTree.node (NatTree.leaf 14780480) (NatTree.leaf
  142642386)) (NatTree.node (NatTree.leaf 58821632) NatTree.empty))) (NatTree.node (NatTree.node (NatTree.node
  (NatTree.leaf 8392090) (NatTree.leaf 126060608)) (NatTree.node (NatTree.leaf 42142784) NatTree.empty))
  (NatTree.node (NatTree.node (NatTree.leaf 25264128) (NatTree.leaf 184781824)) (NatTree.node (NatTree.leaf
  71337182) NatTree.empty)))) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf
  4231384) (NatTree.leaf 117575066)) (NatTree.node (NatTree.leaf 31852608) (NatTree.leaf 251890904))) (NatTree.node
  (NatTree.node (NatTree.leaf 19007552) (NatTree.leaf 159420632)) (NatTree.node (NatTree.leaf 63013888)
  NatTree.empty))) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 10586176) (NatTree.leaf
  132153344)) (NatTree.node (NatTree.leaf 50529280) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.leaf
  25398488) (NatTree.leaf 205522142)) (NatTree.node (NatTree.leaf 83987592) NatTree.empty))))) (NatTree.node
  (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 2133202) (NatTree.leaf 109446366)
  ) (NatTree.node (NatTree.leaf 31558656) (NatTree.leaf 251792594))) (NatTree.node (NatTree.node (NatTree.leaf
  16909534) (NatTree.leaf 151129298)) (NatTree.node (NatTree.leaf 58952840) NatTree.empty))) (NatTree.node
  (NatTree.node (NatTree.node (NatTree.leaf 8490176) (NatTree.leaf 127011976)) (NatTree.node (NatTree.leaf
  46337088) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.leaf 25298142) (NatTree.leaf 193038400))
  (NatTree.node (NatTree.leaf 75598984) NatTree.empty)))) (NatTree.node (NatTree.node (NatTree.node (NatTree.node
  (NatTree.leaf 6389760) (NatTree.leaf 125830366)) (NatTree.node (NatTree.leaf 33754322) (NatTree.leaf
  266338304))) (NatTree.node (NatTree.node (NatTree.leaf 23301312) (NatTree.leaf 170003866)) (NatTree.node
  (NatTree.leaf 65113088) NatTree.empty))) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf
  12717266) (NatTree.leaf 138413278)) (NatTree.node (NatTree.leaf 58721502) NatTree.empty)) (NatTree.node
  (NatTree.node (NatTree.leaf 27364352) (NatTree.leaf 218205320)) (NatTree.node (NatTree.leaf 92407006)
  NatTree.empty)))))) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node
  (NatTree.leaf 2097152) (NatTree.leaf 109152320)) (NatTree.node (NatTree.leaf 31523840) (NatTree.leaf
  243305682))) (NatTree.node (NatTree.node (NatTree.leaf 16780698) (NatTree.leaf 146836690)) (NatTree.node
  (NatTree.leaf 58854536) NatTree.empty))) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf
  8455168) (NatTree.leaf 126225618)) (NatTree.node (NatTree.leaf 44436616) NatTree.empty)) (NatTree.node
  (NatTree.node (NatTree.leaf 25267200) (NatTree.leaf 192974034)) (NatTree.node (NatTree.leaf 75498718)
  NatTree.empty)))) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 6324224) (NatTree.leaf
  117672000)) (NatTree.node (NatTree.leaf 31886528) (NatTree.leaf 260145152))) (NatTree.node (NatTree.node
  (NatTree.leaf 21138568) (NatTree.leaf 167906514)) (NatTree.node (NatTree.leaf 65044480) NatTree.empty))
  ) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 12615680) (NatTree.leaf 134254808)) (NatTree.node
  (NatTree.leaf 52626432) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.leaf 27329536) (NatTree.leaf
  209749214)) (NatTree.node (NatTree.leaf 92275934) NatTree.empty))))) (NatTree.node (NatTree.node (NatTree.node
  (NatTree.node (NatTree.node (NatTree.leaf 4195550) (NatTree.leaf 117542024)) (NatTree.node (NatTree.leaf
  31623232) (NatTree.leaf 251858330))) (NatTree.node (NatTree.node (NatTree.leaf 16911570) (NatTree.leaf
  153291986)) (NatTree.node (NatTree.leaf 60915712) NatTree.empty))) (NatTree.node (NatTree.node (NatTree.node
  (NatTree.leaf 8523162) (NatTree.leaf 128024576)) (NatTree.node (NatTree.leaf 50433240) NatTree.empty))
  (NatTree.node (NatTree.node (NatTree.leaf 25300184) (NatTree.leaf 201428104)) (NatTree.node (NatTree.leaf
  75891934) NatTree.empty)))) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf
  6393024) (NatTree.leaf 125961438)) (NatTree.node (NatTree.leaf 42044608) NatTree.empty)) (NatTree.node
  (NatTree.node (NatTree.leaf 25201874) (NatTree.leaf 184683730)) (NatTree.node (NatTree.leaf 67208414)
  NatTree.empty))) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 14712832) (NatTree.leaf
  140512666)) (NatTree.node (NatTree.leaf 58786816) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.leaf
  29392896) (NatTree.leaf 226493662)) (NatTree.node (NatTree.leaf 92669150) NatTree.empty))))))) (NatTree.node
  (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 36050
  ) (NatTree.leaf 100863186)) (NatTree.node (NatTree.leaf 31457280) (NatTree.leaf 235048072))) (NatTree.node
  (NatTree.node (NatTree.leaf 14781632) (NatTree.leaf 142706752)) (NatTree.node (NatTree.leaf 58821824)
  NatTree.empty))) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 8424658) (NatTree.leaf
  126223582)) (NatTree.node (NatTree.leaf 42339538) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.leaf
  25265374) (NatTree.leaf 186844160)) (NatTree.node (NatTree.leaf 71402718) NatTree.empty)))) (NatTree.node
  (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 6291456) (NatTree.leaf 117669888)) (NatTree.node
  (NatTree.leaf 31853632) (NatTree.leaf 260080862))) (NatTree.node (NatTree.node (NatTree.leaf 21105800)
  (NatTree.leaf 159483968)) (NatTree.node (NatTree.leaf 63080512) NatTree.empty))) (NatTree.node (NatTree.node
  (NatTree.node (NatTree.leaf 10620096) (NatTree.leaf 134218974)) (NatTree.node (NatTree.leaf 50564312)
  NatTree.empty)) (NatTree.node (NatTree.node (NatTree.leaf 25562322) (NatTree.leaf 205653214)) (NatTree.node
  (NatTree.leaf 84020634) NatTree.empty))))) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node
  (NatTree.leaf 2231432) (NatTree.leaf 109448414)) (NatTree.node (NatTree.leaf 31590464) (NatTree.leaf
  251826392))) (NatTree.node (NatTree.node (NatTree.leaf 16911496) (NatTree.leaf 153226450)) (NatTree.node
  (NatTree.leaf 59378898) NatTree.empty))) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf
  8520926) (NatTree.leaf 127796446)) (NatTree.node (NatTree.leaf 50368728) NatTree.empty)) (NatTree.node
  (NatTree.node (NatTree.leaf 25300160) (NatTree.leaf 201360606)) (NatTree.node (NatTree.leaf 75631752)
  NatTree.empty)))) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 6391872) (NatTree.leaf
  125927424)) (NatTree.node (NatTree.leaf 41979090) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.leaf
  25169306) (NatTree.leaf 176261184)) (NatTree.node (NatTree.leaf 65408000) NatTree.empty))) (NatTree.node
  (NatTree.node (NatTree.node (NatTree.leaf 12782802) (NatTree.leaf 138579080)) (NatTree.node (NatTree.leaf
  58756306) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.leaf 27397312) (NatTree.leaf 218238362))
  (NatTree.node (NatTree.leaf 92409242) NatTree.empty)))))) (NatTree.node (NatTree.node (NatTree.node (NatTree.node
  (NatTree.node (NatTree.node (NatTree.leaf 2100634) (NatTree.leaf 109218952)) (NatTree.node (NatTree.leaf
  31556608) (NatTree.leaf 251759832))) (NatTree.node (NatTree.node (NatTree.leaf 16814296) (NatTree.leaf
  151032024)) (NatTree.node (NatTree.leaf 58887304) NatTree.empty))) (NatTree.node (NatTree.node (NatTree.node
  (NatTree.leaf 8489024) (NatTree.leaf 126225630)) (NatTree.node (NatTree.leaf 46237760) NatTree.empty))
  (NatTree.node (NatTree.node (NatTree.leaf 25267416) (NatTree.leaf 193036288)) (NatTree.node (NatTree.leaf
  75564254) NatTree.empty)))) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf
  6358016) (NatTree.leaf 119767040)) (NatTree.node (NatTree.leaf 33688786) (NatTree.leaf 260147264))) (NatTree.node
  (NatTree.node (NatTree.leaf 23234624) (NatTree.leaf 167939208)) (NatTree.node (NatTree.leaf 65110016)
  NatTree.empty))) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 12619992) (NatTree.leaf
  136318362)) (NatTree.node (NatTree.leaf 52659200) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.leaf
  27362304) (NatTree.leaf 209980826)) (NatTree.node (NatTree.leaf 92308702) NatTree.empty))))) (NatTree.node
  (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 4228318) (NatTree.leaf 117574866)
  ) (NatTree.node (NatTree.leaf 31657024) (NatTree.leaf 251888640))) (NatTree.node (NatTree.node (NatTree.leaf
  17042842) (NatTree.leaf 159387034)) (NatTree.node (NatTree.leaf 60918784) NatTree.empty))) (NatTree.node
  (NatTree.node (NatTree.node (NatTree.leaf 10522840) (NatTree.leaf 130122752)) (NatTree.node (NatTree.leaf
  50465928) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.leaf 25332872) (NatTree.leaf 201494744))
  (NatTree.node (NatTree.leaf 79791104) NatTree.empty)))) (NatTree.node (NatTree.node (NatTree.node (NatTree.node
  (NatTree.leaf 6393054) (NatTree.leaf 125963480)) (NatTree.node (NatTree.leaf 42108992) NatTree.empty))
  (NatTree.node (NatTree.node (NatTree.leaf 25232384) (NatTree.leaf 184716424)) (NatTree.node (NatTree.leaf
  69374168) NatTree.empty))) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 14778368) (NatTree.leaf
  142607582)) (NatTree.node (NatTree.leaf 58819584) NatTree.empty)) (NatTree.node (NatTree.node (NatTree.leaf
  29461640) (NatTree.leaf 226526430)) (NatTree.node (NatTree.leaf 96568320) NatTree.empty)))))))))

def canonHost8 (idx : Fin 410) : Nat :=
  canonCodes8.getD 0 idx.val

theorem canonCodes8_all_triFreeFull : checkAllTriFreeFull 410 canonCodes8 = true := by
  decide

theorem canonHost8_all_triFree (idx : Fin 410) :
    IsIrrefl 8 (hostAdj8 (canonHost8 idx)) ∧
    IsSymm 8 (hostAdj8 (canonHost8 idx)) ∧
    IsTriFree 8 (hostAdj8 (canonHost8 idx)) := by
  refine ⟨hostAdj8_irrefl _, hostAdj8_symm _, ?_⟩
  exact checkAllTriFreeFull_sound 410 canonCodes8 canonCodes8_all_triFreeFull idx.val idx.isLt

end Erdos128

end
