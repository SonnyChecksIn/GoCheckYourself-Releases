module

public import Erdos128.CensusCodes

@[expose] public section

namespace Erdos128

/-! # Canonical Census Extension Shard (`k = 7 -> 8`, `i in [0, 27)`) -/

def stepTree7a : StepTree :=
  (StepTree.node (StepTree.node (StepTree.node (StepTree.node (StepTree.node (StepTree.node (StepTree.node
  (StepTree.leaf (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.leaf 8414629888) (MaskTree.leaf 7628497413)) (MaskTree.node (MaskTree.leaf
  8333140485) (MaskTree.leaf 7664448531))) (MaskTree.node (MaskTree.node (MaskTree.leaf 8406540805) (MaskTree.leaf
  7752528915)) (MaskTree.node (MaskTree.leaf 8339731475) (MaskTree.leaf 7803160124)))) (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.leaf 8413880837) (MaskTree.leaf 7761703955)) (MaskTree.node (MaskTree.leaf
  8348906515) (MaskTree.leaf 7814170172))) (MaskTree.node (MaskTree.node (MaskTree.leaf 8407626771) (MaskTree.leaf
  7887570492)) (MaskTree.node (MaskTree.leaf 8357332540) (MaskTree.leaf 7954716803))))) (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.leaf 8414568965) (MaskTree.leaf 7762621459)) (MaskTree.node (MaskTree.leaf
  8349824019) (MaskTree.leaf 7815317052))) (MaskTree.node (MaskTree.node (MaskTree.leaf 8408544275) (MaskTree.leaf
  7888717372)) (MaskTree.node (MaskTree.leaf 8358479420) (MaskTree.leaf 7956093059)))) (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.leaf 8414049299) (MaskTree.leaf 7896057404)) (MaskTree.node (MaskTree.leaf
  8365819452) (MaskTree.leaf 7965268099))) (MaskTree.node (MaskTree.node (MaskTree.leaf 8409859644) (MaskTree.leaf
  8023988355)) (MaskTree.node (MaskTree.leaf 8376309891) (MaskTree.leaf 8107879124)))))) (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 8414626309) (MaskTree.leaf 7762707475)) (MaskTree.node
  (MaskTree.leaf 8349910035) (MaskTree.leaf 7815431740))) (MaskTree.node (MaskTree.node (MaskTree.leaf
  8408630291) (MaskTree.leaf 7888832060)) (MaskTree.node (MaskTree.leaf 8358594108) (MaskTree.leaf
  7956236419)))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 8414135315) (MaskTree.leaf
  7896172092)) (MaskTree.node (MaskTree.leaf 8365934140) (MaskTree.leaf 7965411459))) (MaskTree.node (MaskTree.node
  (MaskTree.leaf 8409974332) (MaskTree.leaf 8024131715)) (MaskTree.node (MaskTree.leaf 8376453251) (MaskTree.leaf
  8108051156))))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 8414594067)
  (MaskTree.leaf 7896860220)) (MaskTree.node (MaskTree.leaf 8366622268) (MaskTree.leaf 7966328963))) (MaskTree.node
  (MaskTree.node (MaskTree.leaf 8410662460) (MaskTree.leaf 8025049219)) (MaskTree.node (MaskTree.leaf
  8377370755) (MaskTree.leaf 8109198036)))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf
  8414332476) (MaskTree.leaf 8030554243)) (MaskTree.node (MaskTree.leaf 8382875779) (MaskTree.leaf
  8116538068))) (MaskTree.node (MaskTree.node (MaskTree.leaf 8412235907) (MaskTree.leaf 8160578260)) (MaskTree.node
  (MaskTree.leaf 8395459284) (MaskTree.leaf 8261242160))))))) (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 8414629893) (MaskTree.leaf 7762714643)) (MaskTree.node
  (MaskTree.leaf 8349917203) (MaskTree.leaf 7815442492))) (MaskTree.node (MaskTree.node (MaskTree.leaf
  8408637459) (MaskTree.leaf 7888842812)) (MaskTree.node (MaskTree.leaf 8358604860) (MaskTree.leaf
  7956250755)))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 8414142483) (MaskTree.leaf
  7896182844)) (MaskTree.node (MaskTree.leaf 8365944892) (MaskTree.leaf 7965425795))) (MaskTree.node (MaskTree.node
  (MaskTree.leaf 8409985084) (MaskTree.leaf 8024146051)) (MaskTree.node (MaskTree.leaf 8376467587) (MaskTree.leaf
  8108069076))))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 8414601235)
  (MaskTree.leaf 7896870972)) (MaskTree.node (MaskTree.leaf 8366633020) (MaskTree.leaf 7966343299))) (MaskTree.node
  (MaskTree.node (MaskTree.leaf 8410673212) (MaskTree.leaf 8025063555)) (MaskTree.node (MaskTree.leaf
  8377385091) (MaskTree.leaf 8109215956)))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf
  8414343228) (MaskTree.leaf 8030568579)) (MaskTree.node (MaskTree.leaf 8382890115) (MaskTree.leaf
  8116555988))) (MaskTree.node (MaskTree.node (MaskTree.leaf 8412250243) (MaskTree.leaf 8160596180)) (MaskTree.node
  (MaskTree.leaf 8395477204) (MaskTree.leaf 8261263664)))))) (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.leaf 8414629907) (MaskTree.leaf 7896928316)) (MaskTree.node (MaskTree.leaf
  8366690364) (MaskTree.leaf 7966429315))) (MaskTree.node (MaskTree.node (MaskTree.leaf 8410730556) (MaskTree.leaf
  8025149571)) (MaskTree.node (MaskTree.leaf 8377471107) (MaskTree.leaf 8109330644)))) (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.leaf 8414400572) (MaskTree.leaf 8030654595)) (MaskTree.node (MaskTree.leaf
  8382976131) (MaskTree.leaf 8116670676))) (MaskTree.node (MaskTree.node (MaskTree.leaf 8412336259) (MaskTree.leaf
  8160710868)) (MaskTree.node (MaskTree.leaf 8395591892) (MaskTree.leaf 8261407024))))) (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.leaf 8414629948) (MaskTree.leaf 8031113347)) (MaskTree.node (MaskTree.leaf
  8383434883) (MaskTree.leaf 8117358804))) (MaskTree.node (MaskTree.node (MaskTree.leaf 8412795011) (MaskTree.leaf
  8161398996)) (MaskTree.node (MaskTree.leaf 8396280020) (MaskTree.leaf 8262324528)))) (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.leaf 8414630019) (MaskTree.leaf 8165069012)) (MaskTree.node (MaskTree.leaf
  8399950036) (MaskTree.leaf 8267829552))) (MaskTree.node (MaskTree.node (MaskTree.leaf 8414630100) (MaskTree.leaf
  8297189680)) (MaskTree.node (MaskTree.leaf 8414630192) (MaskTree.leaf 8414630297)))))))))
  StepTree.empty) StepTree.empty) (StepTree.node (StepTree.node (StepTree.leaf (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 4273016861) (MaskTree.leaf
  3199307843)) (MaskTree.node (MaskTree.leaf 3081867331) (MaskTree.leaf 8117358765))) (MaskTree.node (MaskTree.node
  (MaskTree.leaf 3052507203) (MaskTree.leaf 8161398957)) (MaskTree.node (MaskTree.leaf 8396279981) (MaskTree.leaf
  1666674969)))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 3047002179) (MaskTree.leaf
  8165068973)) (MaskTree.node (MaskTree.leaf 8399949997) (MaskTree.leaf 1672179993))) (MaskTree.node (MaskTree.node
  (MaskTree.leaf 8414630061) (MaskTree.leaf 1701540121)) (MaskTree.node (MaskTree.leaf 1818980633) (MaskTree.leaf
  8414630279))))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 8414629930)
  (MaskTree.leaf 8031113319)) (MaskTree.node (MaskTree.leaf 8383434855) (MaskTree.leaf 1825173893))) (MaskTree.node
  (MaskTree.node (MaskTree.leaf 8412794983) (MaskTree.leaf 1854534021)) (MaskTree.node (MaskTree.leaf
  1971974533) (MaskTree.leaf 1666674970)))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf
  8414629991) (MaskTree.leaf 1850864005)) (MaskTree.node (MaskTree.leaf 1968304517) (MaskTree.leaf
  1672179994))) (MaskTree.node (MaskTree.node (MaskTree.leaf 1924264325) (MaskTree.leaf 1701540122)) (MaskTree.node
  (MaskTree.leaf 1818980634) (MaskTree.leaf 879424360)))))) (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.leaf 6382354964) MaskTree.empty) MaskTree.empty) MaskTree.empty
  ) MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 6248170205
  ) MaskTree.empty) MaskTree.empty) MaskTree.empty) MaskTree.empty))) (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 6382358548) MaskTree.empty) MaskTree.empty)
  MaskTree.empty) MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf
  6248173789) MaskTree.empty) MaskTree.empty) MaskTree.empty) MaskTree.empty)) (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 8414629918) MaskTree.empty) MaskTree.empty)
  MaskTree.empty) MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf
  8414629956) MaskTree.empty) MaskTree.empty) MaskTree.empty) MaskTree.empty))))) StepTree.empty)
  StepTree.empty)) (StepTree.node (StepTree.node (StepTree.node (StepTree.leaf (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 7475105805) (MaskTree.leaf
  7475106105)) (MaskTree.node (MaskTree.leaf 7240221497) (MaskTree.leaf 8414630252))) (MaskTree.node (MaskTree.node
  (MaskTree.leaf 8410730534) (MaskTree.leaf 8293286631)) (MaskTree.node (MaskTree.leaf 8410730727) (MaskTree.leaf
  1570337125)))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 8414400550) (MaskTree.leaf
  8296956647)) (MaskTree.node (MaskTree.leaf 8414400743) (MaskTree.leaf 1574007141))) (MaskTree.node (MaskTree.node
  (MaskTree.leaf 8412336224) (MaskTree.leaf 1718259581)) (MaskTree.node (MaskTree.leaf 1953165693) (MaskTree.leaf
  8412336512))))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 8414629926)
  (MaskTree.leaf 8297186023)) (MaskTree.node (MaskTree.leaf 8414630119) (MaskTree.leaf 1573548389))) (MaskTree.node
  (MaskTree.node (MaskTree.leaf 8412794976) (MaskTree.leaf 1718947709)) (MaskTree.node (MaskTree.leaf
  1953853821) (MaskTree.leaf 8412795264)))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf
  8414629984) (MaskTree.leaf 1722617725)) (MaskTree.node (MaskTree.leaf 1957523837) (MaskTree.leaf
  8414630272))) (MaskTree.node (MaskTree.node (MaskTree.leaf 1972203876) (MaskTree.leaf 8297186074)) (MaskTree.node
  (MaskTree.leaf 8414630170) (MaskTree.leaf 8414630292)))))) (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.leaf 7240221199) MaskTree.empty) (MaskTree.node (MaskTree.leaf
  6300697313) MaskTree.empty)) MaskTree.empty) MaskTree.empty) MaskTree.empty)) (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 7475105807) (MaskTree.leaf
  6418141409)) MaskTree.empty) MaskTree.empty) MaskTree.empty) MaskTree.empty) (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 8414629912) MaskTree.empty) MaskTree.empty)
  MaskTree.empty) MaskTree.empty) MaskTree.empty)))) StepTree.empty) StepTree.empty) (StepTree.node (StepTree.node
  (StepTree.leaf (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.leaf 7475105825) (MaskTree.leaf 7475106112)) (MaskTree.node (MaskTree.leaf
  8381599822) (MaskTree.leaf 8381600074))) (MaskTree.node (MaskTree.node (MaskTree.leaf 8414630040) (MaskTree.leaf
  8414630230)) (MaskTree.node (MaskTree.leaf 8381599920) (MaskTree.leaf 8381600094)))) (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.leaf 8414629966) (MaskTree.leaf 8414630218)) (MaskTree.node (MaskTree.leaf
  8414630131) (MaskTree.leaf 8414630267))) (MaskTree.node (MaskTree.node (MaskTree.leaf 8414630064) (MaskTree.leaf
  8414630238)) (MaskTree.node (MaskTree.leaf 8414630161) (MaskTree.leaf 8414630282))))) (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.leaf 8414629933) MaskTree.empty) (MaskTree.node (MaskTree.leaf
  8381599854) MaskTree.empty)) MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf
  8414629998) MaskTree.empty) (MaskTree.node (MaskTree.leaf 8414630139) MaskTree.empty)) MaskTree.empty))
  ) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 4126216249)
  (MaskTree.leaf 8414630202)) MaskTree.empty) MaskTree.empty) MaskTree.empty) (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.leaf 5880975173) MaskTree.empty) MaskTree.empty) MaskTree.empty
  ) MaskTree.empty))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.leaf 4671898239) (MaskTree.leaf 3044249931)) MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.leaf
  5189370692) (MaskTree.leaf 8414630233)) MaskTree.empty)) MaskTree.empty) MaskTree.empty) (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 5161845617) (MaskTree.leaf
  3031401331)) MaskTree.empty) MaskTree.empty) MaskTree.empty) MaskTree.empty)))) StepTree.empty)
  StepTree.empty))) (StepTree.node (StepTree.node (StepTree.node (StepTree.node (StepTree.leaf (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf
  7475105798) (MaskTree.leaf 7475106102)) (MaskTree.node (MaskTree.leaf 7240225078) (MaskTree.leaf
  8414630251))) (MaskTree.node (MaskTree.node (MaskTree.leaf 8410730530) (MaskTree.leaf 8293290214)) (MaskTree.node
  (MaskTree.leaf 8410730726) (MaskTree.leaf 8410730869)))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf
  8414400546) (MaskTree.leaf 8296960230)) (MaskTree.node (MaskTree.leaf 8414400742) (MaskTree.leaf
  8414400885))) (MaskTree.node (MaskTree.node (MaskTree.leaf 8412336220) (MaskTree.leaf 8294895863)) (MaskTree.node
  (MaskTree.leaf 8412336375) (MaskTree.leaf 8412336511))))) (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.leaf 8414629922) (MaskTree.leaf 8297189606)) (MaskTree.node (MaskTree.leaf
  8414630118) (MaskTree.leaf 8414630261))) (MaskTree.node (MaskTree.node (MaskTree.leaf 8412794972) (MaskTree.leaf
  8295354615)) (MaskTree.node (MaskTree.leaf 8412795127) (MaskTree.leaf 8412795263)))) (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.leaf 8414629980) (MaskTree.leaf 8297189623)) (MaskTree.node (MaskTree.leaf
  8414630135) (MaskTree.leaf 8414630271))) (MaskTree.node (MaskTree.node (MaskTree.leaf 8414630074) (MaskTree.leaf
  781000594)) (MaskTree.node (MaskTree.leaf 898441106) (MaskTree.leaf 8414630291)))))) (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 8414629903) (MaskTree.leaf 8297189601)) (MaskTree.node
  (MaskTree.leaf 8414630113) (MaskTree.leaf 8414630258))) MaskTree.empty) MaskTree.empty) MaskTree.empty)
  ) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf
  8414629896) MaskTree.empty) MaskTree.empty) MaskTree.empty) MaskTree.empty) MaskTree.empty) (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 8414629910) MaskTree.empty)
  MaskTree.empty) MaskTree.empty) MaskTree.empty) MaskTree.empty)))) StepTree.empty) StepTree.empty) (StepTree.node
  (StepTree.node (StepTree.leaf (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.leaf 4273016871) (MaskTree.leaf 4273016932)) (MaskTree.node (MaskTree.leaf
  4155576406) (MaskTree.leaf 7877890283))) (MaskTree.node (MaskTree.node (MaskTree.leaf 8412791371) (MaskTree.leaf
  7876051562)) (MaskTree.node (MaskTree.leaf 4970069301) (MaskTree.leaf 7876051706)))) (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.leaf 8414629963) (MaskTree.leaf 7877890154)) (MaskTree.node (MaskTree.leaf
  4981090101) (MaskTree.leaf 7877890298))) (MaskTree.node (MaskTree.node (MaskTree.leaf 8414630063) (MaskTree.leaf
  7877890245)) (MaskTree.node (MaskTree.leaf 3907348807) (MaskTree.leaf 7877890334))))) (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.leaf 3602092132) MaskTree.empty) (MaskTree.node (MaskTree.leaf
  8414630123) MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.leaf 8412791402) MaskTree.empty) (MaskTree.node
  (MaskTree.leaf 8412791546) MaskTree.empty))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf
  8414629994) MaskTree.empty) (MaskTree.node (MaskTree.leaf 8414630138) MaskTree.empty)) (MaskTree.node (MaskTree.node
  (MaskTree.leaf 8414630085) MaskTree.empty) (MaskTree.node (MaskTree.leaf 8414630174) MaskTree.empty))))
  ) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 8412791307)
  (MaskTree.leaf 7876051506)) MaskTree.empty) MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.leaf 8414629971) (MaskTree.leaf 7877890176)) MaskTree.empty) MaskTree.empty)) (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 8412791346) MaskTree.empty) MaskTree.empty)
  MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 8414630016) MaskTree.empty)
  MaskTree.empty) MaskTree.empty)))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.leaf 8414629899) (MaskTree.leaf 7877890098)) MaskTree.empty) (MaskTree.node (MaskTree.node
  (MaskTree.leaf 8412791379) (MaskTree.leaf 7876051584)) MaskTree.empty)) MaskTree.empty) (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 8414629938) MaskTree.empty) MaskTree.empty)
  (MaskTree.node (MaskTree.node (MaskTree.leaf 8412791424) MaskTree.empty) MaskTree.empty))
  MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf
  5032710161) (MaskTree.leaf 6418141417)) MaskTree.empty) MaskTree.empty) MaskTree.empty) (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 5747216617) MaskTree.empty) MaskTree.empty)
  MaskTree.empty) MaskTree.empty))))) StepTree.empty) StepTree.empty)) (StepTree.node (StepTree.node (StepTree.node
  (StepTree.leaf (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.leaf 5346496535) (MaskTree.leaf 3199307838)) (MaskTree.node (MaskTree.leaf
  3081867320) (MaskTree.leaf 8399946580))) (MaskTree.node (MaskTree.node (MaskTree.leaf 3052503608) (MaskTree.leaf
  8414630228)) (MaskTree.node (MaskTree.leaf 8414630145) (MaskTree.leaf 8414630273)))) (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.leaf 8414400551) (MaskTree.leaf 8414400835)) (MaskTree.node (MaskTree.leaf
  8399717020) (MaskTree.leaf 8399717211))) (MaskTree.node (MaskTree.node (MaskTree.leaf 8414400668) (MaskTree.leaf
  8414400859)) (MaskTree.node (MaskTree.leaf 8414400773) (MaskTree.leaf 8414400902))))) (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.leaf 8414629927) (MaskTree.leaf 8414630211)) (MaskTree.node (MaskTree.leaf
  8399946396) (MaskTree.leaf 8399946587))) (MaskTree.node (MaskTree.node (MaskTree.leaf 8414630044) (MaskTree.leaf
  8414630235)) (MaskTree.node (MaskTree.leaf 8414630149) (MaskTree.leaf 8414630278)))) (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.leaf 8414629988) (MaskTree.leaf 8414630227)) (MaskTree.node (MaskTree.leaf
  8399946432) (MaskTree.leaf 8399946601))) (MaskTree.node (MaskTree.node (MaskTree.leaf 8414630080) (MaskTree.leaf
  8414630249)) (MaskTree.node (MaskTree.leaf 8414630172) (MaskTree.leaf 8414630295)))))) (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 3258350710) MaskTree.empty) MaskTree.empty)
  (MaskTree.node (MaskTree.node (MaskTree.leaf 5537660143) MaskTree.empty) MaskTree.empty)) (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.leaf 8399716913) MaskTree.empty) MaskTree.empty) (MaskTree.node
  (MaskTree.node (MaskTree.leaf 8414400679) MaskTree.empty) MaskTree.empty))) (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.leaf 8399946289) MaskTree.empty) MaskTree.empty) (MaskTree.node
  (MaskTree.node (MaskTree.leaf 8414630055) MaskTree.empty) MaskTree.empty)) (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.leaf 8399946360) MaskTree.empty) MaskTree.empty) (MaskTree.node (MaskTree.node
  (MaskTree.leaf 8414630098) MaskTree.empty) MaskTree.empty))))) (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 3243667062) MaskTree.empty) (MaskTree.node
  (MaskTree.leaf 5508296431) MaskTree.empty)) MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.leaf 8414400561) MaskTree.empty) (MaskTree.node (MaskTree.leaf 8399717031) MaskTree.empty))
  MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 8414629937)
  MaskTree.empty) (MaskTree.node (MaskTree.leaf 8399946407) MaskTree.empty)) MaskTree.empty) (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.leaf 8414630008) MaskTree.empty) (MaskTree.node (MaskTree.leaf
  8399946450) MaskTree.empty)) MaskTree.empty))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.leaf 8414629915) MaskTree.empty) MaskTree.empty) MaskTree.empty) (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.leaf 8414400577) MaskTree.empty) MaskTree.empty) MaskTree.empty
  )) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 8414629953)
  MaskTree.empty) MaskTree.empty) MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf
  8414630024) MaskTree.empty) MaskTree.empty) MaskTree.empty)))))) StepTree.empty) StepTree.empty)
  StepTree.empty))) (StepTree.node (StepTree.node (StepTree.node (StepTree.node (StepTree.node (StepTree.leaf
  (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.leaf 8414629890) (MaskTree.leaf 8414630196)) (MaskTree.node (MaskTree.leaf 8381599813) (MaskTree.leaf
  8381600070))) (MaskTree.node (MaskTree.node (MaskTree.leaf 8410497569) (MaskTree.leaf 8410497856)) (MaskTree.node
  (MaskTree.leaf 8377467483) (MaskTree.leaf 8377467727)))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf
  8414629957) (MaskTree.leaf 8414630214)) (MaskTree.node (MaskTree.leaf 8414630128) (MaskTree.leaf
  8414630264))) (MaskTree.node (MaskTree.node (MaskTree.leaf 8410497627) (MaskTree.leaf 8410497871)) (MaskTree.node
  (MaskTree.leaf 8410497782) (MaskTree.leaf 8410497918))))) (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.leaf 8414629921) (MaskTree.leaf 8414630208)) (MaskTree.node (MaskTree.leaf
  8381599835) (MaskTree.leaf 8381600079))) MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf
  8414629979) (MaskTree.leaf 8414630223)) (MaskTree.node (MaskTree.leaf 8414630134) (MaskTree.leaf
  8414630270))) MaskTree.empty))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.leaf 8410497543) (MaskTree.leaf 8410497847)) MaskTree.empty) MaskTree.empty) MaskTree.empty)
  (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 8414629940) (MaskTree.leaf
  8414630212)) MaskTree.empty) MaskTree.empty) MaskTree.empty))) (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 8414629895) (MaskTree.leaf 8414630199))
  MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.leaf 8410497588) (MaskTree.leaf 8410497860))
  MaskTree.empty)) MaskTree.empty) MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.leaf 5165977824) (MaskTree.leaf 8414630205)) MaskTree.empty) MaskTree.empty)
  MaskTree.empty) MaskTree.empty)))) StepTree.empty) StepTree.empty) (StepTree.node (StepTree.node (StepTree.leaf
  (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.leaf 7475105824) (MaskTree.leaf 7475106111)) (MaskTree.node (MaskTree.leaf 8414630110) (MaskTree.leaf
  8414630254))) (MaskTree.node (MaskTree.node (MaskTree.leaf 8412794953) (MaskTree.leaf 8412795208)) (MaskTree.node
  (MaskTree.leaf 8412795122) (MaskTree.leaf 8412795258)))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf
  8414629961) (MaskTree.leaf 8414630216)) (MaskTree.node (MaskTree.leaf 8414630130) (MaskTree.leaf
  8414630266))) (MaskTree.node (MaskTree.node (MaskTree.leaf 8414630062) (MaskTree.leaf 1722617726)) (MaskTree.node
  (MaskTree.leaf 8414630158) (MaskTree.leaf 8414630280))))) (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.leaf 8414629931) MaskTree.empty) (MaskTree.node (MaskTree.leaf 8414630122)
  MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.leaf 8412794985) MaskTree.empty) (MaskTree.node
  (MaskTree.leaf 8412795129) MaskTree.empty))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf
  8414629993) MaskTree.empty) (MaskTree.node (MaskTree.leaf 8414630137) MaskTree.empty)) (MaskTree.node (MaskTree.node
  (MaskTree.leaf 8414630084) MaskTree.empty) (MaskTree.node (MaskTree.leaf 8414630173) MaskTree.empty))))
  ) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 7475105830)
  (MaskTree.leaf 6418137831)) (MaskTree.node (MaskTree.leaf 5145334077) (MaskTree.leaf 8414630259)))
  MaskTree.empty) MaskTree.empty) MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.leaf 7475105826) (MaskTree.leaf 6418141414)) MaskTree.empty)
  MaskTree.empty) MaskTree.empty) MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.leaf 5191209276) (MaskTree.leaf 4258336867)) MaskTree.empty) MaskTree.empty)
  MaskTree.empty) MaskTree.empty)))) StepTree.empty) StepTree.empty)) (StepTree.node (StepTree.node (StepTree.node
  (StepTree.leaf (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.leaf 6418141205) (MaskTree.leaf 3199307837)) (MaskTree.node (MaskTree.leaf
  5512195607) (MaskTree.leaf 2125570111))) (MaskTree.node (MaskTree.node (MaskTree.leaf 7469113392) (MaskTree.leaf
  2110890046)) (MaskTree.node (MaskTree.leaf 1051828792) (MaskTree.leaf 1051828800)))) (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.leaf 7474618416) (MaskTree.leaf 2107220030)) (MaskTree.node (MaskTree.leaf
  1049993784) (MaskTree.leaf 1049993792))) (MaskTree.node (MaskTree.node (MaskTree.leaf 8412336226) (MaskTree.leaf
  7539940471)) (MaskTree.node (MaskTree.leaf 7539940478) (MaskTree.leaf 7539940487))))) (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.leaf 7475077168) (MaskTree.leaf 2106531902)) (MaskTree.node (MaskTree.leaf
  1049535032) (MaskTree.leaf 1049535040))) (MaskTree.node (MaskTree.node (MaskTree.leaf 8412794978) (MaskTree.leaf
  7540399223)) (MaskTree.node (MaskTree.leaf 7540399230) (MaskTree.leaf 7540399239)))) (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.leaf 8414629986) (MaskTree.leaf 7542234231)) (MaskTree.node (MaskTree.leaf
  7542234238) (MaskTree.leaf 7542234247))) (MaskTree.node (MaskTree.node (MaskTree.leaf 8414630079) (MaskTree.leaf
  7542234318)) (MaskTree.node (MaskTree.leaf 7542234321) (MaskTree.leaf 7542234328)))))) (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 7475105815) MaskTree.empty) (MaskTree.node
  (MaskTree.leaf 8414630114) MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.leaf 8410730552)
  MaskTree.empty) (MaskTree.node (MaskTree.leaf 8410730735) MaskTree.empty))) (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.leaf 8414400568) MaskTree.empty) (MaskTree.node (MaskTree.leaf 8414400751)
  MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.leaf 8412336254) MaskTree.empty) (MaskTree.node
  (MaskTree.leaf 8412336383) MaskTree.empty)))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.leaf 8414629944) MaskTree.empty) (MaskTree.node (MaskTree.leaf 8414630127) MaskTree.empty)) (MaskTree.node
  (MaskTree.node (MaskTree.leaf 8412795006) MaskTree.empty) (MaskTree.node (MaskTree.leaf 8412795135)
  MaskTree.empty))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 8414630014)
  MaskTree.empty) (MaskTree.node (MaskTree.leaf 8414630143) MaskTree.empty)) (MaskTree.node (MaskTree.node
  (MaskTree.leaf 8414630097) MaskTree.empty) (MaskTree.node (MaskTree.leaf 8414630191) MaskTree.empty))))
  )) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf
  2175921725) MaskTree.empty) MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.leaf 1121050174)
  MaskTree.empty) MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 1117380158
  ) MaskTree.empty) MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.leaf 8412336247)
  MaskTree.empty) MaskTree.empty))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf
  1116692030) MaskTree.empty) MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.leaf 8412794999)
  MaskTree.empty) MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 8414630007
  ) MaskTree.empty) MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.leaf 8414630094)
  MaskTree.empty) MaskTree.empty)))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.leaf 1118957119) MaskTree.empty) MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.leaf
  8410730560) MaskTree.empty) MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf
  8414400576) MaskTree.empty) MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.leaf 8412336263)
  MaskTree.empty) MaskTree.empty))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf
  8414629952) MaskTree.empty) MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.leaf 8412795015)
  MaskTree.empty) MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 8414630023
  ) MaskTree.empty) MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.leaf 8414630104)
  MaskTree.empty) MaskTree.empty))))))) StepTree.empty) StepTree.empty) (StepTree.node (StepTree.node (StepTree.leaf
  (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.leaf 4273016881) (MaskTree.leaf 4273016952)) (MaskTree.node (MaskTree.leaf 4155576407) (MaskTree.leaf
  5517453463))) (MaskTree.node (MaskTree.node (MaskTree.leaf 4463718017) (MaskTree.leaf 8414630231)) (MaskTree.node
  (MaskTree.leaf 5640244859) (MaskTree.leaf 8414630275)))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf
  3485608683) (MaskTree.leaf 4423362142)) (MaskTree.node (MaskTree.leaf 3485608698) (MaskTree.leaf
  4423362236))) (MaskTree.node (MaskTree.node (MaskTree.leaf 347020997) (MaskTree.leaf 8414630239)) (MaskTree.node
  (MaskTree.leaf 328900433) (MaskTree.leaf 330527474))))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.leaf 7475105842) MaskTree.empty) (MaskTree.node (MaskTree.leaf 4023394944) MaskTree.empty)) (MaskTree.node
  (MaskTree.node (MaskTree.leaf 8414630048) MaskTree.empty) (MaskTree.node (MaskTree.leaf 8414630151)
  MaskTree.empty))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 8414629999)
  MaskTree.empty) (MaskTree.node (MaskTree.leaf 1406562630) MaskTree.empty)) (MaskTree.node (MaskTree.node
  (MaskTree.leaf 8414630087) MaskTree.empty) (MaskTree.node (MaskTree.leaf 8414630176) MaskTree.empty))))
  ) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 8414629906)
  (MaskTree.leaf 8414630203)) MaskTree.empty) MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.leaf 8414629973) (MaskTree.leaf 483893838)) MaskTree.empty) MaskTree.empty)) (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.leaf 8414629946) MaskTree.empty) MaskTree.empty) MaskTree.empty
  ) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 8414630018) MaskTree.empty)
  MaskTree.empty) MaskTree.empty)))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.leaf 8414629900) MaskTree.empty) MaskTree.empty) (MaskTree.node (MaskTree.node
  (MaskTree.leaf 4463718099) MaskTree.empty) MaskTree.empty)) MaskTree.empty) (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.leaf 4827160623) MaskTree.empty) MaskTree.empty) (MaskTree.node
  (MaskTree.node (MaskTree.leaf 8414630052) MaskTree.empty) MaskTree.empty)) MaskTree.empty)) (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 5712351267) MaskTree.empty)
  MaskTree.empty) MaskTree.empty) MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.leaf 4655386779) MaskTree.empty) MaskTree.empty) MaskTree.empty) MaskTree.empty)))))
  StepTree.empty) StepTree.empty))) (StepTree.node (StepTree.node (StepTree.node (StepTree.node (StepTree.leaf
  (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.leaf 8414629892) (MaskTree.leaf 8414630197)) (MaskTree.node (MaskTree.leaf 8364396580) (MaskTree.leaf
  8364396866))) (MaskTree.node (MaskTree.node (MaskTree.leaf 8412794951) (MaskTree.leaf 8412795207)) (MaskTree.node
  (MaskTree.leaf 8362561630) (MaskTree.leaf 8362561873)))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf
  8414629959) (MaskTree.leaf 8414630215)) (MaskTree.node (MaskTree.leaf 8364396638) (MaskTree.leaf
  8364396881))) (MaskTree.node (MaskTree.node (MaskTree.leaf 8414630059) (MaskTree.leaf 8414630236)) (MaskTree.node
  (MaskTree.leaf 8364396732) (MaskTree.leaf 8364396902))))) (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.leaf 8414629924) (MaskTree.leaf 8414630210)) MaskTree.empty) (MaskTree.node (MaskTree.node
  (MaskTree.leaf 8412794974) (MaskTree.leaf 8412795217)) MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.leaf 8414629982) (MaskTree.leaf 8414630225)) MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.leaf
  8414630076) (MaskTree.leaf 8414630246)) MaskTree.empty)))) (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.leaf 8414629905) (MaskTree.leaf 4692316468)) (MaskTree.node (MaskTree.leaf
  8364396599) (MaskTree.leaf 2813264704))) MaskTree.empty) MaskTree.empty) (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.leaf 8414629943) (MaskTree.leaf 2796520256)) MaskTree.empty)
  MaskTree.empty) MaskTree.empty))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.leaf 8414629898) MaskTree.empty) (MaskTree.node (MaskTree.leaf 8364396591)
  MaskTree.empty)) MaskTree.empty) MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.leaf 8414629935) MaskTree.empty) MaskTree.empty) MaskTree.empty) MaskTree.empty)) (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 5090513203) MaskTree.empty)
  (MaskTree.node (MaskTree.leaf 2945388863) MaskTree.empty)) MaskTree.empty) MaskTree.empty) (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 2928644415) MaskTree.empty) MaskTree.empty)
  MaskTree.empty) MaskTree.empty))))) StepTree.empty) StepTree.empty) (StepTree.node (StepTree.node (StepTree.leaf
  (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.leaf 3199307848) (MaskTree.leaf 5712347703)) (MaskTree.node (MaskTree.leaf 8399949975) (MaskTree.leaf
  8399950165))) (MaskTree.node (MaskTree.node (MaskTree.leaf 8414630039) (MaskTree.leaf 8414630229)) (MaskTree.node
  (MaskTree.leaf 1819872956) (MaskTree.leaf 1702457720)))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf
  8414629965) (MaskTree.leaf 8414630217)) (MaskTree.node (MaskTree.leaf 1808863057) (MaskTree.leaf
  8399950173))) (MaskTree.node (MaskTree.node (MaskTree.leaf 1852903249) (MaskTree.leaf 8414630237)) (MaskTree.node
  (MaskTree.leaf 8414630159) (MaskTree.leaf 8414630281))))) (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.leaf 8414629932) MaskTree.empty) (MaskTree.node (MaskTree.leaf 8399949982)
  MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.leaf 8414630046) MaskTree.empty) (MaskTree.node
  (MaskTree.leaf 8414630150) MaskTree.empty))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf
  8414629996) MaskTree.empty) (MaskTree.node (MaskTree.leaf 8399950022) MaskTree.empty)) (MaskTree.node (MaskTree.node
  (MaskTree.leaf 8414630086) MaskTree.empty) (MaskTree.node (MaskTree.leaf 880112398) MaskTree.empty)))))
  (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 7474872902) (MaskTree.leaf
  3180954205)) MaskTree.empty) MaskTree.empty) MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.leaf 8414629945) MaskTree.empty) MaskTree.empty) MaskTree.empty)
  MaskTree.empty))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.leaf 7475105827) (MaskTree.leaf 7475106113)) MaskTree.empty) MaskTree.empty) (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.leaf 3044249911) (MaskTree.leaf 8414630219)) MaskTree.empty) MaskTree.empty))
  MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf
  5156340537) (MaskTree.leaf 3162149095)) MaskTree.empty) MaskTree.empty) MaskTree.empty) MaskTree.empty)
  ))) StepTree.empty) StepTree.empty)) (StepTree.node (StepTree.node (StepTree.node (StepTree.leaf (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf
  4273016859) (MaskTree.leaf 3199307841)) (MaskTree.node (MaskTree.leaf 3081867329) (MaskTree.leaf
  8414630253))) (MaskTree.node (MaskTree.node (MaskTree.leaf 8412791368) (MaskTree.leaf 8295351025)) (MaskTree.node
  (MaskTree.leaf 8412791537) (MaskTree.leaf 8412791673)))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf
  8414629960) (MaskTree.leaf 8297189617)) (MaskTree.node (MaskTree.leaf 8414630129) (MaskTree.leaf
  8414630265))) (MaskTree.node (MaskTree.node (MaskTree.leaf 8414630060) (MaskTree.leaf 8297189645)) (MaskTree.node
  (MaskTree.leaf 8414630157) (MaskTree.leaf 447967989))))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.leaf 5972234257) (MaskTree.leaf 8297189609)) (MaskTree.node (MaskTree.leaf 8414630121) (MaskTree.leaf
  8414630262))) (MaskTree.node (MaskTree.node (MaskTree.leaf 2751107127) (MaskTree.leaf 8295351032)) (MaskTree.node
  (MaskTree.leaf 8412791544) (MaskTree.leaf 446340942)))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf
  2749268535) (MaskTree.leaf 8297189624)) (MaskTree.node (MaskTree.leaf 8414630136) (MaskTree.leaf
  450032462))) (MaskTree.node (MaskTree.node (MaskTree.leaf 8414630082) (MaskTree.leaf 592933563)) (MaskTree.node
  (MaskTree.leaf 475493051) (MaskTree.leaf 447967991)))))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.leaf 7185859075) MaskTree.empty) MaskTree.empty) MaskTree.empty) (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.leaf 2884829703) MaskTree.empty) MaskTree.empty) MaskTree.empty
  )) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 2899280419)
  MaskTree.empty) MaskTree.empty) MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf
  8414630015) MaskTree.empty) MaskTree.empty) MaskTree.empty)))) (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 7187697667) MaskTree.empty) MaskTree.empty)
  (MaskTree.node (MaskTree.node (MaskTree.leaf 2879328263) MaskTree.empty) MaskTree.empty))
  MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 2893778979)
  MaskTree.empty) MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.leaf 8412791423) MaskTree.empty
  ) MaskTree.empty)) MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.leaf 4747366413) MaskTree.empty) MaskTree.empty) MaskTree.empty) MaskTree.empty) (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 2748813350) MaskTree.empty) MaskTree.empty)
  MaskTree.empty) MaskTree.empty))))) StepTree.empty) StepTree.empty) StepTree.empty)))) (StepTree.node (StepTree.node
  (StepTree.node (StepTree.node (StepTree.node (StepTree.node (StepTree.leaf (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 8414629889) (MaskTree.leaf
  8414630195)) (MaskTree.node (MaskTree.leaf 8414630108) (MaskTree.leaf 8414630250))) (MaskTree.node (MaskTree.node
  (MaskTree.leaf 8410730528) (MaskTree.leaf 8410730815)) (MaskTree.node (MaskTree.leaf 8410730725) (MaskTree.leaf
  8410730868)))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 8414400544) (MaskTree.leaf
  8414400831)) (MaskTree.node (MaskTree.leaf 8414400741) (MaskTree.leaf 8414400884))) (MaskTree.node (MaskTree.node
  (MaskTree.leaf 8412336218) (MaskTree.leaf 8412336462)) (MaskTree.node (MaskTree.leaf 8412336373) (MaskTree.leaf
  8412336509))))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 8414629920)
  (MaskTree.leaf 8414630207)) (MaskTree.node (MaskTree.leaf 8414630117) (MaskTree.leaf 8414630260))) (MaskTree.node
  (MaskTree.node (MaskTree.leaf 8412794970) (MaskTree.leaf 8412795214)) (MaskTree.node (MaskTree.leaf
  8412795125) (MaskTree.leaf 8412795261)))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf
  8414629978) (MaskTree.leaf 8414630222)) (MaskTree.node (MaskTree.leaf 8414630133) (MaskTree.leaf
  8414630269))) (MaskTree.node (MaskTree.node (MaskTree.leaf 8414630073) (MaskTree.leaf 8414630244)) (MaskTree.node
  (MaskTree.leaf 8414630169) (MaskTree.leaf 8414630290)))))) (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.leaf 8414629901) (MaskTree.leaf 8414630201)) (MaskTree.node (MaskTree.leaf
  8414630112) (MaskTree.leaf 8414630257))) MaskTree.empty) MaskTree.empty) MaskTree.empty)) (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 8414629894) (MaskTree.leaf
  8414630198)) MaskTree.empty) MaskTree.empty) MaskTree.empty) MaskTree.empty) (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 8414629908) (MaskTree.leaf 8414630204))
  MaskTree.empty) MaskTree.empty) MaskTree.empty) MaskTree.empty)))) StepTree.empty) StepTree.empty) (StepTree.node
  (StepTree.node (StepTree.leaf (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.leaf 3199307806) (MaskTree.leaf 3199307844)) (MaskTree.node (MaskTree.leaf
  3081867332) (MaskTree.leaf 7966429288))) (MaskTree.node (MaskTree.node (MaskTree.leaf 3052507204) (MaskTree.leaf
  8025149544)) (MaskTree.node (MaskTree.leaf 8377471080) (MaskTree.leaf 1666904467)))) (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.leaf 3047002180) (MaskTree.leaf 8030654568)) (MaskTree.node (MaskTree.leaf
  8382976104) (MaskTree.leaf 1674244499))) (MaskTree.node (MaskTree.node (MaskTree.leaf 8412336232) (MaskTree.leaf
  1718284691)) (MaskTree.node (MaskTree.leaf 1953165715) (MaskTree.leaf 1953165718))))) (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.leaf 3046084676) (MaskTree.leaf 8031113320)) (MaskTree.node (MaskTree.leaf
  8383434856) (MaskTree.leaf 1674932627))) (MaskTree.node (MaskTree.node (MaskTree.leaf 8412794984) (MaskTree.leaf
  1718972819)) (MaskTree.node (MaskTree.leaf 1953853843) (MaskTree.leaf 1953853846)))) (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.leaf 8414629992) (MaskTree.leaf 1722642835)) (MaskTree.node (MaskTree.leaf
  1957523859) (MaskTree.leaf 1957523862))) (MaskTree.node (MaskTree.node (MaskTree.leaf 1972203923) (MaskTree.leaf
  1972203926)) (MaskTree.node (MaskTree.leaf 1854763414) (MaskTree.leaf 8414630296)))))) (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 6418137626) MaskTree.empty) MaskTree.empty)
  MaskTree.empty) MaskTree.empty) MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.leaf 6418141210) MaskTree.empty) MaskTree.empty) MaskTree.empty
  ) MaskTree.empty) MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.leaf 8414629919) MaskTree.empty) MaskTree.empty) MaskTree.empty) MaskTree.empty)
  MaskTree.empty)))) StepTree.empty) StepTree.empty)) (StepTree.node (StepTree.node (StepTree.node (StepTree.leaf
  (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.leaf 7475105811) (MaskTree.leaf 3199307836)) (MaskTree.node (MaskTree.leaf 7393616437) (MaskTree.leaf
  1051828797))) (MaskTree.node (MaskTree.node (MaskTree.leaf 7467016757) (MaskTree.leaf 1037148733)) (MaskTree.node
  (MaskTree.leaf 8377471073) (MaskTree.leaf 8377471314)))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf
  7474356789) (MaskTree.leaf 1033478717)) (MaskTree.node (MaskTree.leaf 8382976097) (MaskTree.leaf
  8382976338))) (MaskTree.node (MaskTree.node (MaskTree.leaf 8412336225) (MaskTree.leaf 8412336466)) (MaskTree.node
  (MaskTree.leaf 8395591870) (MaskTree.leaf 8395592039))))) (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.leaf 7475044917) (MaskTree.leaf 1032790589)) (MaskTree.node (MaskTree.leaf
  8383434849) (MaskTree.leaf 8383435090))) (MaskTree.node (MaskTree.node (MaskTree.leaf 8412794977) (MaskTree.leaf
  8412795218)) (MaskTree.node (MaskTree.leaf 8396279998) (MaskTree.leaf 8396280167)))) (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.leaf 8414629985) (MaskTree.leaf 8414630226)) (MaskTree.node (MaskTree.leaf
  8399950014) (MaskTree.leaf 8399950183))) (MaskTree.node (MaskTree.node (MaskTree.leaf 8414630078) (MaskTree.leaf
  8414630247)) (MaskTree.node (MaskTree.leaf 8414630171) (MaskTree.leaf 8414630293)))))) (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 7475102229) MaskTree.empty) (MaskTree.node
  (MaskTree.leaf 1183676951) MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.leaf 1154316823)
  MaskTree.empty) (MaskTree.node (MaskTree.leaf 8377467510) MaskTree.empty))) (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.leaf 1148811799) MaskTree.empty) (MaskTree.node (MaskTree.leaf 8382972534)
  MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.leaf 8412332662) MaskTree.empty) (MaskTree.node
  (MaskTree.leaf 8395588301) MaskTree.empty)))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.leaf 1147894295) MaskTree.empty) (MaskTree.node (MaskTree.leaf 8383431286) MaskTree.empty)) (MaskTree.node
  (MaskTree.node (MaskTree.leaf 8412791414) MaskTree.empty) (MaskTree.node (MaskTree.leaf 8396276429)
  MaskTree.empty))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 8414626422)
  MaskTree.empty) (MaskTree.node (MaskTree.leaf 8399946445) MaskTree.empty)) (MaskTree.node (MaskTree.node
  (MaskTree.leaf 8414626509) MaskTree.empty) (MaskTree.node (MaskTree.leaf 8414626605) MaskTree.empty))))
  )) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf
  7475105813) MaskTree.empty) (MaskTree.node (MaskTree.leaf 1183669783) MaskTree.empty)) (MaskTree.node (MaskTree.node
  (MaskTree.leaf 1154309655) MaskTree.empty) (MaskTree.node (MaskTree.leaf 8377471094) MaskTree.empty)))
  (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 1148804631) MaskTree.empty) (MaskTree.node
  (MaskTree.leaf 8382976118) MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.leaf 8412336246)
  MaskTree.empty) (MaskTree.node (MaskTree.leaf 8395591885) MaskTree.empty)))) (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.leaf 1147887127) MaskTree.empty) (MaskTree.node (MaskTree.leaf
  8383434870) MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.leaf 8412794998) MaskTree.empty) (MaskTree.node
  (MaskTree.leaf 8396280013) MaskTree.empty))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf
  8414630006) MaskTree.empty) (MaskTree.node (MaskTree.leaf 8399950029) MaskTree.empty)) (MaskTree.node (MaskTree.node
  (MaskTree.leaf 8414630093) MaskTree.empty) (MaskTree.node (MaskTree.leaf 8414630189) MaskTree.empty))))
  ) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 8414629913)
  MaskTree.empty) (MaskTree.node (MaskTree.leaf 8366690367) MaskTree.empty)) (MaskTree.node (MaskTree.node
  (MaskTree.leaf 8410730559) MaskTree.empty) (MaskTree.node (MaskTree.leaf 8377471110) MaskTree.empty)))
  (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 8414400575) MaskTree.empty) (MaskTree.node
  (MaskTree.leaf 8382976134) MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.leaf 8412336262)
  MaskTree.empty) (MaskTree.node (MaskTree.leaf 8395591895) MaskTree.empty)))) (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.leaf 8414629951) MaskTree.empty) (MaskTree.node (MaskTree.leaf
  8383434886) MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.leaf 8412795014) MaskTree.empty) (MaskTree.node
  (MaskTree.leaf 8396280023) MaskTree.empty))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf
  8414630022) MaskTree.empty) (MaskTree.node (MaskTree.leaf 8399950039) MaskTree.empty)) (MaskTree.node (MaskTree.node
  (MaskTree.leaf 8414630103) MaskTree.empty) (MaskTree.node (MaskTree.leaf 8414630194) MaskTree.empty))))
  )))) StepTree.empty) StepTree.empty) (StepTree.node (StepTree.node (StepTree.leaf (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 5346496560) (MaskTree.leaf
  4273016949)) (MaskTree.node (MaskTree.leaf 4155547746) (MaskTree.leaf 6464364081))) (MaskTree.node (MaskTree.node
  (MaskTree.leaf 4547587111) (MaskTree.leaf 4382991876)) (MaskTree.node (MaskTree.leaf 4547587228) (MaskTree.leaf
  7399627099)))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 7474876497) (MaskTree.leaf
  2123735126)) (MaskTree.node (MaskTree.leaf 8347537492) (MaskTree.leaf 1051828823))) (MaskTree.node (MaskTree.node
  (MaskTree.leaf 1588830283) (MaskTree.leaf 496738887)) (MaskTree.node (MaskTree.leaf 7538105473) (MaskTree.leaf
  7538105485))))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 6300672039)
  MaskTree.empty) (MaskTree.node (MaskTree.leaf 5228995228) MaskTree.empty)) (MaskTree.node (MaskTree.node
  (MaskTree.leaf 8414630047) MaskTree.empty) (MaskTree.node (MaskTree.leaf 8347537576) MaskTree.empty)))
  (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 4003209803) MaskTree.empty) (MaskTree.node
  (MaskTree.leaf 8347537537) MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.leaf 1190307411)
  MaskTree.empty) (MaskTree.node (MaskTree.leaf 8347537619) MaskTree.empty))))) (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 4071682146) (MaskTree.leaf 6531456561))
  MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.leaf 7466719388) (MaskTree.leaf 7466719579))
  MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 8414629972) (MaskTree.leaf
  984736343)) MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.leaf 7605197953) (MaskTree.leaf
  7605197965)) MaskTree.empty))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf
  5145129628) MaskTree.empty) MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.leaf 8414630056)
  MaskTree.empty) MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 8414630017
  ) MaskTree.empty) MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.leaf 8414630099)
  MaskTree.empty) MaskTree.empty))))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.leaf 3327303285) MaskTree.empty) (MaskTree.node (MaskTree.leaf 7408013361)
  MaskTree.empty)) MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 1182150230
  ) MaskTree.empty) (MaskTree.node (MaskTree.leaf 8347537495) MaskTree.empty)) MaskTree.empty)) (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 4795965444) MaskTree.empty) (MaskTree.node
  (MaskTree.leaf 7001104219) MaskTree.empty)) MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.leaf 3856441415) MaskTree.empty) (MaskTree.node (MaskTree.leaf 8347537549) MaskTree.empty))
  MaskTree.empty))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf
  7475105841) MaskTree.empty) MaskTree.empty) MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.leaf 8414629975) MaskTree.empty) MaskTree.empty) MaskTree.empty)) (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.leaf 7068196699) MaskTree.empty) MaskTree.empty) MaskTree.empty
  ) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 8414630029) MaskTree.empty)
  MaskTree.empty) MaskTree.empty)))))) StepTree.empty) StepTree.empty))) (StepTree.node (StepTree.node (StepTree.node
  (StepTree.node (StepTree.leaf (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.leaf 8414629891) (MaskTree.leaf 7877890083)) (MaskTree.node (MaskTree.leaf
  8399949974) (MaskTree.leaf 7863210139))) (MaskTree.node (MaskTree.node (MaskTree.leaf 8414630038) (MaskTree.leaf
  7877890203)) (MaskTree.node (MaskTree.leaf 8414630144) (MaskTree.leaf 1666904398)))) (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.leaf 8414629958) (MaskTree.leaf 7877890141)) (MaskTree.node (MaskTree.leaf
  8399949994) (MaskTree.leaf 7863210171))) (MaskTree.node (MaskTree.node (MaskTree.leaf 8414630058) (MaskTree.leaf
  7877890235)) (MaskTree.node (MaskTree.leaf 8414630156) (MaskTree.leaf 726867837))))) (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.leaf 8414629923) (MaskTree.leaf 8414630209)) (MaskTree.node (MaskTree.leaf
  8399949979) (MaskTree.leaf 1656353140))) (MaskTree.node (MaskTree.node (MaskTree.leaf 8414630043) (MaskTree.leaf
  1700393332)) (MaskTree.node (MaskTree.leaf 1801089358) (MaskTree.leaf 8414630277)))) (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.leaf 8414629981) (MaskTree.leaf 8414630224)) (MaskTree.node (MaskTree.leaf
  8399950011) (MaskTree.leaf 8399950181))) (MaskTree.node (MaskTree.node (MaskTree.leaf 8414630075) (MaskTree.leaf
  8414630245)) (MaskTree.node (MaskTree.leaf 861052797) (MaskTree.leaf 861052799)))))) (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 8414629904) (MaskTree.leaf 7877890102))
  MaskTree.empty) MaskTree.empty) MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.leaf 8414629942) (MaskTree.leaf 8414630213)) MaskTree.empty) MaskTree.empty) MaskTree.empty))
  ) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf
  8414629897) MaskTree.empty) MaskTree.empty) MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.leaf 8414629968) MaskTree.empty) MaskTree.empty) MaskTree.empty)) MaskTree.empty) (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 5156802575) MaskTree.empty)
  MaskTree.empty) MaskTree.empty) MaskTree.empty) MaskTree.empty)))) StepTree.empty) StepTree.empty) (StepTree.node
  (StepTree.node (StepTree.leaf (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.leaf 5346496552) (MaskTree.leaf 4273016933)) (MaskTree.node (MaskTree.leaf
  7117555204) (MaskTree.leaf 7787730995))) (MaskTree.node (MaskTree.node (MaskTree.leaf 7132235268) (MaskTree.leaf
  7802411059)) (MaskTree.node (MaskTree.leaf 7399626793) (MaskTree.leaf 5252147869)))) (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.leaf 8414629964) (MaskTree.leaf 3180957803)) (MaskTree.node (MaskTree.leaf
  7117555509) (MaskTree.leaf 7787731067))) (MaskTree.node (MaskTree.node (MaskTree.leaf 7132235573) (MaskTree.leaf
  7802411131)) (MaskTree.node (MaskTree.leaf 746156715) (MaskTree.leaf 7802411148))))) (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.leaf 3602092133) MaskTree.empty) (MaskTree.node (MaskTree.leaf
  8324470835) MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.leaf 8339150899) MaskTree.empty) (MaskTree.node
  (MaskTree.leaf 4581223069) MaskTree.empty))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf
  8414629995) MaskTree.empty) (MaskTree.node (MaskTree.leaf 8324470907) MaskTree.empty)) (MaskTree.node (MaskTree.node
  (MaskTree.leaf 8339150971) MaskTree.empty) (MaskTree.node (MaskTree.leaf 8339150988) MaskTree.empty))))
  ) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 7188840964)
  (MaskTree.leaf 7877886515)) MaskTree.empty) MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.leaf 7188841269) (MaskTree.leaf 7877886587)) MaskTree.empty) MaskTree.empty)) (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 8414626355) MaskTree.empty) MaskTree.empty)
  MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 8414626427) MaskTree.empty)
  MaskTree.empty) MaskTree.empty)))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.leaf 7188844548) (MaskTree.leaf 7877890099)) MaskTree.empty) MaskTree.empty) (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.leaf 7188844853) (MaskTree.leaf 7877890171)) MaskTree.empty)
  MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 8414629939)
  MaskTree.empty) MaskTree.empty) MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf
  8414630011) MaskTree.empty) MaskTree.empty) MaskTree.empty))) (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.leaf 7475105833) (MaskTree.leaf 5346496669)) MaskTree.empty)
  MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 792282795) (MaskTree.leaf
  7877890188)) MaskTree.empty) MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.leaf 4675571869) MaskTree.empty) MaskTree.empty) MaskTree.empty) (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.leaf 8414630028) MaskTree.empty) MaskTree.empty) MaskTree.empty))))))
  StepTree.empty) StepTree.empty)) (StepTree.node (StepTree.node (StepTree.node (StepTree.leaf (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf
  6418141209) (MaskTree.leaf 3199307839)) (MaskTree.node (MaskTree.leaf 3081867327) (MaskTree.leaf
  7659678236))) (MaskTree.node (MaskTree.node (MaskTree.leaf 8410730536) (MaskTree.leaf 1957523796)) (MaskTree.node
  (MaskTree.leaf 1722642772) (MaskTree.leaf 7655778882)))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf
  8414400552) (MaskTree.leaf 1953853780)) (MaskTree.node (MaskTree.leaf 1718972756) (MaskTree.leaf
  7659448898))) (MaskTree.node (MaskTree.node (MaskTree.leaf 8412336229) (MaskTree.leaf 7539944057)) (MaskTree.node
  (MaskTree.leaf 7657384569) (MaskTree.leaf 7657384585))))) (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.leaf 8414629928) (MaskTree.leaf 1953165652)) (MaskTree.node (MaskTree.leaf
  1718284628) (MaskTree.leaf 7659678274))) (MaskTree.node (MaskTree.node (MaskTree.leaf 8412794981) (MaskTree.leaf
  7540402809)) (MaskTree.node (MaskTree.leaf 7657843321) (MaskTree.leaf 7657843337)))) (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.leaf 8414629989) (MaskTree.leaf 7542237817)) (MaskTree.node (MaskTree.leaf
  7659678329) (MaskTree.leaf 7659678345))) (MaskTree.node (MaskTree.node (MaskTree.leaf 8414630081) (MaskTree.leaf
  7542237903)) (MaskTree.node (MaskTree.leaf 7659678415) (MaskTree.leaf 7659678425)))))) (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 2293365823) MaskTree.empty) MaskTree.empty)
  (MaskTree.node (MaskTree.node (MaskTree.leaf 2024630612) MaskTree.empty) MaskTree.empty)) (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.leaf 2020960596) MaskTree.empty) MaskTree.empty) (MaskTree.node
  (MaskTree.node (MaskTree.leaf 8412332665) MaskTree.empty) MaskTree.empty))) (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.leaf 2020272468) MaskTree.empty) MaskTree.empty) (MaskTree.node
  (MaskTree.node (MaskTree.leaf 8412791417) MaskTree.empty) MaskTree.empty)) (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.leaf 8414626425) MaskTree.empty) MaskTree.empty) (MaskTree.node (MaskTree.node
  (MaskTree.leaf 8414626511) MaskTree.empty) MaskTree.empty))))) (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 2293362239) MaskTree.empty) MaskTree.empty)
  (MaskTree.node (MaskTree.node (MaskTree.leaf 2024623444) MaskTree.empty) MaskTree.empty)) (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.leaf 2020953428) MaskTree.empty) MaskTree.empty) (MaskTree.node
  (MaskTree.node (MaskTree.leaf 8412336249) MaskTree.empty) MaskTree.empty))) (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.leaf 2020265300) MaskTree.empty) MaskTree.empty) (MaskTree.node
  (MaskTree.node (MaskTree.leaf 8412795001) MaskTree.empty) MaskTree.empty)) (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.leaf 8414630009) MaskTree.empty) MaskTree.empty) (MaskTree.node (MaskTree.node
  (MaskTree.leaf 8414630095) MaskTree.empty) MaskTree.empty)))) (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.leaf 8414629916) MaskTree.empty) MaskTree.empty) (MaskTree.node
  (MaskTree.node (MaskTree.leaf 8410730562) MaskTree.empty) MaskTree.empty)) (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.leaf 8414400578) MaskTree.empty) MaskTree.empty) (MaskTree.node (MaskTree.node
  (MaskTree.leaf 8412336265) MaskTree.empty) MaskTree.empty))) (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.leaf 8414629954) MaskTree.empty) MaskTree.empty) (MaskTree.node (MaskTree.node
  (MaskTree.leaf 8412795017) MaskTree.empty) MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.leaf 8414630025) MaskTree.empty) MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.leaf
  8414630105) MaskTree.empty) MaskTree.empty))))))) StepTree.empty) StepTree.empty) StepTree.empty))) (StepTree.node
  (StepTree.node (StepTree.node (StepTree.node (StepTree.node (StepTree.leaf (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 7475105797) (MaskTree.leaf
  2125570067)) (MaskTree.node (MaskTree.leaf 8349917198) (MaskTree.leaf 1051828757))) (MaskTree.node (MaskTree.node
  (MaskTree.leaf 8408637454) (MaskTree.leaf 1037148693)) (MaskTree.node (MaskTree.leaf 8358604853) (MaskTree.leaf
  7553301565)))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 8414142478) (MaskTree.leaf
  1033478677)) (MaskTree.node (MaskTree.leaf 8365944885) (MaskTree.leaf 7560641597))) (MaskTree.node (MaskTree.node
  (MaskTree.leaf 8409985077) (MaskTree.leaf 7604681789)) (MaskTree.node (MaskTree.leaf 8376467581) (MaskTree.leaf
  7571164292))))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 8414601230)
  (MaskTree.leaf 1032790549)) (MaskTree.node (MaskTree.leaf 8366633013) (MaskTree.leaf 7561329725))) (MaskTree.node
  (MaskTree.node (MaskTree.leaf 8410673205) (MaskTree.leaf 7605369917)) (MaskTree.node (MaskTree.leaf
  8377385085) (MaskTree.leaf 7572081796)))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf
  8414343221) (MaskTree.leaf 7609039933)) (MaskTree.node (MaskTree.leaf 8382890109) (MaskTree.leaf
  7577586820))) (MaskTree.node (MaskTree.node (MaskTree.leaf 8412250237) (MaskTree.leaf 7606946948)) (MaskTree.node
  (MaskTree.leaf 8395477200) (MaskTree.leaf 7590173909)))))) (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.leaf 8414629902) (MaskTree.leaf 1032675861)) (MaskTree.node (MaskTree.leaf
  8366690357) (MaskTree.leaf 7561387069))) (MaskTree.node (MaskTree.node (MaskTree.leaf 8410730549) (MaskTree.leaf
  7605427261)) (MaskTree.node (MaskTree.leaf 8377471101) (MaskTree.leaf 7572167812)))) (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.leaf 8414400565) (MaskTree.leaf 7609097277)) (MaskTree.node (MaskTree.leaf
  8382976125) (MaskTree.leaf 7577672836))) (MaskTree.node (MaskTree.node (MaskTree.leaf 8412336253) (MaskTree.leaf
  7607032964)) (MaskTree.node (MaskTree.leaf 8395591888) (MaskTree.leaf 7590288597))))) (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.leaf 8414629941) (MaskTree.leaf 7609326653)) (MaskTree.node (MaskTree.leaf
  8383434877) (MaskTree.leaf 7578131588))) (MaskTree.node (MaskTree.node (MaskTree.leaf 8412795005) (MaskTree.leaf
  7607491716)) (MaskTree.node (MaskTree.leaf 8396280016) (MaskTree.leaf 7590976725)))) (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.leaf 8414630013) (MaskTree.leaf 7609326724)) (MaskTree.node (MaskTree.leaf
  8399950032) (MaskTree.leaf 7594646741))) (MaskTree.node (MaskTree.node (MaskTree.leaf 8414630096) (MaskTree.leaf
  7609326805)) (MaskTree.node (MaskTree.leaf 8414630190) (MaskTree.leaf 7609326897))))))) (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 1186049555)
  MaskTree.empty) (MaskTree.node (MaskTree.leaf 8349917205) MaskTree.empty)) (MaskTree.node (MaskTree.node
  (MaskTree.leaf 8408637461) MaskTree.empty) (MaskTree.node (MaskTree.leaf 8358604861) MaskTree.empty)))
  (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 8414142485) MaskTree.empty) (MaskTree.node
  (MaskTree.leaf 8365944893) MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.leaf 8409985085)
  MaskTree.empty) (MaskTree.node (MaskTree.leaf 8376467588) MaskTree.empty)))) (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.leaf 8414601237) MaskTree.empty) (MaskTree.node (MaskTree.leaf
  8366633021) MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.leaf 8410673213) MaskTree.empty) (MaskTree.node
  (MaskTree.leaf 8377385092) MaskTree.empty))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf
  8414343229) MaskTree.empty) (MaskTree.node (MaskTree.leaf 8382890116) MaskTree.empty)) (MaskTree.node (MaskTree.node
  (MaskTree.leaf 8412250244) MaskTree.empty) (MaskTree.node (MaskTree.leaf 8395477205) MaskTree.empty))))
  ) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 8414629909)
  MaskTree.empty) (MaskTree.node (MaskTree.leaf 8366690365) MaskTree.empty)) (MaskTree.node (MaskTree.node
  (MaskTree.leaf 8410730557) MaskTree.empty) (MaskTree.node (MaskTree.leaf 8377471108) MaskTree.empty)))
  (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 8414400573) MaskTree.empty) (MaskTree.node
  (MaskTree.leaf 8382976132) MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.leaf 8412336260)
  MaskTree.empty) (MaskTree.node (MaskTree.leaf 8395591893) MaskTree.empty)))) (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.leaf 8414629949) MaskTree.empty) (MaskTree.node (MaskTree.leaf
  8383434884) MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.leaf 8412795012) MaskTree.empty) (MaskTree.node
  (MaskTree.leaf 8396280021) MaskTree.empty))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf
  8414630020) MaskTree.empty) (MaskTree.node (MaskTree.leaf 8399950037) MaskTree.empty)) (MaskTree.node (MaskTree.node
  (MaskTree.leaf 8414630101) MaskTree.empty) (MaskTree.node (MaskTree.leaf 8414630193) MaskTree.empty))))
  )))) StepTree.empty) StepTree.empty) (StepTree.node (StepTree.node (StepTree.leaf (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 5346496549) (MaskTree.leaf
  4273016927)) (MaskTree.node (MaskTree.leaf 4155547743) (MaskTree.leaf 6592316455))) (MaskTree.node (MaskTree.node
  (MaskTree.leaf 4126180447) (MaskTree.leaf 6695069735)) (MaskTree.node (MaskTree.leaf 7399626791) (MaskTree.leaf
  7399627075)))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 8414629962) (MaskTree.leaf
  1051828817)) (MaskTree.node (MaskTree.leaf 934359633) (MaskTree.leaf 7663961174))) (MaskTree.node (MaskTree.node
  (MaskTree.leaf 904992337) (MaskTree.leaf 7752034390)) (MaskTree.node (MaskTree.leaf 8339150934) (MaskTree.leaf
  7802411147))))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 3602092127)
  MaskTree.empty) (MaskTree.node (MaskTree.leaf 7011587111) MaskTree.empty)) (MaskTree.node (MaskTree.node
  (MaskTree.leaf 7099656743) MaskTree.empty) (MaskTree.node (MaskTree.leaf 7099657027) MaskTree.empty)))
  (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 8165007953) MaskTree.empty) (MaskTree.node
  (MaskTree.leaf 8083231830) MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.leaf 8156621398)
  MaskTree.empty) (MaskTree.node (MaskTree.leaf 8089528971) MaskTree.empty))))) (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 4071682143) (MaskTree.leaf 6659408935))
  MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.leaf 7452035623) (MaskTree.leaf 7452035907))
  MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 8399946321) (MaskTree.leaf
  7731053654)) MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.leaf 8391559766) (MaskTree.leaf
  7854819979)) MaskTree.empty))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf
  7196148775) MaskTree.empty) MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.leaf 7196149059)
  MaskTree.empty) MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 8267793494
  ) MaskTree.empty) MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.leaf 8259406987)
  MaskTree.empty) MaskTree.empty))))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.leaf 4115697247) (MaskTree.leaf 6703456295)) (MaskTree.node (MaskTree.leaf
  7408013351) (MaskTree.leaf 7408013635))) MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf
  8414629969) (MaskTree.leaf 7760420950)) (MaskTree.node (MaskTree.leaf 8347537494) (MaskTree.leaf
  7810797707))) MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf
  7240196135) MaskTree.empty) (MaskTree.node (MaskTree.leaf 7240196419) MaskTree.empty)) MaskTree.empty)
  (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 8297160790) MaskTree.empty) (MaskTree.node
  (MaskTree.leaf 8230068363) MaskTree.empty)) MaskTree.empty))) (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.leaf 7475105831) (MaskTree.leaf 7475106115)) MaskTree.empty)
  MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 8414629974) (MaskTree.leaf
  7877890187)) MaskTree.empty) MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.leaf 6804181315) MaskTree.empty) MaskTree.empty) MaskTree.empty) (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.leaf 8414630027) MaskTree.empty) MaskTree.empty) MaskTree.empty))))))
  StepTree.empty) StepTree.empty)) (StepTree.node (StepTree.node (StepTree.node (StepTree.leaf (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf
  7475105812) (MaskTree.leaf 7475106108)) (MaskTree.node (MaskTree.leaf 8414630109) (MaskTree.leaf
  7882248424))) (MaskTree.node (MaskTree.node (MaskTree.leaf 7078744380) (MaskTree.leaf 8008634467)) (MaskTree.node
  (MaskTree.leaf 8410730728) (MaskTree.leaf 1549463935)))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf
  7071404348) (MaskTree.leaf 8015974499)) (MaskTree.node (MaskTree.leaf 8414400744) (MaskTree.leaf
  1556803967))) (MaskTree.node (MaskTree.node (MaskTree.leaf 8412336227) (MaskTree.leaf 1718259602)) (MaskTree.node
  (MaskTree.leaf 1953165695) (MaskTree.leaf 1718259604))))) (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.leaf 7070257468) (MaskTree.leaf 8016433251)) (MaskTree.node (MaskTree.leaf
  8414630120) (MaskTree.leaf 1557492095))) (MaskTree.node (MaskTree.node (MaskTree.leaf 8412794979) (MaskTree.leaf
  1718947730)) (MaskTree.node (MaskTree.leaf 1953853823) (MaskTree.leaf 1718947732)))) (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.leaf 8414629987) (MaskTree.leaf 1722617746)) (MaskTree.node (MaskTree.leaf
  1957523839) (MaskTree.leaf 1722617748))) (MaskTree.node (MaskTree.node (MaskTree.leaf 1854738322) (MaskTree.leaf
  8414630248)) (MaskTree.node (MaskTree.leaf 898441108) (MaskTree.leaf 8414630294)))))) (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 7475105816) MaskTree.empty) (MaskTree.node
  (MaskTree.leaf 8414630115) MaskTree.empty)) MaskTree.empty) MaskTree.empty) MaskTree.empty)) (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 7475105814)
  MaskTree.empty) MaskTree.empty) MaskTree.empty) MaskTree.empty) MaskTree.empty) (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 8414629914) MaskTree.empty) MaskTree.empty)
  MaskTree.empty) MaskTree.empty) MaskTree.empty)))) StepTree.empty) StepTree.empty) StepTree.empty)) (StepTree.node
  (StepTree.node (StepTree.node (StepTree.node (StepTree.leaf (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 6418141198) (MaskTree.leaf
  3199307829)) (MaskTree.node (MaskTree.leaf 3081863733) (MaskTree.leaf 7659678231))) (MaskTree.node (MaskTree.node
  (MaskTree.leaf 8410730533) (MaskTree.leaf 1051828784)) (MaskTree.node (MaskTree.leaf 934384688) (MaskTree.leaf
  7655778878)))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 8414400549) (MaskTree.leaf
  1049993776)) (MaskTree.node (MaskTree.leaf 932549680) (MaskTree.leaf 7659448894))) (MaskTree.node (MaskTree.node
  (MaskTree.leaf 8412336223) (MaskTree.leaf 7623823989)) (MaskTree.node (MaskTree.leaf 8328452725) (MaskTree.leaf
  7657384581))))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 8414629925)
  (MaskTree.leaf 1049535024)) (MaskTree.node (MaskTree.leaf 932090928) (MaskTree.leaf 7659678270))) (MaskTree.node
  (MaskTree.node (MaskTree.leaf 8412794975) (MaskTree.leaf 7624282741)) (MaskTree.node (MaskTree.leaf
  8328911477) (MaskTree.leaf 7657843333)))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf
  8414629983) (MaskTree.leaf 7626117749)) (MaskTree.node (MaskTree.leaf 8330746485) (MaskTree.leaf
  7659678341))) (MaskTree.node (MaskTree.node (MaskTree.leaf 8414630077) (MaskTree.leaf 7626117836)) (MaskTree.node
  (MaskTree.leaf 8330746572) (MaskTree.leaf 7659678422)))))) (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.leaf 2394026037) MaskTree.empty) (MaskTree.node (MaskTree.leaf
  8213302295) MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.leaf 8293286448) MaskTree.empty) (MaskTree.node
  (MaskTree.leaf 8209402942) MaskTree.empty))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf
  8296956464) MaskTree.empty) (MaskTree.node (MaskTree.leaf 8213072958) MaskTree.empty)) (MaskTree.node (MaskTree.node
  (MaskTree.leaf 8294892149) MaskTree.empty) (MaskTree.node (MaskTree.leaf 8211008645) MaskTree.empty))))
  (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 8297185840) MaskTree.empty)
  (MaskTree.node (MaskTree.leaf 8213302334) MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.leaf
  8295350901) MaskTree.empty) (MaskTree.node (MaskTree.leaf 8211467397) MaskTree.empty))) (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.leaf 8297185909) MaskTree.empty) (MaskTree.node (MaskTree.leaf
  8213302405) MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.leaf 8297185996) MaskTree.empty) (MaskTree.node
  (MaskTree.leaf 8213302486) MaskTree.empty)))))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.leaf 2981203509) (MaskTree.leaf 7743561751)) MaskTree.empty) (MaskTree.node
  (MaskTree.node (MaskTree.leaf 8410730544) (MaskTree.leaf 7739662398)) MaskTree.empty)) (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.leaf 8414400560) (MaskTree.leaf 7743332414)) MaskTree.empty) (MaskTree.node (MaskTree.node
  (MaskTree.leaf 8412336245) (MaskTree.leaf 7741268101)) MaskTree.empty))) (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.leaf 8414629936) (MaskTree.leaf 7743561790)) MaskTree.empty) (MaskTree.node
  (MaskTree.node (MaskTree.leaf 8412794997) (MaskTree.leaf 7741726853)) MaskTree.empty)) (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.leaf 8414630005) (MaskTree.leaf 7743561861)) MaskTree.empty) (MaskTree.node (MaskTree.node
  (MaskTree.leaf 8414630092) (MaskTree.leaf 7743561942)) MaskTree.empty)))) (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 8414629911) MaskTree.empty) MaskTree.empty)
  (MaskTree.node (MaskTree.node (MaskTree.leaf 8410730558) MaskTree.empty) MaskTree.empty)) (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.leaf 8414400574) MaskTree.empty) MaskTree.empty) (MaskTree.node
  (MaskTree.node (MaskTree.leaf 8412336261) MaskTree.empty) MaskTree.empty))) (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.leaf 8414629950) MaskTree.empty) MaskTree.empty) (MaskTree.node
  (MaskTree.node (MaskTree.leaf 8412795013) MaskTree.empty) MaskTree.empty)) (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.leaf 8414630021) MaskTree.empty) MaskTree.empty) (MaskTree.node (MaskTree.node
  (MaskTree.leaf 8414630102) MaskTree.empty) MaskTree.empty))))))) StepTree.empty) StepTree.empty) (StepTree.node
  (StepTree.node (StepTree.leaf (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.leaf 4273016873) (MaskTree.leaf 4273016934)) (MaskTree.node (MaskTree.leaf
  7128565419) (MaskTree.leaf 7846695021))) (MaskTree.node (MaskTree.node (MaskTree.leaf 7231325867) (MaskTree.leaf
  7876055149)) (MaskTree.node (MaskTree.leaf 7231326044) (MaskTree.leaf 361722639)))) (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.leaf 7233160875) (MaskTree.leaf 7877890157)) (MaskTree.node (MaskTree.leaf
  7233161052) (MaskTree.leaf 359887631))) (MaskTree.node (MaskTree.node (MaskTree.leaf 7145080668) (MaskTree.leaf
  330527503)) (MaskTree.node (MaskTree.leaf 8414630160) (MaskTree.leaf 7877890335))))) (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.leaf 3602092134) MaskTree.empty) (MaskTree.node (MaskTree.leaf
  8383434861) MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.leaf 8412794989) MaskTree.empty) (MaskTree.node
  (MaskTree.leaf 898462479) MaskTree.empty))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf
  8414629997) MaskTree.empty) (MaskTree.node (MaskTree.leaf 896627471) MaskTree.empty)) (MaskTree.node (MaskTree.node
  (MaskTree.leaf 867267343) MaskTree.empty) (MaskTree.node (MaskTree.leaf 8414630175) MaskTree.empty)))))
  (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 6382355251) (MaskTree.leaf
  6382355306)) MaskTree.empty) MaskTree.empty) MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.leaf 6248170346) MaskTree.empty) MaskTree.empty) MaskTree.empty)
  MaskTree.empty))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.leaf 6382358835) (MaskTree.leaf 6382358890)) MaskTree.empty) MaskTree.empty) MaskTree.empty)
  (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 6248173930) MaskTree.empty)
  MaskTree.empty) MaskTree.empty) MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.leaf 7475105834) (MaskTree.leaf 4273016935)) MaskTree.empty) MaskTree.empty)
  MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 3602092135)
  MaskTree.empty) MaskTree.empty) MaskTree.empty) MaskTree.empty))))) StepTree.empty) StepTree.empty)) (StepTree.node
  (StepTree.node (StepTree.node (StepTree.leaf (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 5346496540) (MaskTree.leaf 3199307842)) (MaskTree.node
  (MaskTree.leaf 3081867330) (MaskTree.leaf 8267829506))) (MaskTree.node (MaskTree.node (MaskTree.leaf
  3052507202) (MaskTree.leaf 8297189634)) (MaskTree.node (MaskTree.leaf 8414630146) (MaskTree.leaf
  8414630274)))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 8414400553) (MaskTree.leaf
  8164839581)) (MaskTree.node (MaskTree.leaf 8399720605) (MaskTree.leaf 1970368889))) (MaskTree.node (MaskTree.node
  (MaskTree.leaf 8414400669) (MaskTree.leaf 1941008761)) (MaskTree.node (MaskTree.leaf 1588687225) (MaskTree.leaf
  592933561))))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 8414629929) (MaskTree.leaf
  8165068957)) (MaskTree.node (MaskTree.leaf 8399949981) (MaskTree.leaf 1969910137))) (MaskTree.node (MaskTree.node
  (MaskTree.leaf 8414630045) (MaskTree.leaf 1940550009)) (MaskTree.node (MaskTree.leaf 1588228473) (MaskTree.leaf
  593162937)))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 8414629990) (MaskTree.leaf
  8165068995)) (MaskTree.node (MaskTree.leaf 8399950019) (MaskTree.leaf 746156812))) (MaskTree.node (MaskTree.node
  (MaskTree.leaf 8414630083) (MaskTree.leaf 731476748)) (MaskTree.node (MaskTree.leaf 496595724) (MaskTree.leaf
  593162938)))))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf
  5962138113) MaskTree.empty) MaskTree.empty) MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.leaf 5962138332) MaskTree.empty) MaskTree.empty) MaskTree.empty)) (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.leaf 5961908956) MaskTree.empty) MaskTree.empty) MaskTree.empty
  ) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 8414626426) MaskTree.empty)
  MaskTree.empty) MaskTree.empty)))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.leaf 5962141697) MaskTree.empty) MaskTree.empty) MaskTree.empty) (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.leaf 5962141916) MaskTree.empty) MaskTree.empty) MaskTree.empty
  )) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 5961912540)
  MaskTree.empty) MaskTree.empty) MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf
  8414630010) MaskTree.empty) MaskTree.empty) MaskTree.empty))) (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.leaf 8414629917) MaskTree.empty) MaskTree.empty) MaskTree.empty
  ) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 8414400579) MaskTree.empty)
  MaskTree.empty) MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf
  8414629955) MaskTree.empty) MaskTree.empty) MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.leaf 8414630026) MaskTree.empty) MaskTree.empty) MaskTree.empty)))))) StepTree.empty)
  StepTree.empty) StepTree.empty)))))

theorem step7a_valid_0 : checkStepRange 7 0 5 410 canonCodes7 canonCodes8 stepTree7a = true := by
  decide

theorem step7a_valid_1 : checkStepRange 7 5 11 410 canonCodes7 canonCodes8 stepTree7a = true := by
  decide

theorem step7a_valid_2 : checkStepRange 7 11 19 410 canonCodes7 canonCodes8 stepTree7a = true := by
  decide

theorem step7a_valid_3 : checkStepRange 7 19 27 410 canonCodes7 canonCodes8 stepTree7a = true := by
  decide

theorem step7a_valid_all : ∀ i, 0 ≤ i → i < 27 → ∀ mask, mask < 1 <<< 7 →
    maskIndep 7 (canonCodes7.getD 0 i) mask = true →
    ∃ packed, stepTree7a.get? i mask = some packed ∧
      checkStepEntry 7 410 canonCodes8 (canonCodes7.getD 0 i) mask packed = true := by
  intro i hlo hhi mask hmask hind
  by_cases h5 : i < 5
  · exact checkStepRange_sound 7 0 5 410 canonCodes7 canonCodes8 stepTree7a step7a_valid_0 i (by omega) h5 mask hmask hind
  · by_cases h11 : i < 11
    · exact checkStepRange_sound 7 5 11 410 canonCodes7 canonCodes8 stepTree7a step7a_valid_1 i (by omega) h11 mask hmask hind
    · by_cases h19 : i < 19
      · exact checkStepRange_sound 7 11 19 410 canonCodes7 canonCodes8 stepTree7a step7a_valid_2 i (by omega) h19 mask hmask hind
      · exact checkStepRange_sound 7 19 27 410 canonCodes7 canonCodes8 stepTree7a step7a_valid_3 i (by omega) hhi mask hmask hind

end Erdos128

end
