module

public import Erdos128.CensusCodes

@[expose] public section

namespace Erdos128

/-! # Canonical Census Extension Table & Kernel Check (`k = 6 -> 7`) -/

def stepTree6 : StepTree :=
  (StepTree.node (StepTree.node (StepTree.node (StepTree.node (StepTree.node (StepTree.node (StepTree.leaf
  (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf
  898437120) (MaskTree.leaf 816947715)) (MaskTree.node (MaskTree.leaf 890348035) (MaskTree.leaf 823538697
  ))) (MaskTree.node (MaskTree.node (MaskTree.leaf 897688067) (MaskTree.leaf 832713737)) (MaskTree.node (MaskTree.leaf
  891433993) (MaskTree.leaf 841139744)))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf
  898376195) (MaskTree.leaf 833631241)) (MaskTree.node (MaskTree.leaf 892351497) (MaskTree.leaf 842286624
  ))) (MaskTree.node (MaskTree.node (MaskTree.leaf 897856521) (MaskTree.leaf 849626656)) (MaskTree.node (MaskTree.leaf
  893666848) (MaskTree.leaf 860117054))))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf
  898433539) (MaskTree.leaf 833717257)) (MaskTree.node (MaskTree.leaf 892437513) (MaskTree.leaf 842401312
  ))) (MaskTree.node (MaskTree.node (MaskTree.leaf 897942537) (MaskTree.leaf 849741344)) (MaskTree.node (MaskTree.leaf
  893781536) (MaskTree.leaf 860260414)))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf
  898401289) (MaskTree.leaf 850429472)) (MaskTree.node (MaskTree.leaf 894469664) (MaskTree.leaf 861177918
  ))) (MaskTree.node (MaskTree.node (MaskTree.leaf 898139680) (MaskTree.leaf 866682942)) (MaskTree.node (MaskTree.leaf
  896043070) (MaskTree.leaf 879266388)))))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.leaf 898437123) (MaskTree.leaf 833724425)) (MaskTree.node (MaskTree.leaf 892444681) (MaskTree.leaf
  842412064))) (MaskTree.node (MaskTree.node (MaskTree.leaf 897949705) (MaskTree.leaf 849752096)) (MaskTree.node
  (MaskTree.leaf 893792288) (MaskTree.leaf 860274750)))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf
  898408457) (MaskTree.leaf 850440224)) (MaskTree.node (MaskTree.leaf 894480416) (MaskTree.leaf 861192254
  ))) (MaskTree.node (MaskTree.node (MaskTree.leaf 898150432) (MaskTree.leaf 866697278)) (MaskTree.node (MaskTree.leaf
  896057406) (MaskTree.leaf 879284308))))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf
  898437129) (MaskTree.leaf 850497568)) (MaskTree.node (MaskTree.leaf 894537760) (MaskTree.leaf 861278270
  ))) (MaskTree.node (MaskTree.node (MaskTree.leaf 898207776) (MaskTree.leaf 866783294)) (MaskTree.node (MaskTree.leaf
  896143422) (MaskTree.leaf 879398996)))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf
  898437152) (MaskTree.leaf 867242046)) (MaskTree.node (MaskTree.leaf 896602174) (MaskTree.leaf 880087124
  ))) (MaskTree.node (MaskTree.node (MaskTree.leaf 898437182) (MaskTree.leaf 883757140)) (MaskTree.node (MaskTree.leaf
  898437204) (MaskTree.leaf 898437226)))))))) (StepTree.leaf (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 648876097) (MaskTree.leaf 648876118)) (MaskTree.node
  (MaskTree.leaf 406411269) (MaskTree.leaf 540718084))) (MaskTree.node (MaskTree.node (MaskTree.leaf
  648127044) MaskTree.empty) (MaskTree.node (MaskTree.leaf 286906398) MaskTree.empty))) (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.leaf 648815172) MaskTree.empty) (MaskTree.node (MaskTree.leaf 286218270)
  MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.leaf 780996677) MaskTree.empty) (MaskTree.node
  (MaskTree.leaf 286938655) MaskTree.empty)))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.leaf 648872514) MaskTree.empty) MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.leaf
  236017256) MaskTree.empty) MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf
  235558504) MaskTree.empty) MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.leaf 147958362)
  MaskTree.empty) MaskTree.empty)))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.leaf 648876098) MaskTree.empty) MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.leaf
  236010088) MaskTree.empty) MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf
  235551336) MaskTree.empty) MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.leaf 147969114)
  MaskTree.empty) MaskTree.empty))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf
  780996675) MaskTree.empty) MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.leaf 148026409)
  MaskTree.empty) MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 148255785)
  MaskTree.empty) MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.leaf 148255793) MaskTree.empty)
  MaskTree.empty))))))) (StepTree.node (StepTree.leaf (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.leaf 514920477) (MaskTree.leaf 514920506)) (MaskTree.node (MaskTree.leaf
  420109338) (MaskTree.leaf 689554454))) (MaskTree.node (MaskTree.node (MaskTree.leaf 637876781) (MaskTree.leaf
  637876814)) (MaskTree.node (MaskTree.leaf 570877467) (MaskTree.leaf 555340871)))) (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.leaf 330498605) MaskTree.empty) (MaskTree.node (MaskTree.leaf 500179516)
  MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.leaf 898437172) MaskTree.empty) (MaskTree.node
  (MaskTree.leaf 808045117) MaskTree.empty)))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.leaf 514916890) MaskTree.empty) MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.leaf
  423782972) MaskTree.empty) MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf
  601130011) MaskTree.empty) MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.leaf 898437181)
  MaskTree.empty) MaskTree.empty)))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.leaf 405429306) (MaskTree.leaf 898437208)) MaskTree.empty) MaskTree.empty) (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.leaf 627608654) MaskTree.empty) MaskTree.empty) MaskTree.empty)) (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 714015254) MaskTree.empty) MaskTree.empty)
  MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 581894727) MaskTree.empty)
  MaskTree.empty) MaskTree.empty))))) StepTree.empty)) (StepTree.node (StepTree.node (StepTree.leaf (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 380735502) (MaskTree.leaf
  380735525)) (MaskTree.node (MaskTree.leaf 366055461) (MaskTree.leaf 898437218))) (MaskTree.node (MaskTree.node
  (MaskTree.leaf 898204182) (MaskTree.leaf 883524167)) (MaskTree.node (MaskTree.leaf 898204231) (MaskTree.leaf
  898204259)))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 898437142) (MaskTree.leaf
  883757127)) (MaskTree.node (MaskTree.leaf 898437191) (MaskTree.leaf 898437219))) (MaskTree.node (MaskTree.node
  (MaskTree.leaf 898437167) (MaskTree.leaf 883757135)) (MaskTree.node (MaskTree.leaf 898437199) (MaskTree.leaf
  55992926))))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 898204165)
  MaskTree.empty) MaskTree.empty) MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf
  898437150) MaskTree.empty) MaskTree.empty) MaskTree.empty))) (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.leaf 898437125) MaskTree.empty) MaskTree.empty) (MaskTree.node
  (MaskTree.node (MaskTree.leaf 898204190) MaskTree.empty) MaskTree.empty)) MaskTree.empty) (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 593137672) MaskTree.empty) MaskTree.empty)
  MaskTree.empty) MaskTree.empty)))) StepTree.empty) (StepTree.node (StepTree.leaf (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 648876075) (MaskTree.leaf
  648876109)) (MaskTree.node (MaskTree.leaf 633615437) (MaskTree.leaf 112304715))) (MaskTree.node (MaskTree.node
  (MaskTree.leaf 633386028) MaskTree.empty) (MaskTree.node (MaskTree.leaf 148255802) MaskTree.empty))) (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.leaf 633615404) MaskTree.empty) (MaskTree.node (MaskTree.leaf
  148026426) MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.leaf 751055918) MaskTree.empty) (MaskTree.node
  (MaskTree.leaf 30815288) MaskTree.empty)))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.leaf 648872492) (MaskTree.leaf 235755578)) MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.leaf
  30815277) MaskTree.empty) MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf
  30585901) MaskTree.empty) MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.leaf 22145563)
  MaskTree.empty) MaskTree.empty)))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.leaf 648876076) (MaskTree.leaf 235751994)) MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.leaf
  30811693) MaskTree.empty) MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf
  30582317) MaskTree.empty) MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.leaf 22141979)
  MaskTree.empty) MaskTree.empty))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf
  780996654) (MaskTree.leaf 103635000)) MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.leaf
  37406235) MaskTree.empty) MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf
  37176859) MaskTree.empty) MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.leaf 898437189)
  MaskTree.empty) MaskTree.empty)))))) StepTree.empty))) (StepTree.node (StepTree.node (StepTree.node (StepTree.leaf
  (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf
  780996617) (MaskTree.leaf 380735520)) (MaskTree.node (MaskTree.leaf 772907548) (MaskTree.leaf 112304673
  ))) (MaskTree.node (MaskTree.node (MaskTree.leaf 780247580) (MaskTree.leaf 110469665)) (MaskTree.node (MaskTree.leaf
  896143403) (MaskTree.leaf 896143455)))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf
  780935708) (MaskTree.leaf 110010913)) (MaskTree.node (MaskTree.leaf 896602155) (MaskTree.leaf 896602207
  ))) (MaskTree.node (MaskTree.node (MaskTree.leaf 898437163) (MaskTree.leaf 898437215)) (MaskTree.node (MaskTree.leaf
  898437197) (MaskTree.leaf 898437223))))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf
  780993034) MaskTree.empty) (MaskTree.node (MaskTree.leaf 145582092) MaskTree.empty)) (MaskTree.node (MaskTree.node
  (MaskTree.leaf 141912076) MaskTree.empty) (MaskTree.node (MaskTree.leaf 896139830) MaskTree.empty))) (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.leaf 141223948) MaskTree.empty) (MaskTree.node (MaskTree.leaf
  896598582) MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.leaf 898433590) MaskTree.empty) (MaskTree.node
  (MaskTree.leaf 898433617) MaskTree.empty))))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.leaf 780996618) MaskTree.empty) (MaskTree.node (MaskTree.leaf 145574924)
  MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.leaf 141904908) MaskTree.empty) (MaskTree.node
  (MaskTree.leaf 896143414) MaskTree.empty))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf
  141216780) MaskTree.empty) (MaskTree.node (MaskTree.leaf 896602166) MaskTree.empty)) (MaskTree.node (MaskTree.node
  (MaskTree.leaf 898437174) MaskTree.empty) (MaskTree.node (MaskTree.leaf 898437201) MaskTree.empty)))) (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 898437133) MaskTree.empty) (MaskTree.node (MaskTree.leaf
  894537763) MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.leaf 898207779) MaskTree.empty) (MaskTree.node
  (MaskTree.leaf 896143425) MaskTree.empty))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf
  898437155) MaskTree.empty) (MaskTree.node (MaskTree.leaf 896602177) MaskTree.empty)) (MaskTree.node (MaskTree.node
  (MaskTree.leaf 898437185) MaskTree.empty) (MaskTree.node (MaskTree.leaf 898437206) MaskTree.empty))))))
  ) (StepTree.leaf (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.leaf 380735589) (MaskTree.leaf 680354380)) (MaskTree.node (MaskTree.leaf 739816524)
  MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.leaf 750826572) MaskTree.empty) (MaskTree.node
  (MaskTree.leaf 750826598) MaskTree.empty))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf
  751055948) MaskTree.empty) (MaskTree.node (MaskTree.leaf 751055974) MaskTree.empty)) (MaskTree.node (MaskTree.node
  (MaskTree.leaf 741880934) MaskTree.empty) (MaskTree.node (MaskTree.leaf 751055977) MaskTree.empty)))) (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 780993100) (MaskTree.leaf 780993126))
  MaskTree.empty) MaskTree.empty) MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.leaf 780996684) (MaskTree.leaf 780996710)) MaskTree.empty) MaskTree.empty)
  MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 697131110) (MaskTree.leaf
  780996713)) MaskTree.empty) MaskTree.empty) MaskTree.empty))))) (StepTree.node (StepTree.leaf (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 648876067) (MaskTree.leaf
  514920513)) (MaskTree.node (MaskTree.leaf 420112910) (MaskTree.leaf 540718081))) (MaskTree.node (MaskTree.node
  (MaskTree.leaf 673924614) (MaskTree.leaf 112304708)) (MaskTree.node (MaskTree.leaf 286906390) (MaskTree.leaf
  272287250)))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 627630172) MaskTree.empty) (MaskTree.node
  (MaskTree.leaf 286938626) MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.leaf 272057883)
  MaskTree.empty) (MaskTree.node (MaskTree.leaf 286938648) MaskTree.empty)))) (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.leaf 648872484) MaskTree.empty) MaskTree.empty) (MaskTree.node
  (MaskTree.node (MaskTree.leaf 236017248) MaskTree.empty) MaskTree.empty)) (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.leaf 235558500) MaskTree.empty) MaskTree.empty) (MaskTree.node (MaskTree.node
  (MaskTree.leaf 147768391) MaskTree.empty) MaskTree.empty)))) (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.leaf 648876068) MaskTree.empty) MaskTree.empty) (MaskTree.node
  (MaskTree.node (MaskTree.leaf 236010080) MaskTree.empty) MaskTree.empty)) (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.leaf 235551332) MaskTree.empty) MaskTree.empty) (MaskTree.node (MaskTree.node
  (MaskTree.leaf 147761223) MaskTree.empty) MaskTree.empty))) (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.leaf 780996646) MaskTree.empty) MaskTree.empty) (MaskTree.node (MaskTree.node
  (MaskTree.leaf 147675234) MaskTree.empty) MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.leaf 147506762) MaskTree.empty) MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.leaf
  30815273) MaskTree.empty) MaskTree.empty)))))) StepTree.empty)) (StepTree.node (StepTree.node (StepTree.leaf
  (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf
  514920467) (MaskTree.leaf 514920490)) (MaskTree.node (MaskTree.leaf 500211754) (MaskTree.leaf 689583124
  ))) (MaskTree.node (MaskTree.node (MaskTree.leaf 496534570) (MaskTree.leaf 700589588)) (MaskTree.node (MaskTree.leaf
  773932564) (MaskTree.leaf 773932635)))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf
  447942698) MaskTree.empty) (MaskTree.node (MaskTree.leaf 725107732) MaskTree.empty)) (MaskTree.node (MaskTree.node
  (MaskTree.leaf 734275604) MaskTree.empty) (MaskTree.node (MaskTree.leaf 734275675) MaskTree.empty)))) (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 491839530) (MaskTree.leaf 695862292))
  MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.leaf 778373140) (MaskTree.leaf 778373211))
  MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 746095636) MaskTree.empty)
  MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.leaf 746095707) MaskTree.empty) MaskTree.empty)
  ))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 495488042
  ) (MaskTree.leaf 701374484)) (MaskTree.node (MaskTree.leaf 774717460) (MaskTree.leaf 774717531)))
  MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 751607828) MaskTree.empty)
  (MaskTree.node (MaskTree.leaf 751607899) MaskTree.empty)) MaskTree.empty)) (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.leaf 780996628) (MaskTree.leaf 780996699)) MaskTree.empty)
  MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 714018907) MaskTree.empty)
  MaskTree.empty) MaskTree.empty))))) StepTree.empty) (StepTree.node (StepTree.leaf (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 648876089) (MaskTree.leaf
  648876114)) (MaskTree.node (MaskTree.leaf 246521933) (MaskTree.leaf 112304721))) (MaskTree.node (MaskTree.node
  (MaskTree.leaf 648127029) MaskTree.empty) (MaskTree.node (MaskTree.leaf 772122682) MaskTree.empty))) (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.leaf 648815157) MaskTree.empty) (MaskTree.node (MaskTree.leaf
  772581434) MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.leaf 145875974) MaskTree.empty) (MaskTree.node
  (MaskTree.leaf 22428694) MaskTree.empty)))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.leaf 648872501) MaskTree.empty) (MaskTree.node (MaskTree.leaf 772610106) MaskTree.empty)) (MaskTree.node
  (MaskTree.node (MaskTree.leaf 145961990) MaskTree.empty) (MaskTree.node (MaskTree.leaf 22400022)
  MaskTree.empty))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 146420742) MaskTree.empty
  ) (MaskTree.node (MaskTree.leaf 21941270) MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.leaf
  148255767) MaskTree.empty) (MaskTree.node (MaskTree.leaf 28421207) MaskTree.empty))))) (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 236038733) (MaskTree.leaf 103918161))
  MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.leaf 780509242) MaskTree.empty) MaskTree.empty)
  ) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 780967994) MaskTree.empty) MaskTree.empty
  ) (MaskTree.node (MaskTree.node (MaskTree.leaf 30815254) MaskTree.empty) MaskTree.empty))) (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 780996666) MaskTree.empty) MaskTree.empty)
  (MaskTree.node (MaskTree.node (MaskTree.leaf 30786582) MaskTree.empty) MaskTree.empty)) (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.leaf 30327830) MaskTree.empty) MaskTree.empty) (MaskTree.node (MaskTree.node
  (MaskTree.leaf 30517847) MaskTree.empty) MaskTree.empty)))))) StepTree.empty)))) (StepTree.node (StepTree.node
  (StepTree.node (StepTree.node (StepTree.leaf (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.leaf 898437121) (MaskTree.leaf 898437207)) (MaskTree.node (MaskTree.leaf
  894537746) (MaskTree.leaf 894537818))) (MaskTree.node (MaskTree.node (MaskTree.leaf 898207762) (MaskTree.leaf
  898207834)) (MaskTree.node (MaskTree.leaf 896143401) (MaskTree.leaf 896143454)))) (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.leaf 898437138) (MaskTree.leaf 898437210)) (MaskTree.node (MaskTree.leaf
  896602153) (MaskTree.leaf 896602206))) (MaskTree.node (MaskTree.node (MaskTree.leaf 898437161) (MaskTree.leaf
  898437214)) (MaskTree.node (MaskTree.leaf 898437196) (MaskTree.leaf 898437222))))) (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.leaf 898437128) (MaskTree.leaf 898437209)) MaskTree.empty)
  MaskTree.empty) MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.leaf 898437124) MaskTree.empty) MaskTree.empty) MaskTree.empty) MaskTree.empty) (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 898437131) MaskTree.empty) MaskTree.empty)
  MaskTree.empty) MaskTree.empty)))) (StepTree.leaf (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.leaf 648876127) (MaskTree.leaf 648876135)) (MaskTree.node (MaskTree.leaf
  633615463) MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.leaf 148255799) MaskTree.empty) (MaskTree.node
  (MaskTree.leaf 148255810) MaskTree.empty))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf
  148026423) MaskTree.empty) (MaskTree.node (MaskTree.leaf 148026434) MaskTree.empty)) (MaskTree.node (MaskTree.node
  (MaskTree.leaf 148255800) MaskTree.empty) (MaskTree.node (MaskTree.leaf 148255811) MaskTree.empty)))) (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 235755575) (MaskTree.leaf 235755586))
  MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.leaf 30815291) MaskTree.empty) MaskTree.empty))
  (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 30585915) MaskTree.empty) MaskTree.empty) (MaskTree.node
  (MaskTree.node (MaskTree.leaf 139840536) MaskTree.empty) MaskTree.empty)))) (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 235751991) (MaskTree.leaf 235752002))
  MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.leaf 30811707) MaskTree.empty) MaskTree.empty))
  (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 30582331) MaskTree.empty) MaskTree.empty) (MaskTree.node
  (MaskTree.node (MaskTree.leaf 139847704) MaskTree.empty) MaskTree.empty))) (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.leaf 235755576) (MaskTree.leaf 235755587)) MaskTree.empty) (MaskTree.node
  (MaskTree.node (MaskTree.leaf 169039384) MaskTree.empty) MaskTree.empty)) (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.leaf 169498136) MaskTree.empty) MaskTree.empty) (MaskTree.node (MaskTree.node
  (MaskTree.leaf 169498143) MaskTree.empty) MaskTree.empty))))))) (StepTree.node (StepTree.leaf (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 648876065) (MaskTree.leaf
  514920511)) (MaskTree.node (MaskTree.leaf 246521910) (MaskTree.leaf 246521921))) (MaskTree.node (MaskTree.node
  (MaskTree.leaf 780509237) (MaskTree.leaf 244686912)) (MaskTree.node (MaskTree.leaf 112304698) (MaskTree.leaf
  112304706)))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 780967970) MaskTree.empty) (MaskTree.node
  (MaskTree.leaf 112075336) MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.leaf 139639834)
  MaskTree.empty) (MaskTree.node (MaskTree.leaf 673921112) MaskTree.empty)))) (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.leaf 780996642) MaskTree.empty) (MaskTree.node (MaskTree.leaf
  112017992) MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.leaf 139582490) MaskTree.empty) (MaskTree.node
  (MaskTree.leaf 673835096) MaskTree.empty))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf
  495649372) MaskTree.empty) (MaskTree.node (MaskTree.leaf 144356354) MaskTree.empty)) (MaskTree.node (MaskTree.node
  (MaskTree.leaf 147768342) MaskTree.empty) (MaskTree.node (MaskTree.leaf 147768350) MaskTree.empty)))))
  (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 236038751)
  MaskTree.empty) MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.leaf 780509239) MaskTree.empty)
  MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 780967972) MaskTree.empty)
  MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.leaf 139639845) MaskTree.empty) MaskTree.empty)
  )) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 780996644) MaskTree.empty
  ) MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.leaf 139582501) MaskTree.empty)
  MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 139381798) MaskTree.empty)
  MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.leaf 30815250) MaskTree.empty) MaskTree.empty))
  )))) StepTree.empty)) (StepTree.node (StepTree.node (StepTree.leaf (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 380735504) (MaskTree.leaf 380735527)) (MaskTree.node
  (MaskTree.leaf 366055463) (MaskTree.leaf 861278257))) (MaskTree.node (MaskTree.node (MaskTree.leaf
  362385447) (MaskTree.leaf 866783281)) (MaskTree.node (MaskTree.leaf 896143409) (MaskTree.leaf 208330854
  )))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 361697319) (MaskTree.leaf 867242033))
  (MaskTree.node (MaskTree.leaf 896602161) (MaskTree.leaf 209018982))) (MaskTree.node (MaskTree.node (MaskTree.leaf
  898437169) (MaskTree.leaf 212688998)) (MaskTree.node (MaskTree.leaf 227369062) (MaskTree.leaf 898437225
  ))))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 780993035)
  MaskTree.empty) MaskTree.empty) MaskTree.empty) MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.leaf 780996619) MaskTree.empty) MaskTree.empty) MaskTree.empty)
  MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 898437137)
  MaskTree.empty) MaskTree.empty) MaskTree.empty) MaskTree.empty)))) StepTree.empty) (StepTree.node (StepTree.leaf
  (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf
  380735562) (MaskTree.leaf 425091171)) (MaskTree.node (MaskTree.leaf 439900259) (MaskTree.leaf 574117473
  ))) (MaskTree.node (MaskTree.node (MaskTree.leaf 750826537) MaskTree.empty) (MaskTree.node (MaskTree.leaf
  750826590) MaskTree.empty))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 751055913)
  MaskTree.empty) (MaskTree.node (MaskTree.leaf 751055966) MaskTree.empty)) (MaskTree.node (MaskTree.node
  (MaskTree.leaf 751055921) MaskTree.empty) (MaskTree.node (MaskTree.leaf 624440422) MaskTree.empty)))) (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 780993065) (MaskTree.leaf 780993118))
  MaskTree.empty) MaskTree.empty) MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.leaf 780996649) (MaskTree.leaf 780996702)) MaskTree.empty) MaskTree.empty)
  MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 780996657) (MaskTree.leaf
  565010534)) MaskTree.empty) MaskTree.empty) MaskTree.empty)))) StepTree.empty))) (StepTree.node (StepTree.node
  (StepTree.node (StepTree.leaf (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.leaf 514920460) (MaskTree.leaf 380735522)) (MaskTree.node (MaskTree.leaf
  366055453) (MaskTree.leaf 896598620))) (MaskTree.node (MaskTree.node (MaskTree.leaf 362381853) (MaskTree.leaf
  898437212)) (MaskTree.node (MaskTree.leaf 898437193) (MaskTree.leaf 898437220)))) (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.leaf 898437140) (MaskTree.leaf 898437211)) (MaskTree.node (MaskTree.leaf
  896598573) (MaskTree.leaf 896598624))) (MaskTree.node (MaskTree.node (MaskTree.leaf 898437165) (MaskTree.leaf
  898437216)) (MaskTree.node (MaskTree.leaf 898437198) (MaskTree.leaf 898437224))))) (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.leaf 407267894) MaskTree.empty) MaskTree.empty) (MaskTree.node
  (MaskTree.node (MaskTree.leaf 557967944) MaskTree.empty) MaskTree.empty)) (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.leaf 896598554) MaskTree.empty) MaskTree.empty) (MaskTree.node (MaskTree.node
  (MaskTree.leaf 898437179) MaskTree.empty) MaskTree.empty)))) (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.leaf 405429302) MaskTree.empty) (MaskTree.node (MaskTree.leaf
  554294344) MaskTree.empty)) MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf
  898437146) MaskTree.empty) (MaskTree.node (MaskTree.leaf 896598587) MaskTree.empty)) MaskTree.empty)) (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 898437134) MaskTree.empty) MaskTree.empty)
  MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 898437157) MaskTree.empty)
  MaskTree.empty) MaskTree.empty))))) StepTree.empty) (StepTree.node (StepTree.leaf (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 514920486) (MaskTree.leaf
  514920515)) (MaskTree.node (MaskTree.leaf 286906466) (MaskTree.leaf 540718121))) (MaskTree.node (MaskTree.node
  (MaskTree.leaf 297916514) (MaskTree.leaf 549893161)) (MaskTree.node (MaskTree.leaf 297916515) (MaskTree.leaf
  549893196)))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 330502192) MaskTree.empty) (MaskTree.node
  (MaskTree.leaf 540628573) MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.leaf 549803613)
  MaskTree.empty) (MaskTree.node (MaskTree.leaf 297948769) MaskTree.empty)))) (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.leaf 714015250) MaskTree.empty) MaskTree.empty) MaskTree.empty)
  (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 714015322) MaskTree.empty) MaskTree.empty)
  MaskTree.empty))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf
  714018834) MaskTree.empty) MaskTree.empty) MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.leaf 714018906) MaskTree.empty) MaskTree.empty) MaskTree.empty)) (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.leaf 780996647) MaskTree.empty) MaskTree.empty) MaskTree.empty)
  (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 447942705) MaskTree.empty) MaskTree.empty)
  MaskTree.empty))))) StepTree.empty)) (StepTree.node (StepTree.node (StepTree.leaf (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 514920473) (MaskTree.leaf
  514920501)) (MaskTree.node (MaskTree.leaf 500211756) (MaskTree.leaf 673827866))) (MaskTree.node (MaskTree.node
  (MaskTree.leaf 432155156) (MaskTree.leaf 547825158)) (MaskTree.node (MaskTree.leaf 432155181) (MaskTree.leaf
  773932640)))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 634167316) MaskTree.empty) (MaskTree.node
  (MaskTree.leaf 500179501) MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.leaf 898437171)
  MaskTree.empty) (MaskTree.node (MaskTree.leaf 892158012) MaskTree.empty)))) (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.leaf 491839532) (MaskTree.leaf 680107034)) MaskTree.empty) (MaskTree.node
  (MaskTree.node (MaskTree.leaf 780211757) (MaskTree.leaf 780211808)) MaskTree.empty)) (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.leaf 491807277) MaskTree.empty) MaskTree.empty) (MaskTree.node (MaskTree.node
  (MaskTree.leaf 898437180) MaskTree.empty) MaskTree.empty)))) (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.leaf 413801525) MaskTree.empty) (MaskTree.node (MaskTree.leaf
  774717466) MaskTree.empty)) MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf
  599302150) MaskTree.empty) (MaskTree.node (MaskTree.leaf 724061280) MaskTree.empty)) MaskTree.empty)) (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 780996634) MaskTree.empty) MaskTree.empty)
  MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 730340448) MaskTree.empty)
  MaskTree.empty) MaskTree.empty))))) StepTree.empty) (StepTree.node (StepTree.leaf (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 780996670) (MaskTree.leaf
  648876116)) (MaskTree.node (MaskTree.leaf 772907602) (MaskTree.leaf 112304725))) (MaskTree.node (MaskTree.node
  (MaskTree.leaf 780247615) MaskTree.empty) (MaskTree.node (MaskTree.leaf 773993553) MaskTree.empty))) (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.leaf 780935743) MaskTree.empty) (MaskTree.node (MaskTree.leaf
  774911057) MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.leaf 780416065) MaskTree.empty) (MaskTree.node
  (MaskTree.leaf 141976581) MaskTree.empty)))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.leaf 780993087) MaskTree.empty) (MaskTree.node (MaskTree.leaf 774997073) MaskTree.empty)) (MaskTree.node
  (MaskTree.node (MaskTree.leaf 780502081) MaskTree.empty) (MaskTree.node (MaskTree.leaf 142033925)
  MaskTree.empty))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 780960833) MaskTree.empty
  ) (MaskTree.node (MaskTree.leaf 142263301) MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.leaf
  147958273) MaskTree.empty) (MaskTree.node (MaskTree.leaf 147958280) MaskTree.empty))))) (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 780996671) MaskTree.empty) (MaskTree.node
  (MaskTree.leaf 775004241) MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.leaf 780509249)
  MaskTree.empty) (MaskTree.node (MaskTree.leaf 142026757) MaskTree.empty))) (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.leaf 780968001) MaskTree.empty) (MaskTree.node (MaskTree.leaf 142256133)
  MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.leaf 147969025) MaskTree.empty) (MaskTree.node
  (MaskTree.leaf 147969032) MaskTree.empty)))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.leaf 780996673) MaskTree.empty) (MaskTree.node (MaskTree.leaf 142170117) MaskTree.empty)) (MaskTree.node
  (MaskTree.node (MaskTree.leaf 148026369) MaskTree.empty) (MaskTree.node (MaskTree.leaf 148026376)
  MaskTree.empty))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 148255745) MaskTree.empty
  ) (MaskTree.node (MaskTree.leaf 148255752) MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.leaf
  140166672) MaskTree.empty) (MaskTree.node (MaskTree.leaf 28980235) MaskTree.empty))))))) StepTree.empty
  ))))) (StepTree.node (StepTree.node (StepTree.node (StepTree.node (StepTree.node (StepTree.leaf (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 780996611) (MaskTree.leaf
  246521865)) (MaskTree.node (MaskTree.leaf 892444679) (MaskTree.leaf 112304650))) (MaskTree.node (MaskTree.node
  (MaskTree.leaf 897949703) (MaskTree.leaf 110469642)) (MaskTree.node (MaskTree.leaf 893792284) (MaskTree.leaf
  809908769)))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 898408455) (MaskTree.leaf
  110010890)) (MaskTree.node (MaskTree.leaf 894480412) (MaskTree.leaf 810596897))) (MaskTree.node (MaskTree.node
  (MaskTree.leaf 898150428) (MaskTree.leaf 814266913)) (MaskTree.node (MaskTree.leaf 896057401) (MaskTree.leaf
  812173887))))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 898437127) (MaskTree.leaf
  109924874)) (MaskTree.node (MaskTree.leaf 894537756) (MaskTree.leaf 810654241))) (MaskTree.node (MaskTree.node
  (MaskTree.leaf 898207772) (MaskTree.leaf 814324257)) (MaskTree.node (MaskTree.leaf 896143417) (MaskTree.leaf
  812259903)))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 898437148) (MaskTree.leaf
  814553633)) (MaskTree.node (MaskTree.leaf 896602169) (MaskTree.leaf 812718655))) (MaskTree.node (MaskTree.node
  (MaskTree.leaf 898437177) (MaskTree.leaf 814553663)) (MaskTree.node (MaskTree.leaf 898437202) (MaskTree.leaf
  814553685)))))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf
  145861641) MaskTree.empty) (MaskTree.node (MaskTree.leaf 892444682) MaskTree.empty)) (MaskTree.node (MaskTree.node
  (MaskTree.leaf 897949706) MaskTree.empty) (MaskTree.node (MaskTree.leaf 893792289) MaskTree.empty))) (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.leaf 898408458) MaskTree.empty) (MaskTree.node (MaskTree.leaf
  894480417) MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.leaf 898150433) MaskTree.empty) (MaskTree.node
  (MaskTree.leaf 896057407) MaskTree.empty)))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.leaf 898437130) MaskTree.empty) (MaskTree.node (MaskTree.leaf 894537761) MaskTree.empty)) (MaskTree.node
  (MaskTree.node (MaskTree.leaf 898207777) MaskTree.empty) (MaskTree.node (MaskTree.leaf 896143423)
  MaskTree.empty))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 898437153) MaskTree.empty
  ) (MaskTree.node (MaskTree.leaf 896602175) MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.leaf
  898437183) MaskTree.empty) (MaskTree.node (MaskTree.leaf 898437205) MaskTree.empty))))))) (StepTree.leaf
  (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf
  380735580) (MaskTree.leaf 380735584)) (MaskTree.node (MaskTree.leaf 450003524) MaskTree.empty)) (MaskTree.node
  (MaskTree.node (MaskTree.leaf 738780699) (MaskTree.leaf 505498173)) (MaskTree.node (MaskTree.leaf
  433463365) MaskTree.empty))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 488155158)
  MaskTree.empty) (MaskTree.node (MaskTree.leaf 588829783) MaskTree.empty)) (MaskTree.node (MaskTree.node
  (MaskTree.leaf 488155183) MaskTree.empty) (MaskTree.node (MaskTree.leaf 337172058) MaskTree.empty)))) (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 487123000) (MaskTree.leaf 680336455))
  MaskTree.empty) MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 622372376)
  MaskTree.empty) MaskTree.empty) MaskTree.empty))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.leaf 280075360) (MaskTree.leaf 694837296)) MaskTree.empty) (MaskTree.node (MaskTree.node
  (MaskTree.leaf 583184957) (MaskTree.leaf 219358813)) MaskTree.empty)) MaskTree.empty) (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.leaf 780996679) (MaskTree.leaf 780996707)) MaskTree.empty)
  MaskTree.empty) MaskTree.empty))))) (StepTree.node (StepTree.leaf (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 780996640) (MaskTree.leaf 514920510)) (MaskTree.node
  (MaskTree.leaf 772907577) (MaskTree.leaf 112304703))) (MaskTree.node (MaskTree.node (MaskTree.leaf
  780247609) (MaskTree.leaf 110469695)) (MaskTree.node (MaskTree.leaf 773993549) (MaskTree.leaf 773993575
  )))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 780935713) MaskTree.empty) (MaskTree.node
  (MaskTree.leaf 774911030) MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.leaf 780416054)
  MaskTree.empty) (MaskTree.node (MaskTree.leaf 898376267) MaskTree.empty)))) (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.leaf 780993057) MaskTree.empty) (MaskTree.node (MaskTree.leaf
  774997046) MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.leaf 780502070) MaskTree.empty) (MaskTree.node
  (MaskTree.leaf 898433611) MaskTree.empty))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf
  780960803) MaskTree.empty) (MaskTree.node (MaskTree.leaf 143349262) MaskTree.empty)) (MaskTree.node (MaskTree.node
  (MaskTree.leaf 139679246) MaskTree.empty) (MaskTree.node (MaskTree.leaf 30066181) MaskTree.empty))))) (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 780996641) MaskTree.empty) (MaskTree.node
  (MaskTree.leaf 775004214) MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.leaf 780509238)
  MaskTree.empty) (MaskTree.node (MaskTree.leaf 898437195) MaskTree.empty))) (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.leaf 780967971) MaskTree.empty) (MaskTree.node (MaskTree.leaf 143342094)
  MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.leaf 139672078) MaskTree.empty) (MaskTree.node
  (MaskTree.leaf 30062597) MaskTree.empty)))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.leaf 780996643) MaskTree.empty) (MaskTree.node (MaskTree.leaf 143256078) MaskTree.empty)) (MaskTree.node
  (MaskTree.node (MaskTree.leaf 139586062) MaskTree.empty) (MaskTree.node (MaskTree.leaf 30005253)
  MaskTree.empty))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 141252623) MaskTree.empty
  ) (MaskTree.node (MaskTree.leaf 28980225) MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.leaf
  30815233) MaskTree.empty) (MaskTree.node (MaskTree.leaf 30815236) MaskTree.empty))))))) StepTree.empty)
  ) (StepTree.node (StepTree.node (StepTree.leaf (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.leaf 514920463) (MaskTree.leaf 380735526)) (MaskTree.node (MaskTree.leaf
  366055462) (MaskTree.leaf 880087114))) (MaskTree.node (MaskTree.node (MaskTree.leaf 362385446) (MaskTree.leaf
  883757130)) (MaskTree.node (MaskTree.leaf 898437194) (MaskTree.leaf 898437221)))) (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.leaf 898437143) (MaskTree.leaf 867242032)) (MaskTree.node (MaskTree.leaf
  896602160) (MaskTree.leaf 227139683))) (MaskTree.node (MaskTree.node (MaskTree.leaf 898437168) (MaskTree.leaf
  223469667)) (MaskTree.node (MaskTree.leaf 179429475) (MaskTree.leaf 74113612))))) (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.leaf 745210369) MaskTree.empty) MaskTree.empty) MaskTree.empty)
  (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 745210455) MaskTree.empty) MaskTree.empty)
  MaskTree.empty))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf
  745213953) MaskTree.empty) MaskTree.empty) MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.leaf 745214039) MaskTree.empty) MaskTree.empty) MaskTree.empty)) (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.leaf 898437136) MaskTree.empty) MaskTree.empty) MaskTree.empty)
  (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 898437159) MaskTree.empty) MaskTree.empty)
  MaskTree.empty))))) StepTree.empty) (StepTree.node (StepTree.leaf (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 380735561) (MaskTree.leaf 380735566)) (MaskTree.node
  (MaskTree.leaf 365184590) (MaskTree.leaf 380735568))) (MaskTree.node (MaskTree.node (MaskTree.leaf
  337164878) MaskTree.empty) (MaskTree.node (MaskTree.leaf 721896495) MaskTree.empty))) (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.leaf 336025166) MaskTree.empty) (MaskTree.node (MaskTree.leaf 723036207)
  MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.leaf 751055919) MaskTree.empty) (MaskTree.node
  (MaskTree.leaf 633615439) MaskTree.empty)))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.leaf 277799502) (MaskTree.leaf 678501423)) MaskTree.empty) MaskTree.empty) (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.leaf 336025168) MaskTree.empty) MaskTree.empty) MaskTree.empty))) (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 278240334) (MaskTree.leaf
  678060591)) MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.leaf 337164880) MaskTree.empty)
  MaskTree.empty)) MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf
  780996655) (MaskTree.leaf 648876111)) MaskTree.empty) MaskTree.empty) MaskTree.empty)))) StepTree.empty
  ))) (StepTree.node (StepTree.node (StepTree.node (StepTree.leaf (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 648876042) (MaskTree.leaf 380735521)) (MaskTree.node
  (MaskTree.leaf 554523660) (MaskTree.leaf 246521891))) (MaskTree.node (MaskTree.node (MaskTree.leaf
  780509209) (MaskTree.leaf 244686882)) (MaskTree.node (MaskTree.leaf 112304669) (MaskTree.leaf 112304676
  )))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 780967961) (MaskTree.leaf 244228130))
  (MaskTree.node (MaskTree.leaf 112075293) (MaskTree.leaf 112075300))) (MaskTree.node (MaskTree.node (MaskTree.leaf
  898437164) (MaskTree.leaf 808274487)) (MaskTree.node (MaskTree.leaf 808274490) (MaskTree.leaf 808274498
  ))))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 780996620)
  MaskTree.empty) (MaskTree.node (MaskTree.leaf 898437190) MaskTree.empty)) (MaskTree.node (MaskTree.node
  (MaskTree.leaf 898207773) MaskTree.empty) (MaskTree.node (MaskTree.leaf 898207816) MaskTree.empty))) (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.leaf 898437149) MaskTree.empty) (MaskTree.node (MaskTree.leaf
  898437192) MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.leaf 898437178) MaskTree.empty) (MaskTree.node
  (MaskTree.leaf 898437203) MaskTree.empty))))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.leaf 271703073) MaskTree.empty) MaskTree.empty) (MaskTree.node (MaskTree.node
  (MaskTree.leaf 139840546) MaskTree.empty) MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.leaf 139381794) MaskTree.empty) MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.leaf
  898437175) MaskTree.empty) MaskTree.empty))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.leaf 139582499) MaskTree.empty) MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.leaf
  898207780) MaskTree.empty) MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf
  898437156) MaskTree.empty) MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.leaf 898437186)
  MaskTree.empty) MaskTree.empty)))))) (StepTree.leaf (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.leaf 780996692) (MaskTree.leaf 780996714)) (MaskTree.node (MaskTree.leaf
  772907605) MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.leaf 780247637) MaskTree.empty) (MaskTree.node
  (MaskTree.leaf 773993558) MaskTree.empty))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf
  780935765) MaskTree.empty) (MaskTree.node (MaskTree.leaf 774911062) MaskTree.empty)) (MaskTree.node (MaskTree.node
  (MaskTree.leaf 780416086) MaskTree.empty) (MaskTree.node (MaskTree.leaf 143485444) MaskTree.empty)))) (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 780993109) MaskTree.empty) (MaskTree.node (MaskTree.leaf
  774997078) MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.leaf 780502102) MaskTree.empty) (MaskTree.node
  (MaskTree.leaf 143600132) MaskTree.empty))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf
  780960854) MaskTree.empty) (MaskTree.node (MaskTree.leaf 144288260) MaskTree.empty)) (MaskTree.node (MaskTree.node
  (MaskTree.leaf 147958276) MaskTree.empty) (MaskTree.node (MaskTree.leaf 147958283) MaskTree.empty)))))
  (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 780996693)
  MaskTree.empty) (MaskTree.node (MaskTree.leaf 775004246) MaskTree.empty)) (MaskTree.node (MaskTree.node
  (MaskTree.leaf 780509270) MaskTree.empty) (MaskTree.node (MaskTree.leaf 143610884) MaskTree.empty))) (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.leaf 780968022) MaskTree.empty) (MaskTree.node (MaskTree.leaf
  144299012) MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.leaf 147969028) MaskTree.empty) (MaskTree.node
  (MaskTree.leaf 147969035) MaskTree.empty)))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.leaf 780996694) MaskTree.empty) (MaskTree.node (MaskTree.leaf 144356356) MaskTree.empty)) (MaskTree.node
  (MaskTree.node (MaskTree.leaf 148026372) MaskTree.empty) (MaskTree.node (MaskTree.leaf 148026379)
  MaskTree.empty))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 148255748) MaskTree.empty
  ) (MaskTree.node (MaskTree.leaf 148255755) MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.leaf
  146420747) MaskTree.empty) (MaskTree.node (MaskTree.leaf 148255761) MaskTree.empty)))))))) (StepTree.node
  (StepTree.leaf (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.leaf 514920484) (MaskTree.leaf 514920514)) (MaskTree.node (MaskTree.leaf 420109349) (MaskTree.leaf
  540718098))) (MaskTree.node (MaskTree.node (MaskTree.leaf 637876832) (MaskTree.leaf 637876840)) (MaskTree.node
  (MaskTree.leaf 286906439) (MaskTree.leaf 406504489)))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf
  627608672) MaskTree.empty) (MaskTree.node (MaskTree.leaf 286938664) MaskTree.empty)) (MaskTree.node (MaskTree.node
  (MaskTree.leaf 112304701) MaskTree.empty) (MaskTree.node (MaskTree.leaf 175530034) MaskTree.empty)))) (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 648876069) MaskTree.empty) MaskTree.empty)
  (MaskTree.node (MaskTree.node (MaskTree.leaf 598413352) MaskTree.empty) MaskTree.empty)) (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.leaf 347013703) MaskTree.empty) MaskTree.empty) (MaskTree.node
  (MaskTree.node (MaskTree.leaf 330498610) MaskTree.empty) MaskTree.empty)))) (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 405429314) MaskTree.empty) MaskTree.empty)
  MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 627608680) MaskTree.empty)
  MaskTree.empty) MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf
  578228242) MaskTree.empty) MaskTree.empty) MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.leaf 446107689) MaskTree.empty) MaskTree.empty) MaskTree.empty))))) StepTree.empty)) (StepTree.node
  (StepTree.node (StepTree.leaf (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.leaf 514920469) (MaskTree.leaf 514920494)) (MaskTree.node (MaskTree.leaf
  889538054) (MaskTree.leaf 839304731))) (MaskTree.node (MaskTree.node (MaskTree.leaf 891373062) (MaskTree.leaf
  841139739)) (MaskTree.node (MaskTree.leaf 773932567) (MaskTree.leaf 505501744)))) (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.leaf 447942702) MaskTree.empty) (MaskTree.node (MaskTree.leaf 889538075)
  MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.leaf 891373083) MaskTree.empty) (MaskTree.node
  (MaskTree.leaf 438523952) MaskTree.empty)))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.leaf 898433542) (MaskTree.leaf 848200219)) MaskTree.empty) MaskTree.empty) (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.leaf 898433563) MaskTree.empty) MaskTree.empty) MaskTree.empty))) (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 898437126) (MaskTree.leaf
  848203803)) MaskTree.empty) MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf
  898437147) MaskTree.empty) MaskTree.empty) MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.leaf 780996631) (MaskTree.leaf 514920496)) MaskTree.empty) MaskTree.empty) (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.leaf 447942704) MaskTree.empty) MaskTree.empty) MaskTree.empty)
  )))) StepTree.empty) (StepTree.node (StepTree.leaf (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.leaf 514920520) (MaskTree.leaf 514920531)) (MaskTree.node (MaskTree.leaf
  486893656) (MaskTree.leaf 689554462))) (MaskTree.node (MaskTree.node (MaskTree.leaf 286938683)
  MaskTree.empty) (MaskTree.node (MaskTree.leaf 706954776) MaskTree.empty))) (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.leaf 648847420) MaskTree.empty) (MaskTree.node (MaskTree.leaf 246292560)
  MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.leaf 772094013) MaskTree.empty) (MaskTree.node
  (MaskTree.leaf 438520370) MaskTree.empty)))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.leaf 648876091) MaskTree.empty) MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.leaf
  726075432) MaskTree.empty) MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf
  780996669) MaskTree.empty) MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.leaf 730010717)
  MaskTree.empty) MaskTree.empty)))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.leaf 496570456) (MaskTree.leaf 693231646)) MaskTree.empty) MaskTree.empty) (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.leaf 235551312) MaskTree.empty) MaskTree.empty) MaskTree.empty)) (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 712180248) MaskTree.empty) MaskTree.empty)
  MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 447939122) MaskTree.empty)
  MaskTree.empty) MaskTree.empty))))) StepTree.empty)))) (StepTree.node (StepTree.node (StepTree.node (StepTree.node
  (StepTree.leaf (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.leaf 648876039) (MaskTree.leaf 380735516)) (MaskTree.node (MaskTree.leaf 366051868) (MaskTree.leaf
  822958092))) (MaskTree.node (MaskTree.node (MaskTree.leaf 898207763) (MaskTree.leaf 112304665)) (MaskTree.node
  (MaskTree.leaf 97621017) (MaskTree.leaf 822728738)))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf
  898437139) (MaskTree.leaf 112075289)) (MaskTree.node (MaskTree.leaf 97391641) (MaskTree.leaf 822958114)
  )) (MaskTree.node (MaskTree.node (MaskTree.leaf 898437162) (MaskTree.leaf 816661045)) (MaskTree.node (MaskTree.leaf
  890050613) (MaskTree.leaf 822958144))))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf
  296869916) MaskTree.empty) (MaskTree.node (MaskTree.leaf 875366924) MaskTree.empty)) (MaskTree.node (MaskTree.node
  (MaskTree.leaf 883524121) MaskTree.empty) (MaskTree.node (MaskTree.leaf 875137570) MaskTree.empty))) (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.leaf 883753497) MaskTree.empty) (MaskTree.node (MaskTree.leaf
  875366946) MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.leaf 883753525) MaskTree.empty) (MaskTree.node
  (MaskTree.leaf 875366976) MaskTree.empty))))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.leaf 355568668) (MaskTree.leaf 831344652)) MaskTree.empty) (MaskTree.node (MaskTree.node
  (MaskTree.leaf 898207769) (MaskTree.leaf 831115298)) MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.leaf 898437145) (MaskTree.leaf 831344674)) MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.leaf
  898437173) (MaskTree.leaf 831344704)) MaskTree.empty))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.leaf 898437132) MaskTree.empty) MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.leaf
  898207778) MaskTree.empty) MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf
  898437154) MaskTree.empty) MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.leaf 898437184)
  MaskTree.empty) MaskTree.empty)))))) (StepTree.leaf (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.leaf 380735588) (MaskTree.leaf 380735592)) (MaskTree.node (MaskTree.leaf
  365184616) MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.leaf 470242375) MaskTree.empty) (MaskTree.node
  (MaskTree.leaf 570899034) MaskTree.empty))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf
  471378503) MaskTree.empty) (MaskTree.node (MaskTree.leaf 572053082) MaskTree.empty)) (MaskTree.node (MaskTree.node
  (MaskTree.leaf 751055951) MaskTree.empty) (MaskTree.node (MaskTree.leaf 437835870) MaskTree.empty)))) (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 412425287) (MaskTree.leaf 542022746))
  MaskTree.empty) MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 544545842)
  MaskTree.empty) MaskTree.empty) MaskTree.empty))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.leaf 411755079) (MaskTree.leaf 542499418)) MaskTree.empty) (MaskTree.node (MaskTree.node
  (MaskTree.leaf 543875634) MaskTree.empty) MaskTree.empty)) MaskTree.empty) (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.leaf 780996687) (MaskTree.leaf 408314462)) MaskTree.empty)
  MaskTree.empty) MaskTree.empty))))) (StepTree.node (StepTree.leaf (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 514920482) (MaskTree.leaf 514920512)) (MaskTree.node
  (MaskTree.leaf 539614234) (MaskTree.leaf 380735556))) (MaskTree.node (MaskTree.node (MaskTree.leaf
  541452826) (MaskTree.leaf 378896964)) (MaskTree.node (MaskTree.leaf 773932622) (MaskTree.leaf 773932648
  )))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 361697371) MaskTree.empty) (MaskTree.node
  (MaskTree.leaf 112304700) MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.leaf 110466108)
  MaskTree.empty) (MaskTree.node (MaskTree.leaf 898437200) MaskTree.empty)))) (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.leaf 407267895) MaskTree.empty) MaskTree.empty) (MaskTree.node
  (MaskTree.node (MaskTree.leaf 780211771) MaskTree.empty) MaskTree.empty)) (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.leaf 491807328) MaskTree.empty) MaskTree.empty) (MaskTree.node (MaskTree.node
  (MaskTree.leaf 148026408) MaskTree.empty) MaskTree.empty)))) (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.leaf 405429303) MaskTree.empty) (MaskTree.node (MaskTree.leaf
  772878907) MaskTree.empty)) MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf
  495459424) MaskTree.empty) (MaskTree.node (MaskTree.leaf 144352808) MaskTree.empty)) MaskTree.empty)) (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 780996645) MaskTree.empty) MaskTree.empty)
  MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 745214050) MaskTree.empty)
  MaskTree.empty) MaskTree.empty))))) StepTree.empty)) (StepTree.node (StepTree.node (StepTree.leaf (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 898437122) (MaskTree.leaf
  865407016)) (MaskTree.node (MaskTree.leaf 894304792) (MaskTree.leaf 861274674))) (MaskTree.node (MaskTree.node
  (MaskTree.leaf 898437160) (MaskTree.leaf 898437213)) (MaskTree.node (MaskTree.leaf 894304818) (MaskTree.leaf
  894304865)))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 898437144) (MaskTree.leaf
  865407026)) MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.leaf 898437170) (MaskTree.leaf
  898437217)) MaskTree.empty))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf
  500240414) MaskTree.empty) MaskTree.empty) MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.leaf 898437151) MaskTree.empty) MaskTree.empty) MaskTree.empty))) (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 491979294) MaskTree.empty) (MaskTree.node (MaskTree.leaf
  894304799) MaskTree.empty)) MaskTree.empty) MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.leaf 600477785) MaskTree.empty) MaskTree.empty) MaskTree.empty) MaskTree.empty
  )))) StepTree.empty) (StepTree.node (StepTree.leaf (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.leaf 648876086) (MaskTree.leaf 648876113)) (MaskTree.node (MaskTree.leaf
  380735563) (MaskTree.leaf 674838533))) (MaskTree.node (MaskTree.node (MaskTree.leaf 272222746)
  MaskTree.empty) (MaskTree.node (MaskTree.leaf 621100120) MaskTree.empty))) (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.leaf 271534618) MaskTree.empty) (MaskTree.node (MaskTree.leaf 621329496)
  MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.leaf 139582491) MaskTree.empty) (MaskTree.node
  (MaskTree.leaf 22407192) MaskTree.empty)))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.leaf 648872506) (MaskTree.leaf 648872531)) MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.leaf
  236017230) MaskTree.empty) MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf
  235558478) MaskTree.empty) MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.leaf 148255791)
  MaskTree.empty) MaskTree.empty)))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.leaf 648876087) MaskTree.empty) MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.leaf
  103631456) MaskTree.empty) MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf
  103402080) MaskTree.empty) MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.leaf 148252208)
  MaskTree.empty) MaskTree.empty))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf
  780996664) MaskTree.empty) MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.leaf 30779463)
  MaskTree.empty) MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 30320711)
  MaskTree.empty) MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.leaf 30528602) MaskTree.empty)
  MaskTree.empty)))))) StepTree.empty))) (StepTree.node (StepTree.node (StepTree.node (StepTree.leaf (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 648876045) (MaskTree.leaf
  380735523)) (MaskTree.node (MaskTree.leaf 366055459) (MaskTree.leaf 822958095))) (MaskTree.node (MaskTree.node
  (MaskTree.leaf 898207765) (MaskTree.leaf 225534044)) (MaskTree.node (MaskTree.leaf 196173916) (MaskTree.leaf
  822728742)))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 898437141) (MaskTree.leaf
  225075292)) (MaskTree.node (MaskTree.leaf 195715164) (MaskTree.leaf 822958118))) (MaskTree.node (MaskTree.node
  (MaskTree.leaf 898437166) (MaskTree.leaf 808278072)) (MaskTree.node (MaskTree.leaf 822958136) (MaskTree.leaf
  822958147))))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 286386723)
  MaskTree.empty) MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.leaf 236017244) MaskTree.empty)
  MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 235558492) MaskTree.empty)
  MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.leaf 898433592) MaskTree.empty) MaskTree.empty)
  ))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 286383139
  ) MaskTree.empty) MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.leaf 236010076)
  MaskTree.empty) MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 235551324)
  MaskTree.empty) MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.leaf 898437176) MaskTree.empty)
  MaskTree.empty))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 898437135)
  MaskTree.empty) MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.leaf 898207782) MaskTree.empty)
  MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 898437158) MaskTree.empty)
  MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.leaf 898437187) MaskTree.empty) MaskTree.empty)
  ))))) StepTree.empty) (StepTree.node (StepTree.leaf (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.leaf 514920518) (MaskTree.leaf 380735560)) (MaskTree.node (MaskTree.leaf
  282444360) (MaskTree.leaf 689124354))) (MaskTree.node (MaskTree.node (MaskTree.leaf 347701832)
  MaskTree.empty) (MaskTree.node (MaskTree.leaf 706954754) MaskTree.empty))) (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.leaf 648847411) (MaskTree.leaf 246292540)) (MaskTree.node (MaskTree.leaf
  148255804) (MaskTree.leaf 420697128))) (MaskTree.node (MaskTree.node (MaskTree.leaf 196740156)
  MaskTree.empty) (MaskTree.node (MaskTree.leaf 438520360) MaskTree.empty)))) (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.leaf 337766984) MaskTree.empty) MaskTree.empty) (MaskTree.node
  (MaskTree.node (MaskTree.leaf 730010626) MaskTree.empty) MaskTree.empty)) (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.leaf 188901948) MaskTree.empty) MaskTree.empty) (MaskTree.node (MaskTree.node
  (MaskTree.leaf 491194408) MaskTree.empty) MaskTree.empty)))) (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.leaf 361073736) (MaskTree.leaf 693059586)) MaskTree.empty)
  MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 225053756) (MaskTree.leaf
  425148456)) MaskTree.empty) MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.leaf 745213954) MaskTree.empty) MaskTree.empty) MaskTree.empty) (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.leaf 480972840) MaskTree.empty) MaskTree.empty) MaskTree.empty)))))
  StepTree.empty)) (StepTree.node (StepTree.node (StepTree.leaf (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 648876060) (MaskTree.leaf 514920505)) (MaskTree.node
  (MaskTree.leaf 246521899) (MaskTree.leaf 112304694))) (MaskTree.node (MaskTree.node (MaskTree.leaf
  780509226) (MaskTree.leaf 112304693)) (MaskTree.node (MaskTree.leaf 772122668) (MaskTree.leaf 112304695
  )))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 648815129) MaskTree.empty) (MaskTree.node
  (MaskTree.leaf 147768349) MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.leaf 148026388)
  MaskTree.empty) (MaskTree.node (MaskTree.leaf 30327834) MaskTree.empty)))) (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.leaf 648872473) MaskTree.empty) (MaskTree.node (MaskTree.leaf
  147739677) MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.leaf 147969044) MaskTree.empty) (MaskTree.node
  (MaskTree.leaf 30299162) MaskTree.empty))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf
  751600661) MaskTree.empty) (MaskTree.node (MaskTree.leaf 724240476) MaskTree.empty)) (MaskTree.node (MaskTree.node
  (MaskTree.leaf 28980230) MaskTree.empty) (MaskTree.node (MaskTree.leaf 890050628) MaskTree.empty))))) (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 236038699) (MaskTree.leaf
  103918134)) MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.leaf 780509228) (MaskTree.leaf
  103918135)) MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 780967965)
  MaskTree.empty) MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.leaf 21941274) MaskTree.empty)
  MaskTree.empty))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 780996637)
  MaskTree.empty) MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.leaf 21912602) MaskTree.empty)
  MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 730530396) MaskTree.empty)
  MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.leaf 898437188) MaskTree.empty) MaskTree.empty)
  ))))) StepTree.empty) (StepTree.node (StepTree.leaf (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.leaf 648876095) (MaskTree.leaf 648876117)) (MaskTree.node (MaskTree.leaf
  246521937) (MaskTree.leaf 246521942))) (MaskTree.node (MaskTree.node (MaskTree.leaf 780509248)
  MaskTree.empty) (MaskTree.node (MaskTree.leaf 112304723) MaskTree.empty))) (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.leaf 780968000) MaskTree.empty) (MaskTree.node (MaskTree.leaf 112075347)
  MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.leaf 780709956) MaskTree.empty) (MaskTree.node
  (MaskTree.leaf 22428702) MaskTree.empty)))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.leaf 780996672) MaskTree.empty) (MaskTree.node (MaskTree.leaf 112018003) MaskTree.empty)) (MaskTree.node
  (MaskTree.node (MaskTree.leaf 780767300) MaskTree.empty) (MaskTree.node (MaskTree.leaf 22400030)
  MaskTree.empty))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 780996676) MaskTree.empty
  ) (MaskTree.node (MaskTree.leaf 21941278) MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.leaf
  147958359) MaskTree.empty) (MaskTree.node (MaskTree.leaf 147958361) MaskTree.empty))))) (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 236038759) MaskTree.empty)
  MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.leaf 780509250) MaskTree.empty) MaskTree.empty)
  ) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 780968002) MaskTree.empty) MaskTree.empty
  ) (MaskTree.node (MaskTree.node (MaskTree.leaf 147969042) MaskTree.empty) MaskTree.empty))) (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 780996674) MaskTree.empty) MaskTree.empty)
  (MaskTree.node (MaskTree.node (MaskTree.leaf 148026386) MaskTree.empty) MaskTree.empty)) (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.leaf 148255762) MaskTree.empty) MaskTree.empty) (MaskTree.node
  (MaskTree.node (MaskTree.leaf 139869223) MaskTree.empty) MaskTree.empty)))))) StepTree.empty))))))

theorem step6_valid : checkStepRange 6 0 38 107 canonCodes6 canonCodes7 stepTree6 = true := by
  decide

end Erdos128

end
