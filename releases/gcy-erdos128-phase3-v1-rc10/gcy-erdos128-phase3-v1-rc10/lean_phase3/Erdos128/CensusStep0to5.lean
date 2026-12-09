module

public import Erdos128.CensusCodes

@[expose] public section

namespace Erdos128

/-! # Canonical Census Extension Tables & Kernel Checks (`k = 0..5`) -/

def stepTree0 : StepTree :=
  (StepTree.leaf (MaskTree.leaf 0))

theorem step0_valid : checkStepRange 0 0 1 1 canonCodes0 canonCodes1 stepTree0 = true := by
  decide

def stepTree1 : StepTree :=
  (StepTree.leaf (MaskTree.node (MaskTree.leaf 4096) (MaskTree.leaf 4097)))

theorem step1_valid : checkStepRange 1 0 1 2 canonCodes1 canonCodes2 stepTree1 = true := by
  decide

def stepTree2 : StepTree :=
  (StepTree.node (StepTree.leaf (MaskTree.node (MaskTree.node (MaskTree.leaf 69632) (MaskTree.leaf 66049)
  ) (MaskTree.node (MaskTree.leaf 69633) (MaskTree.leaf 69634)))) (StepTree.leaf (MaskTree.node (MaskTree.node
  (MaskTree.leaf 40961) (MaskTree.leaf 40962)) (MaskTree.node (MaskTree.leaf 33794) MaskTree.empty))))

theorem step2_valid : checkStepRange 2 0 2 3 canonCodes2 canonCodes3 stepTree2 = true := by
  decide

def stepTree3 : StepTree :=
  (StepTree.node (StepTree.node (StepTree.leaf (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf
  856064) (MaskTree.leaf 795137)) (MaskTree.node (MaskTree.leaf 852481) (MaskTree.leaf 820227))) (MaskTree.node
  (MaskTree.node (MaskTree.leaf 856065) (MaskTree.leaf 827395)) (MaskTree.node (MaskTree.leaf 856067) (MaskTree.leaf
  856070))))) (StepTree.leaf (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 626691) (MaskTree.leaf
  626694)) (MaskTree.node (MaskTree.leaf 623108) MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.leaf
  626692) MaskTree.empty) (MaskTree.node (MaskTree.leaf 856069) MaskTree.empty))))) (StepTree.node (StepTree.leaf
  (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 626689) (MaskTree.leaf 368643)) (MaskTree.node
  (MaskTree.leaf 856066) (MaskTree.leaf 107012))) (MaskTree.node (MaskTree.node (MaskTree.leaf 271875)
  MaskTree.empty) (MaskTree.node (MaskTree.leaf 856068) MaskTree.empty)))) StepTree.empty))

theorem step3_valid : checkStepRange 3 0 3 7 canonCodes3 canonCodes4 stepTree3 = true := by
  decide

def stepTree4 : StepTree :=
  (StepTree.node (StepTree.node (StepTree.node (StepTree.leaf (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.leaf 9244672) (MaskTree.leaf 8495617)) (MaskTree.node (MaskTree.leaf 9183745)
  (MaskTree.leaf 8664067))) (MaskTree.node (MaskTree.node (MaskTree.leaf 9241089) (MaskTree.leaf 8750083)
  ) (MaskTree.node (MaskTree.leaf 9208835) (MaskTree.leaf 8947210)))) (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.leaf 9244673) (MaskTree.leaf 8757251)) (MaskTree.node (MaskTree.leaf 9216003) (MaskTree.leaf
  8957962))) (MaskTree.node (MaskTree.node (MaskTree.leaf 9244675) (MaskTree.leaf 9015306)) (MaskTree.node
  (MaskTree.leaf 9244682) (MaskTree.leaf 9244685)))))) (StepTree.leaf (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.leaf 5345284) (MaskTree.leaf 5345291)) (MaskTree.node (MaskTree.leaf 4470789)
  (MaskTree.leaf 3252236))) (MaskTree.node (MaskTree.node (MaskTree.leaf 7409669) MaskTree.empty) (MaskTree.node
  (MaskTree.leaf 9244681) MaskTree.empty))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf
  4241419) MaskTree.empty) MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.leaf 2177036)
  MaskTree.empty) MaskTree.empty))))) (StepTree.node (StepTree.leaf (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.leaf 5345282) (MaskTree.leaf 5345288)) (MaskTree.node (MaskTree.leaf 5112328)
  (MaskTree.leaf 8664069))) (MaskTree.node (MaskTree.node (MaskTree.leaf 4571144) MaskTree.empty) (MaskTree.node
  (MaskTree.leaf 8947205) MaskTree.empty))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf
  5015560) (MaskTree.leaf 8728581)) MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.leaf 9244677)
  MaskTree.empty) MaskTree.empty)))) (StepTree.leaf (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.leaf 7409674) (MaskTree.leaf 7409677)) (MaskTree.node (MaskTree.leaf 7348747) MaskTree.empty)
  ) (MaskTree.node (MaskTree.node (MaskTree.leaf 7406091) MaskTree.empty) (MaskTree.node (MaskTree.leaf
  7373836) MaskTree.empty))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 7409675)
  MaskTree.empty) (MaskTree.node (MaskTree.leaf 7381004) MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.leaf
  7409676) MaskTree.empty) (MaskTree.node (MaskTree.leaf 2241543) MaskTree.empty))))))) (StepTree.node (StepTree.node
  (StepTree.leaf (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 7409665) (MaskTree.leaf
  3252227)) (MaskTree.node (MaskTree.leaf 9216002) (MaskTree.leaf 1155588))) (MaskTree.node (MaskTree.node
  (MaskTree.leaf 9244674) (MaskTree.leaf 1126916)) (MaskTree.node (MaskTree.leaf 9244680) (MaskTree.leaf
  8459787)))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 2205699) MaskTree.empty) (MaskTree.node
  (MaskTree.leaf 9216004) MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.leaf 9244676)
  MaskTree.empty) (MaskTree.node (MaskTree.leaf 9244683) MaskTree.empty))))) (StepTree.leaf (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 5345286) (MaskTree.leaf 5345292)) (MaskTree.node
  (MaskTree.leaf 5115916) (MaskTree.leaf 8664071))) (MaskTree.node (MaskTree.node (MaskTree.leaf 4474380)
  MaskTree.empty) MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 4470796)
  MaskTree.empty) MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.leaf 9244679) MaskTree.empty)
  MaskTree.empty))))) (StepTree.node (StepTree.leaf (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.leaf 7409667) (MaskTree.leaf 5345290)) (MaskTree.node (MaskTree.leaf 7348744) (MaskTree.leaf
  1155595))) (MaskTree.node (MaskTree.node (MaskTree.leaf 7406084) MaskTree.empty) (MaskTree.node (MaskTree.leaf
  2212869) MaskTree.empty))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 7409668)
  MaskTree.empty) (MaskTree.node (MaskTree.leaf 2205701) MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.leaf
  9244678) MaskTree.empty) (MaskTree.node (MaskTree.leaf 9244684) MaskTree.empty))))) StepTree.empty)))

theorem step4_valid : checkStepRange 4 0 7 14 canonCodes4 canonCodes5 stepTree4 = true := by
  decide

def stepTree5 : StepTree :=
  (StepTree.node (StepTree.node (StepTree.node (StepTree.node (StepTree.leaf (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 93130752) (MaskTree.leaf 85041665)) (MaskTree.node
  (MaskTree.leaf 92381697) (MaskTree.leaf 86127620))) (MaskTree.node (MaskTree.node (MaskTree.leaf
  93069825) (MaskTree.leaf 87045124)) (MaskTree.node (MaskTree.leaf 92550148) (MaskTree.leaf 88360465))))
  (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 93127169) (MaskTree.leaf 87131140)) (MaskTree.node
  (MaskTree.leaf 92636164) (MaskTree.leaf 88475153))) (MaskTree.node (MaskTree.node (MaskTree.leaf
  93094916) (MaskTree.leaf 89163281)) (MaskTree.node (MaskTree.leaf 92833297) (MaskTree.leaf 90736670))))
  ) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 93130753) (MaskTree.leaf
  87138308)) (MaskTree.node (MaskTree.leaf 92643332) (MaskTree.leaf 88485905))) (MaskTree.node (MaskTree.node
  (MaskTree.leaf 93102084) (MaskTree.leaf 89174033)) (MaskTree.node (MaskTree.leaf 92844049) (MaskTree.leaf
  90751006)))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 93130756) (MaskTree.leaf
  89231377)) (MaskTree.node (MaskTree.leaf 92901393) (MaskTree.leaf 90837022))) (MaskTree.node (MaskTree.node
  (MaskTree.leaf 93130769) (MaskTree.leaf 91295774)) (MaskTree.node (MaskTree.leaf 93130782) (MaskTree.leaf
  93130789))))))) (StepTree.leaf (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.leaf 61935631) (MaskTree.leaf 61935644)) (MaskTree.node (MaskTree.leaf 28418072) (MaskTree.leaf
  11641371))) (MaskTree.node (MaskTree.node (MaskTree.leaf 61874702) MaskTree.empty) (MaskTree.node (MaskTree.leaf
  18232336) MaskTree.empty))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 61932046)
  MaskTree.empty) (MaskTree.node (MaskTree.leaf 18203664) MaskTree.empty)) (MaskTree.node (MaskTree.node
  (MaskTree.leaf 74744845) MaskTree.empty) (MaskTree.node (MaskTree.leaf 71730721) MaskTree.empty)))) (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 27371544) (MaskTree.leaf 10856475))
  MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.leaf 78422032) MaskTree.empty) MaskTree.empty))
  (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 78450704) MaskTree.empty) MaskTree.empty) (MaskTree.node
  (MaskTree.node (MaskTree.leaf 72253985) MaskTree.empty) MaskTree.empty)))))) (StepTree.node (StepTree.leaf
  (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 61935621) (MaskTree.leaf
  45191186)) (MaskTree.node (MaskTree.leaf 52513286) (MaskTree.leaf 28418068))) (MaskTree.node (MaskTree.node
  (MaskTree.leaf 78422030) (MaskTree.leaf 28188691)) (MaskTree.node (MaskTree.leaf 11641360) (MaskTree.leaf
  11641365)))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 78450694) MaskTree.empty) (MaskTree.node
  (MaskTree.leaf 93130775) MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.leaf 93130768)
  MaskTree.empty) (MaskTree.node (MaskTree.leaf 93130781) MaskTree.empty)))) (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.leaf 33933842) MaskTree.empty) MaskTree.empty) (MaskTree.node (MaskTree.node
  (MaskTree.leaf 17447443) MaskTree.empty) MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.leaf 17418772) MaskTree.empty) MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.leaf
  93130773) MaskTree.empty) MaskTree.empty))))) (StepTree.leaf (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.leaf 61935636) (MaskTree.leaf 61935648)) (MaskTree.node (MaskTree.leaf
  35772424) (MaskTree.leaf 67548162))) (MaskTree.node (MaskTree.node (MaskTree.leaf 59297825)
  MaskTree.empty) (MaskTree.node (MaskTree.leaf 35804683) MaskTree.empty))) (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.leaf 61932053) MaskTree.empty) MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.leaf
  27378723) MaskTree.empty) MaskTree.empty))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.leaf 61935637) MaskTree.empty) MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.leaf
  27371555) MaskTree.empty) MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf
  78450710) MaskTree.empty) MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.leaf 18232346)
  MaskTree.empty) MaskTree.empty))))))) (StepTree.node (StepTree.node (StepTree.leaf (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 61935619) (MaskTree.leaf 45191183)) (MaskTree.node
  (MaskTree.leaf 43352591) (MaskTree.leaf 86066694))) (MaskTree.node (MaskTree.node (MaskTree.leaf
  93130764) (MaskTree.leaf 11641358)) (MaskTree.node (MaskTree.leaf 9802766) (MaskTree.leaf 86066707))))
  (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 36818959) MaskTree.empty) (MaskTree.node (MaskTree.leaf
  90507270) MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.leaf 91292174) MaskTree.empty) (MaskTree.node
  (MaskTree.leaf 90507283) MaskTree.empty)))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.leaf 42306063) (MaskTree.leaf 86851590)) MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.leaf
  93130766) (MaskTree.leaf 86851603)) MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf
  93130758) MaskTree.empty) MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.leaf 93130771)
  MaskTree.empty) MaskTree.empty))))) (StepTree.leaf (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.leaf 78450705) (MaskTree.leaf 61935646)) (MaskTree.node (MaskTree.leaf
  77701660) (MaskTree.leaf 11641375))) (MaskTree.node (MaskTree.node (MaskTree.leaf 78389778)
  MaskTree.empty) (MaskTree.node (MaskTree.leaf 77870107) MaskTree.empty))) (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.leaf 78447122) MaskTree.empty) (MaskTree.node (MaskTree.leaf 77956123)
  MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.leaf 78414868) MaskTree.empty) (MaskTree.node
  (MaskTree.leaf 17744904) MaskTree.empty)))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.leaf 78450706) MaskTree.empty) (MaskTree.node (MaskTree.leaf 77963291) MaskTree.empty)) (MaskTree.node
  (MaskTree.node (MaskTree.leaf 78422036) MaskTree.empty) (MaskTree.node (MaskTree.leaf 17737736)
  MaskTree.empty))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 78450708) MaskTree.empty)
  (MaskTree.node (MaskTree.leaf 17651720) MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.leaf
  17483273) MaskTree.empty) (MaskTree.node (MaskTree.leaf 3552258) MaskTree.empty))))))) (StepTree.node (StepTree.leaf
  (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 61935623) (MaskTree.leaf
  45191188)) (MaskTree.node (MaskTree.leaf 43356180) (MaskTree.leaf 86066697))) (MaskTree.node (MaskTree.node
  (MaskTree.leaf 93130765) (MaskTree.leaf 25808929)) (MaskTree.node (MaskTree.leaf 22138913) (MaskTree.leaf
  86066710)))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 35772436) MaskTree.empty)
  MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.leaf 27378721) MaskTree.empty) MaskTree.empty))
  ) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 35768852) MaskTree.empty)
  MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.leaf 27371553) MaskTree.empty) MaskTree.empty))
  (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 93130761) MaskTree.empty) MaskTree.empty) (MaskTree.node
  (MaskTree.node (MaskTree.leaf 93130774) MaskTree.empty) MaskTree.empty))))) StepTree.empty))) (StepTree.node
  (StepTree.node (StepTree.node (StepTree.leaf (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.leaf 78450689) (MaskTree.leaf 28418052)) (MaskTree.node (MaskTree.leaf
  92643331) (MaskTree.leaf 11641349))) (MaskTree.node (MaskTree.node (MaskTree.leaf 93102083) (MaskTree.leaf
  11411973)) (MaskTree.node (MaskTree.leaf 92844047) (MaskTree.leaf 84457490)))) (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.leaf 93130755) (MaskTree.leaf 11354629)) (MaskTree.node (MaskTree.leaf
  92901391) (MaskTree.leaf 84514834))) (MaskTree.node (MaskTree.node (MaskTree.leaf 93130767) (MaskTree.leaf
  84744210)) (MaskTree.node (MaskTree.leaf 93130780) (MaskTree.leaf 84744223))))) (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.leaf 17934852) MaskTree.empty) (MaskTree.node (MaskTree.leaf
  92643333) MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.leaf 93102085) MaskTree.empty) (MaskTree.node
  (MaskTree.leaf 92844050) MaskTree.empty))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf
  93130757) MaskTree.empty) (MaskTree.node (MaskTree.leaf 92901394) MaskTree.empty)) (MaskTree.node (MaskTree.node
  (MaskTree.leaf 93130770) MaskTree.empty) (MaskTree.node (MaskTree.leaf 93130783) MaskTree.empty)))))) (StepTree.leaf
  (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 45191191) (MaskTree.leaf
  45191197)) (MaskTree.node (MaskTree.leaf 35009053) (MaskTree.leaf 86127627))) (MaskTree.node (MaskTree.node
  (MaskTree.leaf 41058845) MaskTree.empty) (MaskTree.node (MaskTree.leaf 88360459) MaskTree.empty))) (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.leaf 40130589) MaskTree.empty) MaskTree.empty) (MaskTree.node (MaskTree.node
  (MaskTree.leaf 91231243) MaskTree.empty) MaskTree.empty))) (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.leaf 42764829) (MaskTree.leaf 86622219)) MaskTree.empty) MaskTree.empty) (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.leaf 93130763) MaskTree.empty) MaskTree.empty) MaskTree.empty))
  ))) (StepTree.node (StepTree.leaf (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.leaf 45191174) (MaskTree.leaf 45191187)) (MaskTree.node (MaskTree.leaf 43356176) (MaskTree.leaf
  92897825))) (MaskTree.node (MaskTree.node (MaskTree.leaf 42893840) (MaskTree.leaf 93130785)) (MaskTree.node
  (MaskTree.leaf 93130777) (MaskTree.leaf 93130787)))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf
  50911259) MaskTree.empty) MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.leaf 52975645)
  MaskTree.empty) MaskTree.empty))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf
  50678299) MaskTree.empty) (MaskTree.node (MaskTree.leaf 52513309) MaskTree.empty)) MaskTree.empty) (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.leaf 93130760) MaskTree.empty) MaskTree.empty) MaskTree.empty))
  )) (StepTree.leaf (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf
  78450718) (MaskTree.leaf 78450725)) (MaskTree.node (MaskTree.leaf 77701663) MaskTree.empty)) (MaskTree.node
  (MaskTree.node (MaskTree.leaf 78389791) MaskTree.empty) (MaskTree.node (MaskTree.leaf 77870112)
  MaskTree.empty))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 78447135) MaskTree.empty)
  (MaskTree.node (MaskTree.leaf 77956128) MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.leaf
  78414880) MaskTree.empty) (MaskTree.node (MaskTree.leaf 17934850) MaskTree.empty)))) (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.leaf 78450719) MaskTree.empty) (MaskTree.node (MaskTree.leaf
  77963296) MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.leaf 78422048) MaskTree.empty) (MaskTree.node
  (MaskTree.leaf 17945602) MaskTree.empty))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf
  78450720) MaskTree.empty) (MaskTree.node (MaskTree.leaf 18002946) MaskTree.empty)) (MaskTree.node (MaskTree.node
  (MaskTree.leaf 18232322) MaskTree.empty) (MaskTree.node (MaskTree.leaf 18232330) MaskTree.empty))))))))
  (StepTree.node (StepTree.node (StepTree.leaf (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.leaf 78450692) (MaskTree.leaf 45191185)) (MaskTree.node (MaskTree.leaf
  77701647) (MaskTree.leaf 11641362))) (MaskTree.node (MaskTree.node (MaskTree.leaf 78389775) (MaskTree.leaf
  11411986)) (MaskTree.node (MaskTree.leaf 93130776) (MaskTree.leaf 93130786)))) (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.leaf 78447109) MaskTree.empty) (MaskTree.node (MaskTree.leaf 17913350)
  MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.leaf 17454598) MaskTree.empty) (MaskTree.node
  (MaskTree.leaf 93127195) MaskTree.empty)))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.leaf 78450693) MaskTree.empty) (MaskTree.node (MaskTree.leaf 17906182) MaskTree.empty)) (MaskTree.node
  (MaskTree.node (MaskTree.leaf 17447430) MaskTree.empty) (MaskTree.node (MaskTree.leaf 93130779)
  MaskTree.empty))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 93130759) MaskTree.empty)
  (MaskTree.node (MaskTree.leaf 92901396) MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.leaf
  93130772) MaskTree.empty) (MaskTree.node (MaskTree.leaf 93130784) MaskTree.empty)))))) (StepTree.leaf (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 61935634) (MaskTree.leaf
  61935647)) (MaskTree.node (MaskTree.leaf 28418075) (MaskTree.leaf 28418080))) (MaskTree.node (MaskTree.node
  (MaskTree.leaf 78422035) MaskTree.empty) (MaskTree.node (MaskTree.leaf 11641373) MaskTree.empty))) (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.leaf 78450707) MaskTree.empty) (MaskTree.node (MaskTree.leaf
  11612701) MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.leaf 42893857) MaskTree.empty) (MaskTree.node
  (MaskTree.leaf 18002955) MaskTree.empty)))) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.leaf 27371554) MaskTree.empty) MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.leaf
  78422037) MaskTree.empty) MaskTree.empty)) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf
  78450709) MaskTree.empty) MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.leaf 17447446)
  MaskTree.empty) MaskTree.empty)))))) (StepTree.node (StepTree.leaf (MaskTree.node (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.leaf 45191177) (MaskTree.leaf 45191190)) (MaskTree.node (MaskTree.leaf
  43356182) (MaskTree.leaf 90837018))) (MaskTree.node (MaskTree.node (MaskTree.leaf 42897430) (MaskTree.leaf
  91295770)) (MaskTree.node (MaskTree.leaf 93130778) (MaskTree.leaf 93130788)))) (MaskTree.node (MaskTree.node
  (MaskTree.node (MaskTree.leaf 93127170) MaskTree.empty) MaskTree.empty) MaskTree.empty)) (MaskTree.node
  (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 93130754) MaskTree.empty) MaskTree.empty)
  MaskTree.empty) (MaskTree.node (MaskTree.node (MaskTree.node (MaskTree.leaf 93130762) MaskTree.empty)
  MaskTree.empty) MaskTree.empty)))) StepTree.empty))))

theorem step5_valid : checkStepRange 5 0 14 38 canonCodes5 canonCodes6 stepTree5 = true := by
  decide

end Erdos128

end
