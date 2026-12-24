import Ternary.ThornIndex

/-! Width 67: equality of each intermediate list, then kernel checks of every split. -/
namespace Ternary.Thorn
set_option maxHeartbeats 4400000
set_option maxRecDepth 4096

set_option maxHeartbeats 85000000
set_option maxRecDepth 28000
set_option Elab.async false


private def w67p0 : List Counts := block 2 0x2b52a108ac70520

private def w67p0q0 : List Slot := packet 18 0x418e02b52a10925380ad4a842510e02b52a10963380ad4a842334212b1c1480ec084ac7052042c212b1c14812a084ac70520524212b1c1480ce080ac705203b4202b1c14810c080ac705204ac202b1c14814a080ac705203b8002b1c14810d000ac705204b0002b1c14814b000ac70520

private theorem w67p0q0_ok : Clean w67p0q0 := by
  apply clean; decide +kernel

private def w67p0q1 : List Slot := packet 18 0x505402b52a10960500ad4a84229d202b52a108c6480ad4a842395202b52a10904480ad4a84248d202b52a10942480ad4a842585202b52a108a8400ad4a84231d002b52a108e6400ad4a842415002b52a10924400ad4a84250d002b52a10962400ad4a842320e02b52a108e7380ad4a842

private theorem w67p0q1_ok : Clean w67p0q1 := by
  apply clean; decide +kernel

private def w67p0q2 : List Slot := packet 18 0x391212b52a10903484ad4a842489212b52a10941484ad4a842581212b52a108a7404ad4a842319012b52a108e5404ad4a842411012b52a10923404ad4a842509012b52a10961404ad4a84221d402b52a108a6500ad4a842315402b52a108e4500ad4a84240d402b52a10922500ad4a842

private theorem w67p0q2_ok : Clean w67p0q2 := by
  apply clean; decide +kernel

private def w67p0q3 : List Slot := packet 18 0x481422b52a10886488ad4a842295222b52a108c4488ad4a84238d222b52a10902488ad4a842485222b52a10940488ad4a842219412b52a108a5504ad4a842311412b52a108e3504ad4a842409412b52a10921504ad4a842501412b52a10887484ad4a842299212b52a108c5484ad4a842

private theorem w67p0q3_ok : Clean w67p0q3 := by
  apply clean; decide +kernel

private def w67p0q4 : List Slot := packet 6 0x199422b52a10885508ad4a842291422b52a108c3508ad4a842389422b52a10901508ad4a842

private theorem w67p0q4_ok : Clean w67p0q4 := by
  apply clean; decide +kernel

private theorem w67p0_done : Done 67 w67p0 := by
  apply consume (r:=((w67p0q0 ++ w67p0q1) ++ (w67p0q2 ++ (w67p0q3 ++ w67p0q4))))
  · decide +kernel
  · exact (merge (merge w67p0q0_ok w67p0q1_ok) (merge w67p0q2_ok (merge w67p0q3_ok w67p0q4_ok)))

private def w67p1 : List Counts := block 1 0xad518e0

private def w67p1q0 : List Slot := packet 18 0x328a02b546380e9280ad518e0420a02b54638127280ad518e0518a02b54638165280ad518e03a8802b54638109200ad518e04a0802b54638147200ad518e0598802b5463810a180ad518e04a4602b54638148180ad518e059c602b5463812a100ad518e0524402b54638168100ad518e0

private theorem w67p1q0_ok : Clean w67p1q0 := by
  apply clean; decide +kernel

private def w67p1q1 : List Slot := packet 18 0x590a12b546380ca204ad518e03a4812b54638108204ad518e049c812b54638146204ad518e0594812b546380ea184ad518e0424612b54638128184ad518e051c612b54638166184ad518e0324c02b546380e8300ad518e041cc02b54638126300ad518e0514c02b54638164300ad518e0

private theorem w67p1q1_ok : Clean w67p1q1 := by
  apply clean; decide +kernel

private def w67p1q2 : List Slot := packet 18 0x324822b546380e8208ad518e041c822b54638126208ad518e0514822b54638164208ad518e02a4c12b546380c8304ad518e039cc12b54638106304ad518e0494c12b54638144304ad518e058cc12b546380c9284ad518e03a0a12b54638107284ad518e0498a12b54638145284ad518e0

private theorem w67p1q2_ok : Clean w67p1q2 := by
  apply clean; decide +kernel

private def w67p1q3 : List Slot := packet 18 0x414a32b5463812428cad518e050ca32b5463816228cad518e02a0c22b546380c7308ad518e0398c22b54638105308ad518e0490c22b54638143308ad518e0588c22b546380a9288ad518e0320a22b546380e7288ad518e0418a22b54638125288ad518e0510a22b54638163288ad518e0

private theorem w67p1q3_ok : Clean w67p1q3 := by
  apply clean; decide +kernel

private def w67p1q4 : List Slot := packet 18 0x298c42b546380c5310ad518e0390c42b54638103310ad518e0488c42b54638141310ad518e0580c42b5463808830cad518e029cc32b546380c630cad518e0394c32b5463810430cad518e048cc32b5463814230cad518e0584c32b546380a828cad518e031ca32b546380e628cad518e0

private theorem w67p1q4_ok : Clean w67p1q4 := by
  apply clean; decide +kernel

private def w67p1q5 : List Slot := packet 1 0x87310ad518e0

private theorem w67p1q5_ok : Clean w67p1q5 := by
  apply clean; decide +kernel

private theorem w67p1_done : Done 67 w67p1 := by
  apply consume (r:=((w67p1q0 ++ (w67p1q1 ++ w67p1q2)) ++ (w67p1q3 ++ (w67p1q4 ++ w67p1q5))))
  · decide +kernel
  · exact (merge (merge w67p1q0_ok (merge w67p1q1_ok w67p1q2_ok)) (merge w67p1q3_ok (merge w67p1q4_ok w67p1q5_ok)))

private def w67p2 : List Counts := block 1 0xae2b860

private def w67p2q0 : List Slot := packet 12 0x415002b8ae18124400ae2b86050d002b8ae18162400ae2b860605002b8ae18125380ae2b860510e02b8ae18163380ae2b860608e02b8ae18145300ae2b860590c02b8ae18183300ae2b860

private theorem w67p2q0_ok : Clean w67p2q0 := by
  apply clean; decide +kernel

private def w67p2q1 : List Slot := packet 1 0x180480ae2b860

private theorem w67p2q1_ok : Clean w67p2q1 := by
  apply clean; decide +kernel

private def w67p2q2 : List Slot := packet 1 0x161480ae2b860

private theorem w67p2q2_ok : Clean w67p2q2 := by
  apply clean; decide +kernel

private def w67p2q3 : List Slot := packet 3 0x104480ae2b86048d202b8ae18142480ae2b860

private theorem w67p2q3_ok : Clean w67p2q3 := by
  apply clean; decide +kernel

private def w67p2q4 : List Slot := packet 1 0xe5480ae2b860

private theorem w67p2q4_ok : Clean w67p2q4 := by
  apply clean; decide +kernel

private def w67p2q5 : List Slot := packet 1 0x160500ae2b860

private theorem w67p2q5_ok : Clean w67p2q5 := by
  apply clean; decide +kernel

private def w67p2q6 : List Slot := packet 1 0x141500ae2b860

private theorem w67p2q6_ok : Clean w67p2q6 := by
  apply clean; decide +kernel

private def w67p2q7 : List Slot := packet 4 0x315402b8ae180e4500ae2b86040d402b8ae18122500ae2b860

private theorem w67p2q7_ok : Clean w67p2q7 := by
  apply clean; decide +kernel

private def w67p2q8 : List Slot := packet 1 0x140580ae2b860

private theorem w67p2q8_ok : Clean w67p2q8 := by
  apply clean; decide +kernel

private def w67p2q9 : List Slot := packet 4 0x311602b8ae180e3580ae2b860409602b8ae18121580ae2b860

private theorem w67p2q9_ok : Clean w67p2q9 := by
  apply clean; decide +kernel

private def w67p2q10 : List Slot := packet 1 0x120600ae2b860

private theorem w67p2q10_ok : Clean w67p2q10 := by
  apply clean; decide +kernel

private def w67p2q11 : List Slot := packet 4 0x291802b8ae180c3600ae2b860389802b8ae18101600ae2b860

private theorem w67p2q11_ok : Clean w67p2q11 := by
  apply clean; decide +kernel

private def w67p2q12 : List Slot := packet 10 0x588e12b8ae18181384ae2b86020dc02b8ae180a2700ae2b860305c02b8ae180e0700ae2b86028da02b8ae180c2680ae2b860385a02b8ae18100680ae2b860

private theorem w67p2q12_ok : Clean w67p2q12 := by
  apply clean; decide +kernel

private def w67p2q13 : List Slot := packet 3 0x105384ae2b860490e12b8ae18143384ae2b860

private theorem w67p2q13_ok : Clean w67p2q13 := by
  apply clean; decide +kernel

private def w67p2q14 : List Slot := packet 1 0x180404ae2b860

private theorem w67p2q14_ok : Clean w67p2q14 := by
  apply clean; decide +kernel

private def w67p2q15 : List Slot := packet 1 0x161404ae2b860

private theorem w67p2q15_ok : Clean w67p2q15 := by
  apply clean; decide +kernel

private def w67p2q16 : List Slot := packet 4 0x395012b8ae18104404ae2b86048d012b8ae18142404ae2b860

private theorem w67p2q16_ok : Clean w67p2q16 := by
  apply clean; decide +kernel

private def w67p2q17 : List Slot := packet 1 0x160484ae2b860

private theorem w67p2q17_ok : Clean w67p2q17 := by
  apply clean; decide +kernel

private def w67p2q18 : List Slot := packet 1 0x141484ae2b860

private theorem w67p2q18_ok : Clean w67p2q18 := by
  apply clean; decide +kernel

private def w67p2q19 : List Slot := packet 4 0x315212b8ae180e4484ae2b86040d212b8ae18122484ae2b860

private theorem w67p2q19_ok : Clean w67p2q19 := by
  apply clean; decide +kernel

private def w67p2q20 : List Slot := packet 1 0x140504ae2b860

private theorem w67p2q20_ok : Clean w67p2q20 := by
  apply clean; decide +kernel

private def w67p2q21 : List Slot := packet 1 0x121504ae2b860

private theorem w67p2q21_ok : Clean w67p2q21 := by
  apply clean; decide +kernel

private def w67p2q22 : List Slot := packet 3 0xc4504ae2b86038d412b8ae18102504ae2b860

private theorem w67p2q22_ok : Clean w67p2q22 := by
  apply clean; decide +kernel

private def w67p2q23 : List Slot := packet 1 0x120584ae2b860

private theorem w67p2q23_ok : Clean w67p2q23 := by
  apply clean; decide +kernel

private def w67p2q24 : List Slot := packet 4 0x291612b8ae180c3584ae2b860389612b8ae18101584ae2b860

private theorem w67p2q24_ok : Clean w67p2q24 := by
  apply clean; decide +kernel

private def w67p2q25 : List Slot := packet 9 0xc0704ae2b86020da12b8ae180a2684ae2b860305a12b8ae180e0684ae2b86028d812b8ae180c2604ae2b860385812b8ae18100604ae2b860

private theorem w67p2q25_ok : Clean w67p2q25 := by
  apply clean; decide +kernel

private def w67p2q26 : List Slot := packet 2 0x209c12b8ae180a1704ae2b860

private theorem w67p2q26_ok : Clean w67p2q26 := by
  apply clean; decide +kernel

private def w67p2q27 : List Slot := packet 1 0x160408ae2b860

private theorem w67p2q27_ok : Clean w67p2q27 := by
  apply clean; decide +kernel

private def w67p2q28 : List Slot := packet 4 0x391022b8ae18103408ae2b860489022b8ae18141408ae2b860

private theorem w67p2q28_ok : Clean w67p2q28 := by
  apply clean; decide +kernel

private def w67p2q29 : List Slot := packet 1 0xc5408ae2b860

private theorem w67p2q29_ok : Clean w67p2q29 := by
  apply clean; decide +kernel

private def w67p2q30 : List Slot := packet 1 0x140488ae2b860

private theorem w67p2q30_ok : Clean w67p2q30 := by
  apply clean; decide +kernel

private def w67p2q31 : List Slot := packet 4 0x311222b8ae180e3488ae2b860409222b8ae18121488ae2b860

private theorem w67p2q31_ok : Clean w67p2q31 := by
  apply clean; decide +kernel

private def w67p2q32 : List Slot := packet 5 0xa4508ae2b86030d422b8ae180e2508ae2b860405422b8ae18120508ae2b860

private theorem w67p2q32_ok : Clean w67p2q32 := by
  apply clean; decide +kernel

private def w67p2q33 : List Slot := packet 14 0x189c22b8ae18081708ae2b860281c22b8ae18082688ae2b860285a22b8ae180c0688ae2b86020d822b8ae180a2608ae2b860305822b8ae180e0608ae2b86028d622b8ae180c2588ae2b860385622b8ae18100588ae2b860

private theorem w67p2q33_ok : Clean w67p2q33 := by
  apply clean; decide +kernel

private def w67p2q34 : List Slot := packet 12 0x289632b8ae180c158cae2b860381632b8ae180a350cae2b860309432b8ae180e150cae2b860401432b8ae180a448cae2b86030d232b8ae180e248cae2b860405232b8ae1812048cae2b860

private theorem w67p2q34_ok : Clean w67p2q34 := by
  apply clean; decide +kernel

private def w67p2q35 : List Slot := packet 9 0x6170cae2b860201c32b8ae1806268cae2b860205a32b8ae180a068cae2b860209832b8ae180a160cae2b860301832b8ae1808358cae2b860

private theorem w67p2q35_ok : Clean w67p2q35 := by
  apply clean; decide +kernel

private theorem w67p2_done : Done 67 w67p2 := by
  apply consume (r:=(((((w67p2q0 ++ w67p2q1) ++ (w67p2q2 ++ w67p2q3)) ++ ((w67p2q4 ++ w67p2q5) ++ (w67p2q6 ++ (w67p2q7 ++ w67p2q8)))) ++ (((w67p2q9 ++ w67p2q10) ++ (w67p2q11 ++ w67p2q12)) ++ ((w67p2q13 ++ w67p2q14) ++ (w67p2q15 ++ (w67p2q16 ++ w67p2q17))))) ++ ((((w67p2q18 ++ w67p2q19) ++ (w67p2q20 ++ w67p2q21)) ++ ((w67p2q22 ++ w67p2q23) ++ (w67p2q24 ++ (w67p2q25 ++ w67p2q26)))) ++ (((w67p2q27 ++ w67p2q28) ++ (w67p2q29 ++ w67p2q30)) ++ ((w67p2q31 ++ w67p2q32) ++ (w67p2q33 ++ (w67p2q34 ++ w67p2q35)))))))
  · decide +kernel
  · exact (merge (merge (merge (merge (merge w67p2q0_ok w67p2q1_ok) (merge w67p2q2_ok w67p2q3_ok)) (merge (merge w67p2q4_ok w67p2q5_ok) (merge w67p2q6_ok (merge w67p2q7_ok w67p2q8_ok)))) (merge (merge (merge w67p2q9_ok w67p2q10_ok) (merge w67p2q11_ok w67p2q12_ok)) (merge (merge w67p2q13_ok w67p2q14_ok) (merge w67p2q15_ok (merge w67p2q16_ok w67p2q17_ok))))) (merge (merge (merge (merge w67p2q18_ok w67p2q19_ok) (merge w67p2q20_ok w67p2q21_ok)) (merge (merge w67p2q22_ok w67p2q23_ok) (merge w67p2q24_ok (merge w67p2q25_ok w67p2q26_ok)))) (merge (merge (merge w67p2q27_ok w67p2q28_ok) (merge w67p2q29_ok w67p2q30_ok)) (merge (merge w67p2q31_ok w67p2q32_ok) (merge w67p2q33_ok (merge w67p2q34_ok w67p2q35_ok))))))

private def w67p3 : List Counts := block 1 0xae2bc02

private def w67p3q0 : List Slot := packet 18 0x481802b8af008c4580ae2bc0238d602b8af00902580ae2bc02485602b8af00940580ae2bc02315402b8af008e4500ae2bc0240d402b8af00922500ae2bc02505402b8af00960500ae2bc02395202b8af00904480ae2bc0248d202b8af00942480ae2bc02585202b8af00980480ae2bc02

private theorem w67p3q0_ok : Clean w67p3q0 := by
  apply clean; decide +kernel

private def w67p3q1 : List Slot := packet 15 0x82780ae2bc02285e02b8af008c0780ae2bc0220dc02b8af008a2700ae2bc02305c02b8af008e0700ae2bc0228da02b8af008c2680ae2bc02385a02b8af00900680ae2bc02291802b8af008c3600ae2bc02389802b8af00901600ae2bc02

private theorem w67p3q1_ok : Clean w67p3q1 := by
  apply clean; decide +kernel

private theorem w67p3_done : Done 67 w67p3 := by
  apply consume (r:=(w67p3q0 ++ w67p3q1))
  · decide +kernel
  · exact (merge w67p3q0_ok w67p3q1_ok)

private def w67p4 : List Counts := block 1 0xae32ca0

private def w67p4q0 : List Slot := packet 18 0x491002b8cb28143400ae32ca0589002b8cb28181400ae32ca0418e02b8cb28125380ae32ca0510e02b8cb28163380ae32ca0608e02b8cb28126300ae32ca0514c02b8cb28164300ae32ca060cc02b8cb28146280ae32ca0594a02b8cb28184280ae32ca0598802b8cb28185200ae32ca0

private theorem w67p4q0_ok : Clean w67p4q0 := by
  apply clean; decide +kernel

private def w67p4q1 : List Slot := packet 18 0x409602b8cb28121580ae32ca0501602b8cb280c5500ae32ca0391402b8cb28103500ae32ca0489402b8cb28141500ae32ca0581402b8cb280c6480ae32ca0395202b8cb28104480ae32ca048d202b8cb28142480ae32ca0585202b8cb28180480ae32ca0399002b8cb28105400ae32ca0

private theorem w67p4q1_ok : Clean w67p4q1 := by
  apply clean; decide +kernel

private def w67p4q2 : List Slot := packet 18 0x398e12b8cb28105384ae32ca0490e12b8cb28143384ae32ca0588e12b8cb28181384ae32ca0418c12b8cb28125304ae32ca0510c12b8cb28163304ae32ca0608c12b8cb28126284ae32ca0514a12b8cb28164284ae32ca060ca12b8cb280a5580ae32ca0311602b8cb280e3580ae32ca0

private theorem w67p4q2_ok : Clean w67p4q2 := by
  apply clean; decide +kernel

private def w67p4q3 : List Slot := packet 18 0x311412b8cb280e3504ae32ca0409412b8cb28121504ae32ca0501412b8cb280c5484ae32ca0391212b8cb28103484ae32ca0489212b8cb28141484ae32ca0581212b8cb280c6404ae32ca0395012b8cb28104404ae32ca048d012b8cb28142404ae32ca0585012b8cb28180404ae32ca0

private theorem w67p4q3_ok : Clean w67p4q3 := by
  apply clean; decide +kernel

private def w67p4q4 : List Slot := packet 18 0x394e22b8cb28104388ae32ca048ce22b8cb28142388ae32ca0584e22b8cb28180388ae32ca0398c22b8cb28105308ae32ca0490c22b8cb28143308ae32ca0588c22b8cb28181308ae32ca0291612b8cb280c3584ae32ca0389612b8cb28101584ae32ca0481612b8cb280a5504ae32ca0

private theorem w67p4q4_ok : Clean w67p4q4 := by
  apply clean; decide +kernel

private def w67p4q5 : List Slot := packet 18 0x291422b8cb280c3508ae32ca0389422b8cb28101508ae32ca0481422b8cb280a5488ae32ca0311222b8cb280e3488ae32ca0409222b8cb28121488ae32ca0501222b8cb280c5408ae32ca0391022b8cb28103408ae32ca0489022b8cb28141408ae32ca0581022b8cb280c6388ae32ca0

private theorem w67p4q5_ok : Clean w67p4q5 := by
  apply clean; decide +kernel

private def w67p4q6 : List Slot := packet 18 0x481232b8cb280a540cae32ca0311032b8cb280e340cae32ca0409032b8cb2812140cae32ca0501032b8cb280c538cae32ca0390e32b8cb2810338cae32ca0488e32b8cb2814138cae32ca0580e32b8cb28084588ae32ca028d622b8cb280c2588ae32ca0385622b8cb28100588ae32ca0

private theorem w67p4q6_ok : Clean w67p4q6 := by
  apply clean; decide +kernel

private def w67p4q7 : List Slot := packet 18 0x291042b8cb280c3410ae32ca0389042b8cb28101410ae32ca0481042b8cb2808358cae32ca0289632b8cb280c158cae32ca0381632b8cb2808450cae32ca028d432b8cb280c250cae32ca0385432b8cb2810050cae32ca0291232b8cb280c348cae32ca0389232b8cb2810148cae32ca0

private theorem w67p4q7_ok : Clean w67p4q7 := by
  apply clean; decide +kernel

private def w67p4q8 : List Slot := packet 18 0x301452b8cb28083494ae32ca0289252b8cb280c1494ae32ca0381252b8cb28063590ae32ca0209642b8cb280a1590ae32ca0301642b8cb28083510ae32ca0289442b8cb280c1510ae32ca0381442b8cb28084490ae32ca028d242b8cb280c2490ae32ca0385242b8cb28100490ae32ca0

private theorem w67p4q8_ok : Clean w67p4q8 := by
  apply clean; decide +kernel

private def w67p4q9 : List Slot := packet 6 0x189652b8cb28081594ae32ca0281652b8cb28063514ae32ca0209452b8cb280a1514ae32ca0

private theorem w67p4q9_ok : Clean w67p4q9 := by
  apply clean; decide +kernel

private theorem w67p4_done : Done 67 w67p4 := by
  apply consume (r:=(((w67p4q0 ++ w67p4q1) ++ (w67p4q2 ++ (w67p4q3 ++ w67p4q4))) ++ ((w67p4q5 ++ w67p4q6) ++ (w67p4q7 ++ (w67p4q8 ++ w67p4q9)))))
  · decide +kernel
  · exact (merge (merge (merge w67p4q0_ok w67p4q1_ok) (merge w67p4q2_ok (merge w67p4q3_ok w67p4q4_ok))) (merge (merge w67p4q5_ok w67p4q6_ok) (merge w67p4q7_ok (merge w67p4q8_ok w67p4q9_ok))))

private def w67p5 : List Counts := block 1 0xaf14060

private def w67p5q0 : List Slot := packet 18 0x389802bc5018101600af14060481802bc5018102580af14060485602bc5018140580af14060489402bc5018141500af14060581402bc5018142480af14060585202bc5018180480af14060589002bc5018181400af14060681002bc5018182380af14060684e02bc50181a2300af14060

private theorem w67p5q0_ok : Clean w67p5q0 := by
  apply clean; decide +kernel

private def w67p5q1 : List Slot := packet 18 0x501412bc5018122484af14060505212bc5018160484af14060509012bc5018161404af14060601012bc5018162384af14060604e12bc50181a0384af14060282002bc50180a1780af14060301e02bc50180c1700af14060381c02bc50180c2680af14060385a02bc5018100680af14060

private theorem w67p5q1_ok : Clean w67p5q1 := by
  apply clean; decide +kernel

private def w67p5q2 : List Slot := packet 18 0x501222bc5018122408af14060505022bc5018160408af14060202012bc50180a0784af14060285c12bc50180c0704af14060305a12bc50180e0684af14060309812bc50180e1604af14060401812bc50180e2584af14060405612bc5018120584af14060409412bc5018121504af14060

private theorem w67p5q2_ok : Clean w67p5q2 := by
  apply clean; decide +kernel

private def w67p5q3 : List Slot := packet 18 0x401432bc50180e248caf14060405232bc501812048caf14060201e22bc50180a0708af14060285a22bc50180c0688af14060305822bc50180e0608af14060309622bc50180e1588af14060401622bc50180e2508af14060405422bc5018120508af14060409222bc5018121488af14060

private theorem w67p5q3_ok : Clean w67p5q3 := by
  apply clean; decide +kernel

private def w67p5q4 : List Slot := packet 8 0x201c32bc50180a068caf14060285832bc50180c060caf14060305632bc50180e058caf14060309432bc50180e150caf14060

private theorem w67p5q4_ok : Clean w67p5q4 := by
  apply clean; decide +kernel

private theorem w67p5_done : Done 67 w67p5 := by
  apply consume (r:=((w67p5q0 ++ w67p5q1) ++ (w67p5q2 ++ (w67p5q3 ++ w67p5q4))))
  · decide +kernel
  · exact (merge (merge w67p5q0_ok w67p5q1_ok) (merge w67p5q2_ok (merge w67p5q3_ok w67p5q4_ok)))

private def w67p6 : List Counts := block 1 0xcb3b860

private def w67p6q0 : List Slot := packet 18 0x5812032cee180c6400cb3b8603950032cee18104400cb3b86048d0032cee18142400cb3b8605850032cee180c7380cb3b860398e032cee18105380cb3b860490e032cee18143380cb3b860588e032cee180e7300cb3b860418c032cee18125300cb3b860510c032cee18163300cb3b860

private theorem w67p6q0_ok : Clean w67p6q0 := by
  apply clean; decide +kernel

private def w67p6q1 : List Slot := packet 14 0x4056032cee18120580cb3b8602954032cee180c4500cb3b86038d4032cee18102500cb3b8604854032cee18140500cb3b8602992032cee180c5480cb3b8603912032cee18103480cb3b8604892032cee18141480cb3b860

private theorem w67p6q1_ok : Clean w67p6q1 := by
  apply clean; decide +kernel

private def w67p6q2 : List Slot := packet 5 0x100600cb3b8602156032cee180a4580cb3b86030d6032cee180e2580cb3b860

private theorem w67p6q2_ok : Clean w67p6q2 := by
  apply clean; decide +kernel

private def w67p6q3 : List Slot := packet 2 0x3098032cee180e1600cb3b860

private theorem w67p6q3_ok : Clean w67p6q3 := by
  apply clean; decide +kernel

private def w67p6q4 : List Slot := packet 1 0xa3600cb3b860

private theorem w67p6q4_ok : Clean w67p6q4 := by
  apply clean; decide +kernel

private def w67p6q5 : List Slot := packet 1 0x84600cb3b860

private theorem w67p6q5_ok : Clean w67p6q5 := by
  apply clean; decide +kernel

private def w67p6q6 : List Slot := packet 2 0x305a032cee180e0680cb3b860

private theorem w67p6q6_ok : Clean w67p6q6 := by
  apply clean; decide +kernel

private def w67p6q7 : List Slot := packet 1 0xa2680cb3b860

private theorem w67p6q7_ok : Clean w67p6q7 := by
  apply clean; decide +kernel

private def w67p6q8 : List Slot := packet 1 0x83680cb3b860

private theorem w67p6q8_ok : Clean w67p6q8 := by
  apply clean; decide +kernel

private def w67p6q9 : List Slot := packet 2 0x301c032cee18064680cb3b860

private theorem w67p6q9_ok : Clean w67p6q9 := by
  apply clean; decide +kernel

private def w67p6q10 : List Slot := packet 1 0xa1700cb3b860

private theorem w67p6q10_ok : Clean w67p6q10 := by
  apply clean; decide +kernel

private def w67p6q11 : List Slot := packet 1 0x82700cb3b860

private theorem w67p6q11_ok : Clean w67p6q11 := by
  apply clean; decide +kernel

private def w67p6q12 : List Slot := packet 10 0x4890132cee18141404cb3b8605810132cee180c6384cb3b860394e132cee18104384cb3b86048ce132cee18142384cb3b860584e132cee18063700cb3b860

private theorem w67p6q12_ok : Clean w67p6q12 := by
  apply clean; decide +kernel

private def w67p6q13 : List Slot := packet 14 0x30d4132cee180e2504cb3b8604054132cee18120504cb3b8602952132cee180c4484cb3b86038d2132cee18102484cb3b8604852132cee18140484cb3b8602990132cee180c5404cb3b8603910132cee18103404cb3b860

private theorem w67p6q13_ok : Clean w67p6q13 := by
  apply clean; decide +kernel

private def w67p6q14 : List Slot := packet 6 0x28d6132cee180c2584cb3b8603856132cee18100584cb3b8602154132cee180a4504cb3b860

private theorem w67p6q14_ok : Clean w67p6q14 := by
  apply clean; decide +kernel

private def w67p6q15 : List Slot := packet 3 0xc1604cb3b8603818132cee18084584cb3b860

private theorem w67p6q15_ok : Clean w67p6q15 := by
  apply clean; decide +kernel

private def w67p6q16 : List Slot := packet 1 0xa2604cb3b860

private theorem w67p6q16_ok : Clean w67p6q16 := by
  apply clean; decide +kernel

private def w67p6q17 : List Slot := packet 1 0x83604cb3b860

private theorem w67p6q17_ok : Clean w67p6q17 := by
  apply clean; decide +kernel

private def w67p6q18 : List Slot := packet 2 0x301a132cee18064604cb3b860

private theorem w67p6q18_ok : Clean w67p6q18 := by
  apply clean; decide +kernel

private def w67p6q19 : List Slot := packet 1 0xa1684cb3b860

private theorem w67p6q19_ok : Clean w67p6q19 := by
  apply clean; decide +kernel

private def w67p6q20 : List Slot := packet 1 0x82684cb3b860

private theorem w67p6q20_ok : Clean w67p6q20 := by
  apply clean; decide +kernel

private def w67p6q21 : List Slot := packet 2 0x281c132cee18063684cb3b860

private theorem w67p6q21_ok : Clean w67p6q21 := by
  apply clean; decide +kernel

private def w67p6q22 : List Slot := packet 1 0x81704cb3b860

private theorem w67p6q22_ok : Clean w67p6q22 := by
  apply clean; decide +kernel

private def w67p6q23 : List Slot := packet 5 0x102408cb3b8604850232cee18140408cb3b86010dc132cee18062704cb3b860

private theorem w67p6q23_ok : Clean w67p6q23 := by
  apply clean; decide +kernel

private def w67p6q24 : List Slot := packet 13 0xa3508cb3b8603094232cee180e1508cb3b8604014232cee18085488cb3b8602912232cee180c3488cb3b8603892232cee18101488cb3b8604812232cee180a5408cb3b8603110232cee180e3408cb3b860

private theorem w67p6q24_ok : Clean w67p6q24 := by
  apply clean; decide +kernel

private def w67p6q25 : List Slot := packet 4 0x2896232cee180c1588cb3b8603816232cee18084508cb3b860

private theorem w67p6q25_ok : Clean w67p6q25 := by
  apply clean; decide +kernel

private def w67p6q26 : List Slot := packet 3 0xc0608cb3b8601916232cee18083588cb3b860

private theorem w67p6q26_ok : Clean w67p6q26 := by
  apply clean; decide +kernel

private def w67p6q27 : List Slot := packet 2 0x2098232cee180a1608cb3b860

private theorem w67p6q27_ok : Clean w67p6q27 := by
  apply clean; decide +kernel

private def w67p6q28 : List Slot := packet 2 0x281a232cee18063608cb3b860

private theorem w67p6q28_ok : Clean w67p6q28 := by
  apply clean; decide +kernel

private def w67p6q29 : List Slot := packet 1 0x81688cb3b860

private theorem w67p6q29_ok : Clean w67p6q29 := by
  apply clean; decide +kernel

private def w67p6q30 : List Slot := packet 2 0x10da232cee18062688cb3b860

private theorem w67p6q30_ok : Clean w67p6q30 := by
  apply clean; decide +kernel

private def w67p6q31 : List Slot := packet 3 0x42708cb3b860185c232cee18080708cb3b860

private theorem w67p6q31_ok : Clean w67p6q31 := by
  apply clean; decide +kernel

private def w67p6q32 : List Slot := packet 8 0x2894332cee180c150ccb3b8603814332cee1808448ccb3b86028d2332cee180c248ccb3b8603852332cee1810048ccb3b860

private theorem w67p6q32_ok : Clean w67p6q32 := by
  apply clean; decide +kernel

private def w67p6q33 : List Slot := packet 4 0x2856332cee180c058ccb3b8601914332cee1808350ccb3b860

private theorem w67p6q33_ok : Clean w67p6q33 := by
  apply clean; decide +kernel

private def w67p6q34 : List Slot := packet 2 0x18d6332cee1808258ccb3b860

private theorem w67p6q34_ok : Clean w67p6q34 := by
  apply clean; decide +kernel

private def w67p6q35 : List Slot := packet 2 0x2058332cee180a060ccb3b860

private theorem w67p6q35_ok : Clean w67p6q35 := by
  apply clean; decide +kernel

private def w67p6q36 : List Slot := packet 2 0x10d8332cee1806260ccb3b860

private theorem w67p6q36_ok : Clean w67p6q36 := by
  apply clean; decide +kernel

private def w67p6q37 : List Slot := packet 2 0x185a332cee1808068ccb3b860

private theorem w67p6q37_ok : Clean w67p6q37 := by
  apply clean; decide +kernel

private def w67p6q38 : List Slot := packet 4 0x89c332cee1804170ccb3b860181c332cee1804268ccb3b860

private theorem w67p6q38_ok : Clean w67p6q38 := by
  apply clean; decide +kernel

private theorem w67p6_done : Done 67 w67p6 := by
  apply consume (r:=(((((w67p6q0 ++ w67p6q1) ++ (w67p6q2 ++ w67p6q3)) ++ ((w67p6q4 ++ w67p6q5) ++ (w67p6q6 ++ (w67p6q7 ++ w67p6q8)))) ++ (((w67p6q9 ++ w67p6q10) ++ (w67p6q11 ++ (w67p6q12 ++ w67p6q13))) ++ ((w67p6q14 ++ w67p6q15) ++ (w67p6q16 ++ (w67p6q17 ++ w67p6q18))))) ++ ((((w67p6q19 ++ w67p6q20) ++ (w67p6q21 ++ (w67p6q22 ++ w67p6q23))) ++ ((w67p6q24 ++ w67p6q25) ++ (w67p6q26 ++ (w67p6q27 ++ w67p6q28)))) ++ (((w67p6q29 ++ w67p6q30) ++ (w67p6q31 ++ (w67p6q32 ++ w67p6q33))) ++ ((w67p6q34 ++ w67p6q35) ++ (w67p6q36 ++ (w67p6q37 ++ w67p6q38)))))))
  · decide +kernel
  · exact (merge (merge (merge (merge (merge w67p6q0_ok w67p6q1_ok) (merge w67p6q2_ok w67p6q3_ok)) (merge (merge w67p6q4_ok w67p6q5_ok) (merge w67p6q6_ok (merge w67p6q7_ok w67p6q8_ok)))) (merge (merge (merge w67p6q9_ok w67p6q10_ok) (merge w67p6q11_ok (merge w67p6q12_ok w67p6q13_ok))) (merge (merge w67p6q14_ok w67p6q15_ok) (merge w67p6q16_ok (merge w67p6q17_ok w67p6q18_ok))))) (merge (merge (merge (merge w67p6q19_ok w67p6q20_ok) (merge w67p6q21_ok (merge w67p6q22_ok w67p6q23_ok))) (merge (merge w67p6q24_ok w67p6q25_ok) (merge w67p6q26_ok (merge w67p6q27_ok w67p6q28_ok)))) (merge (merge (merge w67p6q29_ok w67p6q30_ok) (merge w67p6q31_ok (merge w67p6q32_ok w67p6q33_ok))) (merge (merge w67p6q34_ok w67p6q35_ok) (merge w67p6q36_ok (merge w67p6q37_ok w67p6q38_ok))))))

theorem width67 : Clean (openings 67) := by
  have e : profiles (startRank 67) = ((w67p0 ++ (w67p1 ++ w67p2)) ++ ((w67p3 ++ w67p4) ++ (w67p5 ++ w67p6))) := by decide +kernel
  unfold openings
  rw [e]
  exact (combine_done (combine_done w67p0_done (combine_done w67p1_done w67p2_done)) (combine_done (combine_done w67p3_done w67p4_done) (combine_done w67p5_done w67p6_done)))

end Ternary.Thorn
