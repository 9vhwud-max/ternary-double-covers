import Ternary.ThornIndex

/-! Width 65: equality of each intermediate list, then kernel checks of every split. -/
namespace Ternary.Thorn
set_option maxHeartbeats 4400000
set_option maxRecDepth 4096

set_option maxHeartbeats 85000000
set_option maxRecDepth 28000
set_option Elab.async false


private def w65p0 : List Counts := block 2 0x2b52a108ac70520

private theorem w65p0_done : Done 65 w65p0 := by
  apply consume (r:=[])
  · decide +kernel
  · apply clean; decide +kernel

private def w65p1 : List Counts := block 2 0x2b547208ad518e0

private def w65p1q0 : List Slot := packet 2 0x41c802b54638126200ad518e0

private theorem w65p1q0_ok : Clean w65p1q0 := by
  apply clean; decide +kernel

private def w65p1q1 : List Slot := packet 5 0x106280ad51c82398c02b54638124300ad518e0418a02b546380e8200ad518e0

private theorem w65p1q1_ok : Clean w65p1q1 := by
  apply clean; decide +kernel

private theorem w65p1_done : Done 65 w65p1 := by
  apply consume (r:=(w65p1q0 ++ w65p1q1))
  · decide +kernel
  · exact (merge w65p1q0_ok w65p1q1_ok)

private def w65p2 : List Counts := block 4 0x2b581408ad601602b564308ad58d20

private def w65p2q0 : List Slot := packet 3 0x127180ad590c23a4602b56348127180ad58d20

private theorem w65p2q0_ok : Clean w65p2q0 := by
  apply clean; decide +kernel

private def w65p2q1 : List Slot := packet 4 0x3a8022b58058128008ad601603a4602b56430908180ad590c2

private theorem w65p2q1_ok : Clean w65p2q1 := by
  apply clean; decide +kernel

private theorem w65p2_done : Done 65 w65p2 := by
  apply consume (r:=(w65p2q0 ++ w65p2q1))
  · decide +kernel
  · exact (merge w65p2q0_ok w65p2q1_ok)

private def w65p3 : List Counts := block 2 0x2b8af008ae2b860

private def w65p3q0 : List Slot := packet 2 0x490c02b8ae18143300ae2b860

private theorem w65p3q0_ok : Clean w65p3q0 := by
  apply clean; decide +kernel

private def w65p3q1 : List Slot := packet 3 0x123380ae2b860508e02b8ae18105300ae2b860

private theorem w65p3q1_ok : Clean w65p3q1 := by
  apply clean; decide +kernel

private def w65p3q2 : List Slot := packet 5 0x121480ae2b86040d002b8ae18122400ae2b860505002b8ae18104380ae2b860

private theorem w65p3q2_ok : Clean w65p3q2 := by
  apply clean; decide +kernel

private def w65p3q3 : List Slot := packet 6 0x385602b8ae18100580ae2b860389402b8ae18101500ae2b860481402b8ae18102480ae2b860

private theorem w65p3q3_ok : Clean w65p3q3 := by
  apply clean; decide +kernel

private def w65p3q4 : List Slot := packet 1 0xe0600ae2b860

private theorem w65p3q4_ok : Clean w65p3q4 := by
  apply clean; decide +kernel

private def w65p3q5 : List Slot := packet 10 0x201e02b8af008a0700ae2bc02301a02b8af008e0600ae2bc02401602b8af00920500ae2bc02409202b8af008a0700ae2b860301a02b8ae180c1600ae2b860

private theorem w65p3q5_ok : Clean w65p3q5 := by
  apply clean; decide +kernel

private theorem w65p3_done : Done 65 w65p3 := by
  apply consume (r:=((w65p3q0 ++ (w65p3q1 ++ w65p3q2)) ++ (w65p3q3 ++ (w65p3q4 ++ w65p3q5))))
  · decide +kernel
  · exact (merge (merge w65p3q0_ok (merge w65p3q1_ok w65p3q2_ok)) (merge w65p3q3_ok (merge w65p3q4_ok w65p3q5_ok)))

private def w65p4 : List Counts := block 1 0xae32ca0

private def w65p4q0 : List Slot := packet 2 0x494a02b8cb28144280ae32ca0

private theorem w65p4q0_ok : Clean w65p4q0 := by
  apply clean; decide +kernel

private def w65p4q1 : List Slot := packet 3 0x124300ae32ca050cc02b8cb28106280ae32ca0

private theorem w65p4q1_ok : Clean w65p4q1 := by
  apply clean; decide +kernel

private def w65p4q2 : List Slot := packet 8 0x481402b8cb28102480ae32ca040d002b8cb28122400ae32ca0410e02b8cb28123380ae32ca0508e02b8cb28105300ae32ca0

private theorem w65p4q2_ok : Clean w65p4q2 := by
  apply clean; decide +kernel

private def w65p4q3 : List Slot := packet 4 0x301622b8cb280c2580ae32ca0401602b8cb280e2500ae32ca0

private theorem w65p4q3_ok : Clean w65p4q3 := by
  apply clean; decide +kernel

private theorem w65p4_done : Done 65 w65p4 := by
  apply consume (r:=((w65p4q0 ++ w65p4q1) ++ (w65p4q2 ++ w65p4q3)))
  · decide +kernel
  · exact (merge (merge w65p4q0_ok w65p4q1_ok) (merge w65p4q2_ok w65p4q3_ok))

private def w65p5 : List Counts := block 1 0xae33042

private def w65p5q0 : List Slot := packet 5 0xc0604ae33042381802b8cc10900580ae33042481402b8cc10923380ae33042

private theorem w65p5q0_ok : Clean w65p5q0 := by
  apply clean; decide +kernel

private theorem w65p5_done : Done 65 w65p5 := by
  apply consume (r:=w65p5q0)
  · decide +kernel
  · exact w65p5q0_ok

private def w65p6 : List Counts := block 1 0xae3a0e0

private def w65p6q0 : List Slot := packet 2 0x498802b8e838145200ae3a0e0

private theorem w65p6q0_ok : Clean w65p6q0 := by
  apply clean; decide +kernel

private def w65p6q1 : List Slot := packet 5 0x143300ae3a0e0418a02b8e838125280ae3a0e0510a02b8e838107200ae3a0e0

private theorem w65p6q1_ok : Clean w65p6q1 := by
  apply clean; decide +kernel

private def w65p6q2 : List Slot := packet 4 0x40d002b8e838123380ae3a0e0414c02b8e838124300ae3a0e0

private theorem w65p6q2_ok : Clean w65p6q2 := by
  apply clean; decide +kernel

private theorem w65p6_done : Done 65 w65p6 := by
  apply consume (r:=(w65p6q0 ++ (w65p6q1 ++ w65p6q2)))
  · decide +kernel
  · exact (merge w65p6q0_ok (merge w65p6q1_ok w65p6q2_ok))

private def w65p7 : List Counts := block 2 0x2b8ea090ae3a482

private def w65p7q0 : List Slot := packet 4 0x481402b8ea09106280ae3a482494a02b8e920944280ae3a482

private theorem w65p7q0_ok : Clean w65p7q0 := by
  apply clean; decide +kernel

private theorem w65p7_done : Done 65 w65p7 := by
  apply consume (r:=w65p7q0)
  · decide +kernel
  · exact w65p7q0_ok

private def w65p8 : List Counts := block 2 0x2b906308ae41520

private def w65p8q0 : List Slot := packet 2 0x49c602b90548146180ae41520

private theorem w65p8q0_ok : Clean w65p8q0 := by
  apply clean; decide +kernel

private def w65p8q1 : List Slot := packet 5 0x146180ae418c2418a02b90548144280ae41520498802b90548108180ae41520

private theorem w65p8q1_ok : Clean w65p8q1 := by
  apply clean; decide +kernel

private def w65p8q2 : List Slot := packet 3 0x126200ae418c2420602b90630927180ae418c2

private theorem w65p8q2_ok : Clean w65p8q2 := by
  apply clean; decide +kernel

private theorem w65p8_done : Done 65 w65p8 := by
  apply consume (r:=(w65p8q0 ++ (w65p8q1 ++ w65p8q2)))
  · decide +kernel
  · exact (merge w65p8q0_ok (merge w65p8q1_ok w65p8q2_ok))

private def w65p9 : List Counts := block 4 0x2b924290ae48d022b922580ae41c64

private def w65p9q0 : List Slot := packet 5 0x109008ae489604a0022b92258147008ae48960424402b92258147100ae48960

private theorem w65p9q0_ok : Clean w65p9q0 := by
  apply clean; decide +kernel

private def w65p9q1 : List Slot := packet 3 0x109100ae48d024a0402b92340947100ae48d02

private theorem w65p9q1_ok : Clean w65p9q1 := by
  apply clean; decide +kernel

private theorem w65p9_done : Done 65 w65p9 := by
  apply consume (r:=(w65p9q0 ++ w65p9q1))
  · decide +kernel
  · exact (merge w65p9q0_ok w65p9q1_ok)

private def w65p10 : List Counts := block 3 0xaf144022bc50180ae50142

private def w65p10q0 : List Slot := packet 4 0x584e02bc5018162300af14060428012b94050948004ae50142

private theorem w65p10q0_ok : Clean w65p10q0 := by
  apply clean; decide +kernel

private def w65p10q1 : List Slot := packet 4 0x489002bc5018141400af14060581002bc5018142380af14060

private theorem w65p10q1_ok : Clean w65p10q1 := by
  apply clean; decide +kernel

private def w65p10q2 : List Slot := packet 5 0x101500af14060481402bc5018102480af14060485202bc5018140480af14060

private theorem w65p10q2_ok : Clean w65p10q2 := by
  apply clean; decide +kernel

private def w65p10q3 : List Slot := packet 12 0x301a02bc51008e0600af14402401602bc5100920500af14402409202bc5100921480af14402501202bc5100920408af14060281c02bc50180c0680af14060381802bc5018100580af14060

private theorem w65p10q3_ok : Clean w65p10q3 := by
  apply clean; decide +kernel

private def w65p10q4 : List Slot := packet 1 0xa0700af14402

private theorem w65p10q4_ok : Clean w65p10q4 := by
  apply clean; decide +kernel

private theorem w65p10_done : Done 65 w65p10 := by
  apply consume (r:=((w65p10q0 ++ w65p10q1) ++ (w65p10q2 ++ (w65p10q3 ++ w65p10q4))))
  · decide +kernel
  · exact (merge (merge w65p10q0_ok w65p10q1_ok) (merge w65p10q2_ok (merge w65p10q3_ok w65p10q4_ok)))

private def w65p11 : List Counts := block 2 0x2bc6e108af1b4a0

private def w65p11q0 : List Slot := packet 3 0x143300af1b4a0588c02bc6d28163280af1b4a0

private theorem w65p11q0_ok : Clean w65p11q0 := by
  apply clean; decide +kernel

private def w65p11q1 : List Slot := packet 6 0x501202bc6d28122400af1b4a0505002bc6d28123380af1b4a0508e02bc6d28161380af1b4a0

private theorem w65p11q1_ok : Clean w65p11q1 := by
  apply clean; decide +kernel

private def w65p11q2 : List Slot := packet 12 0x501202bc6e10922400af1b84248ce02bc6e10942380af1b842301a02bc6d280e0600af1b4a0385602bc6d28100580af1b4a0405402bc6d28120500af1b4a0409202bc6d28121480af1b4a0

private theorem w65p11q2_ok : Clean w65p11q2 := by
  apply clean; decide +kernel

private def w65p11q3 : List Slot := packet 5 0xa0700af1b842301a02bc6e108e0600af1b842401602bc6e10920500af1b842

private theorem w65p11q3_ok : Clean w65p11q3 := by
  apply clean; decide +kernel

private theorem w65p11_done : Done 65 w65p11 := by
  apply consume (r:=((w65p11q0 ++ w65p11q1) ++ (w65p11q2 ++ w65p11q3)))
  · decide +kernel
  · exact (merge (merge w65p11q0_ok w65p11q1_ok) (merge w65p11q2_ok w65p11q3_ok))

private def w65p12 : List Counts := block 2 0x2bc8b208af228e0

private def w65p12q0 : List Slot := packet 3 0x144280af228e058ca02bc8a38164200af228e0

private theorem w65p12q0_ok : Clean w65p12q0 := by
  apply clean; decide +kernel

private def w65p12q1 : List Slot := packet 10 0x389402bc8a38120500af228e0409202bc8a38140480af228e0489002bc8a38123380af228e0508e02bc8a38124300af228e050cc02bc8a38162300af228e0

private theorem w65p12q1_ok : Clean w65p12q1 := by
  apply clean; decide +kernel

private def w65p12q2 : List Slot := packet 8 0x381612bc8b20900580af22c82481402bc8b20940480af22c8250cc02bc8b20944280af22c8258ca02bc8b208e0508af228e0

private theorem w65p12q2_ok : Clean w65p12q2 := by
  apply clean; decide +kernel

private theorem w65p12_done : Done 65 w65p12 := by
  apply consume (r:=(w65p12q0 ++ (w65p12q1 ++ w65p12q2)))
  · decide +kernel
  · exact (merge w65p12q0_ok (merge w65p12q1_ok w65p12q2_ok))

private def w65p13 : List Counts := block 2 0x2bca7480af23024

private def w65p13q0 : List Slot := packet 6 0x590802bca748165180af29d20381802bc8c09100580af23024481402bc8c09140480af23024

private theorem w65p13q0_ok : Clean w65p13q0 := by
  apply clean; decide +kernel

private def w65p13q1 : List Slot := packet 6 0x48ce02bca748143300af29d20494a02bca748144280af29d2058ca02bca748145200af29d20

private theorem w65p13q1_ok : Clean w65p13q1 := by
  apply clean; decide +kernel

private theorem w65p13_done : Done 65 w65p13 := by
  apply consume (r:=(w65p13q0 ++ w65p13q1))
  · decide +kernel
  · exact (merge w65p13q0_ok w65p13q1_ok)

private def w65p14 : List Counts := block 3 0xaf2a8062bca9190af2a0c2

private def w65p14q0 : List Slot := packet 6 0x481402bcaa01940480af2a806501202bca919145200af2a0c2590802bca830965180af2a0c2

private theorem w65p14q0_ok : Clean w65p14q0 := by
  apply clean; decide +kernel

private theorem w65p14_done : Done 65 w65p14 := by
  apply consume (r:=w65p14q0)
  · decide +kernel
  · exact w65p14q0_ok

private def w65p15 : List Counts := block 3 0xaf318a42bcc5408af31160

private def w65p15q0 : List Slot := packet 6 0x598402bcc540966008af31160498802bcc458164200af31160518602bcc458166100af31160

private theorem w65p15q0_ok : Clean w65p15q0 := by
  apply clean; decide +kernel

private def w65p15q1 : List Slot := packet 1 0x146180af31502

private theorem w65p15q1_ok : Clean w65p15q1 := by
  apply clean; decide +kernel

private theorem w65p15_done : Done 65 w65p15 := by
  apply consume (r:=(w65p15q0 ++ w65p15q1))
  · decide +kernel
  · exact (merge w65p15q0_ok w65p15q1_ok)

private def w65p16 : List Counts := block 5 0xb00b0e02c010108b003ca02bce2508af385a0

private def w65p16q0 : List Slot := packet 4 0x600e02c00f28167004af3894259c202bce250967080af385a0

private theorem w65p16q0_ok : Clean w65p16q0 := by
  apply clean; decide +kernel

private def w65p16q1 : List Slot := packet 8 0x581002c01010940388b003ca0301a02c00f280e0600b003ca0401602c00f28120500b003ca0501202c00f28160400b003ca0

private theorem w65p16q1_ok : Clean w65p16q1 := by
  apply clean; decide +kernel

private def w65p16q2 : List Slot := packet 11 0x140480b00b0e0505002c02c38160400b00b0e0584e02c02c38181300b00b0e0501012c010108c0680b004042381802c01010900580b004042481402c01010940480b004042

private theorem w65p16q2_ok : Clean w65p16q2 := by
  apply clean; decide +kernel

private def w65p16q3 : List Slot := packet 5 0xe0600b00b0e0401602c02c38101500b00b0e0481402c02c38121480b00b0e0

private theorem w65p16q3_ok : Clean w65p16q3 := by
  apply clean; decide +kernel

private theorem w65p16_done : Done 65 w65p16 := by
  apply consume (r:=((w65p16q0 ++ w65p16q1) ++ (w65p16q2 ++ w65p16q3)))
  · decide +kernel
  · exact (merge (merge w65p16q0_ok w65p16q1_ok) (merge w65p16q2_ok w65p16q3_ok))

private def w65p17 : List Counts := block 4 0x2c04a308b0125202c02e090b00b482

private def w65p17q0 : List Slot := packet 14 0x508e02c04948162300b012520608a02c049480c0680b00b824381802c02e09100580b00b824481402c02e09140480b00b824301a02c02d208e0600b00b482401602c02d20920500b00b482501202c02d20960400b00b482

private theorem w65p17q0_ok : Clean w65p17q0 := by
  apply clean; decide +kernel

private def w65p17q1 : List Slot := packet 9 0x100504b0128c2481402c04a30940480b0128c2581002c04a30900488b012520409202c04948140480b012520489002c04948160400b012520

private theorem w65p17q1_ok : Clean w65p17q1 := by
  apply clean; decide +kernel

private theorem w65p17_done : Done 65 w65p17 := by
  apply consume (r:=(w65p17q0 ++ w65p17q1))
  · decide +kernel
  · exact (merge w65p17q0_ok w65p17q1_ok)

private def w65p18 : List Counts := block 4 0x2c083680b019d022c066580b012c64

private def w65p18q0 : List Slot := packet 8 0x610602c08368143300b01996058ca02c06658183200b019960401602c04b19120500b012c64501202c04b19160400b012c64

private theorem w65p18q0_ok : Clean w65p18q0 := by
  apply clean; decide +kernel

private theorem w65p18_done : Done 65 w65p18 := by
  apply consume (r:=w65p18q0)
  · decide +kernel
  · exact w65p18q0_ok

private def w65p19 : List Counts := block 3 0xca5a84232601480b102160

private def w65p19q0 : List Slot := packet 3 0x120408b102160581002c40858180380b102160

private theorem w65p19q0_ok : Clean w65p19q0 := by
  apply clean; decide +kernel

private theorem w65p19_done : Done 65 w65p19 := by
  apply consume (r:=w65p19q0)
  · decide +kernel
  · exact w65p19q0_ok

private def w65p20 : List Counts := block 2 0x32987208ca618e0

private def w65p20q0 : List Slot := packet 1 0x106200ca618e0

private theorem w65p20q0_ok : Clean w65p20q0 := by
  apply clean; decide +kernel

private def w65p20q1 : List Slot := packet 1 0xe7200ca618e0

private theorem w65p20q1_ok : Clean w65p20q1 := by
  apply clean; decide +kernel

private def w65p20q2 : List Slot := packet 2 0x398a032986380c8200ca618e0

private theorem w65p20q2_ok : Clean w65p20q2 := by
  apply clean; decide +kernel

private def w65p20q3 : List Slot := packet 3 0xe6280ca61c82318c03298638104300ca618e0

private theorem w65p20q3_ok : Clean w65p20q3 := by
  apply clean; decide +kernel

private theorem w65p20_done : Done 65 w65p20 := by
  apply consume (r:=((w65p20q0 ++ w65p20q1) ++ (w65p20q2 ++ w65p20q3)))
  · decide +kernel
  · exact (merge (merge w65p20q0_ok w65p20q1_ok) (merge w65p20q2_ok w65p20q3_ok))

private def w65p21 : List Counts := block 4 0x329c1408ca70160329a4308ca68d20

private def w65p21q0 : List Slot := packet 1 0x107180ca68d20

private theorem w65p21q0_ok : Clean w65p21q0 := by
  apply clean; decide +kernel

private def w65p21q1 : List Slot := packet 6 0x32802329c058108008ca7016032460329a4308e8180ca690c241c60329a4308c9180ca68d20

private theorem w65p21q1_ok : Clean w65p21q1 := by
  apply clean; decide +kernel

private theorem w65p21_done : Done 65 w65p21 := by
  apply consume (r:=(w65p21q0 ++ w65p21q1))
  · decide +kernel
  · exact (merge w65p21q0_ok w65p21q1_ok)

private def w65p22 : List Counts := block 1 0xcb3b860

private def w65p22q0 : List Slot := packet 1 0x123300cb3b860

private theorem w65p22q0_ok : Clean w65p22q0 := by
  apply clean; decide +kernel

private def w65p22q1 : List Slot := packet 1 0x104300cb3b860

private theorem w65p22q1_ok : Clean w65p22q1 := by
  apply clean; decide +kernel

private def w65p22q2 : List Slot := packet 3 0x103380cb3b860488e032cee180e5300cb3b860

private theorem w65p22q2_ok : Clean w65p22q2 := by
  apply clean; decide +kernel

private def w65p22q3 : List Slot := packet 5 0x101480cb3b86038d0032cee18102400cb3b8604850032cee180e4380cb3b860

private theorem w65p22q3_ok : Clean w65p22q3 := by
  apply clean; decide +kernel

private def w65p22q4 : List Slot := packet 1 0xe2480cb3b860

private theorem w65p22q4_ok : Clean w65p22q4 := by
  apply clean; decide +kernel

private def w65p22q5 : List Slot := packet 1 0x100500cb3b860

private theorem w65p22q5_ok : Clean w65p22q5 := by
  apply clean; decide +kernel

private def w65p22q6 : List Slot := packet 2 0x3094032cee180e1500cb3b860

private theorem w65p22q6_ok : Clean w65p22q6 := by
  apply clean; decide +kernel

private def w65p22q7 : List Slot := packet 1 0xe0580cb3b860

private theorem w65p22q7_ok : Clean w65p22q7 := by
  apply clean; decide +kernel

private def w65p22q8 : List Slot := packet 1 0xc1580cb3b860

private theorem w65p22q8_ok : Clean w65p22q8 := by
  apply clean; decide +kernel

private def w65p22q9 : List Slot := packet 1 0xc0600cb3b860

private theorem w65p22q9_ok : Clean w65p22q9 := by
  apply clean; decide +kernel

private def w65p22q10 : List Slot := packet 1 0xa1600cb3b860

private theorem w65p22q10_ok : Clean w65p22q10 := by
  apply clean; decide +kernel

private def w65p22q11 : List Slot := packet 1 0xa0680cb3b860

private theorem w65p22q11_ok : Clean w65p22q11 := by
  apply clean; decide +kernel

private def w65p22q12 : List Slot := packet 1 0x80700cb3b860

private theorem w65p22q12_ok : Clean w65p22q12 := by
  apply clean; decide +kernel

private theorem w65p22_done : Done 65 w65p22 := by
  apply consume (r:=(((w65p22q0 ++ (w65p22q1 ++ w65p22q2)) ++ (w65p22q3 ++ (w65p22q4 ++ w65p22q5))) ++ ((w65p22q6 ++ (w65p22q7 ++ w65p22q8)) ++ ((w65p22q9 ++ w65p22q10) ++ (w65p22q11 ++ w65p22q12)))))
  · decide +kernel
  · exact (merge (merge (merge w65p22q0_ok (merge w65p22q1_ok w65p22q2_ok)) (merge w65p22q3_ok (merge w65p22q4_ok w65p22q5_ok))) (merge (merge w65p22q6_ok (merge w65p22q7_ok w65p22q8_ok)) (merge (merge w65p22q9_ok w65p22q10_ok) (merge w65p22q11_ok w65p22q12_ok))))

private def w65p23 : List Counts := block 1 0xcb3bc02

private def w65p23q0 : List Slot := packet 2 0x4014032cef008e2480cb3bc02

private theorem w65p23q0_ok : Clean w65p23q0 := by
  apply clean; decide +kernel

private def w65p23q1 : List Slot := packet 1 0xe0580cb3bc02

private theorem w65p23q1_ok : Clean w65p23q1 := by
  apply clean; decide +kernel

private def w65p23q2 : List Slot := packet 1 0xc0600cb3bc02

private theorem w65p23q2_ok : Clean w65p23q2 := by
  apply clean; decide +kernel

private def w65p23q3 : List Slot := packet 1 0xa0680cb3bc02

private theorem w65p23q3_ok : Clean w65p23q3 := by
  apply clean; decide +kernel

private def w65p23q4 : List Slot := packet 2 0x181e032cef00880700cb3bc02

private theorem w65p23q4_ok : Clean w65p23q4 := by
  apply clean; decide +kernel

private theorem w65p23_done : Done 65 w65p23 := by
  apply consume (r:=((w65p23q0 ++ w65p23q1) ++ (w65p23q2 ++ (w65p23q3 ++ w65p23q4))))
  · decide +kernel
  · exact (merge (merge w65p23q0_ok w65p23q1_ok) (merge w65p23q2_ok (merge w65p23q3_ok w65p23q4_ok)))

private def w65p24 : List Counts := block 1 0xcb42ca0

private def w65p24q0 : List Slot := packet 1 0x124280cb42ca0

private theorem w65p24q0_ok : Clean w65p24q0 := by
  apply clean; decide +kernel

private def w65p24q1 : List Slot := packet 1 0x105280cb42ca0

private theorem w65p24q1_ok : Clean w65p24q1 := by
  apply clean; decide +kernel

private def w65p24q2 : List Slot := packet 2 0x48cc032d0b280e6280cb42ca0

private theorem w65p24q2_ok : Clean w65p24q2 := by
  apply clean; decide +kernel

private def w65p24q3 : List Slot := packet 3 0x122380cb42ca0394c032d0b28104300cb42ca0

private theorem w65p24q3_ok : Clean w65p24q3 := by
  apply clean; decide +kernel

private def w65p24q4 : List Slot := packet 5 0xe2480cb42ca038d0032d0b28102400cb42ca0390e032d0b28103380cb42ca0

private theorem w65p24q4_ok : Clean w65p24q4 := by
  apply clean; decide +kernel

private def w65p24q5 : List Slot := packet 2 0x3094032d0b28100500cb42ca0

private theorem w65p24q5_ok : Clean w65p24q5 := by
  apply clean; decide +kernel

private def w65p24q6 : List Slot := packet 3 0xa0588cb42ca02896032d0b280e0580cb42ca0

private theorem w65p24q6_ok : Clean w65p24q6 := by
  apply clean; decide +kernel

private theorem w65p24_done : Done 65 w65p24 := by
  apply consume (r:=((w65p24q0 ++ (w65p24q1 ++ w65p24q2)) ++ ((w65p24q3 ++ w65p24q4) ++ (w65p24q5 ++ w65p24q6))))
  · decide +kernel
  · exact (merge (merge w65p24q0_ok (merge w65p24q1_ok w65p24q2_ok)) (merge (merge w65p24q3_ok w65p24q4_ok) (merge w65p24q5_ok w65p24q6_ok)))

private def w65p25 : List Counts := block 1 0xcb43042

private def w65p25q0 : List Slot := packet 5 0xa0604cb430423018032d0c108e0580cb430424014032d0c10903380cb43042

private theorem w65p25q0_ok : Clean w65p25q0 := by
  apply clean; decide +kernel

private theorem w65p25_done : Done 65 w65p25 := by
  apply consume (r:=w65p25q0)
  · decide +kernel
  · exact w65p25q0_ok

private def w65p26 : List Counts := block 1 0xcb4a0e0

private def w65p26q0 : List Slot := packet 2 0x4188032d2838125200cb4a0e0

private theorem w65p26q0_ok : Clean w65p26q0 := by
  apply clean; decide +kernel

private def w65p26q1 : List Slot := packet 2 0x490a032d28380e7200cb4a0e0

private theorem w65p26q1_ok : Clean w65p26q1 := by
  apply clean; decide +kernel

private def w65p26q2 : List Slot := packet 5 0xe5300cb4a0e0410c032d2838123300cb4a0e0398a032d2838105280cb4a0e0

private theorem w65p26q2_ok : Clean w65p26q2 := by
  apply clean; decide +kernel

private def w65p26q3 : List Slot := packet 2 0x38d0032d2838103380cb4a0e0

private theorem w65p26q3_ok : Clean w65p26q3 := by
  apply clean; decide +kernel

private theorem w65p26_done : Done 65 w65p26 := by
  apply consume (r:=((w65p26q0 ++ w65p26q1) ++ (w65p26q2 ++ w65p26q3)))
  · decide +kernel
  · exact (merge (merge w65p26q0_ok w65p26q1_ok) (merge w65p26q2_ok w65p26q3_ok))

private def w65p27 : List Counts := block 2 0x32d2a090cb4a482

private def w65p27q0 : List Slot := packet 4 0x4014032d2a090e6280cb4a482414a032d2920924280cb4a482

private theorem w65p27q0_ok : Clean w65p27q0 := by
  apply clean; decide +kernel

private theorem w65p27_done : Done 65 w65p27 := by
  apply consume (r:=w65p27q0)
  · decide +kernel
  · exact w65p27q0_ok

private def w65p28 : List Counts := block 1 0xcb51520

private def w65p28q0 : List Slot := packet 2 0x41c6032d4548126180cb51520

private theorem w65p28q0_ok : Clean w65p28q0 := by
  apply clean; decide +kernel

private def w65p28q1 : List Slot := packet 4 0x398a032d4548124280cb515204188032d45480e8180cb51520

private theorem w65p28q1_ok : Clean w65p28q1 := by
  apply clean; decide +kernel

private theorem w65p28_done : Done 65 w65p28 := by
  apply consume (r:=(w65p28q0 ++ w65p28q1))
  · decide +kernel
  · exact (merge w65p28q0_ok w65p28q1_ok)

private def w65p29 : List Counts := block 3 0xcb5896032d47190cb518c2

private def w65p29q0 : List Slot := packet 4 0x4188032d46308e8180cb518c241c6032d4630926180cb518c2

private theorem w65p29q0_ok : Clean w65p29q0 := by
  apply clean; decide +kernel

private def w65p29q1 : List Slot := packet 5 0xe9008cb589604200232d6258127008cb589603a44032d6258127100cb58960

private theorem w65p29q1_ok : Clean w65p29q1 := by
  apply clean; decide +kernel

private theorem w65p29_done : Done 65 w65p29 := by
  apply consume (r:=(w65p29q0 ++ w65p29q1))
  · decide +kernel
  · exact (merge w65p29q0_ok w65p29q1_ok)

private def w65p30 : List Counts := block 3 0xcb6014232d64290cb58d02

private def w65p30q0 : List Slot := packet 5 0xea004cb601424a00132d80508e9100cb58d024204032d6340927100cb58d02

private theorem w65p30q0_ok : Clean w65p30q0 := by
  apply clean; decide +kernel

private theorem w65p30_done : Done 65 w65p30 := by
  apply consume (r:=w65p30q0)
  · decide +kernel
  · exact w65p30q0_ok

private def w65p31 : List Counts := block 2 0x33091008cc24060

private def w65p31q0 : List Slot := packet 2 0x48cc03309018142300cc24060

private theorem w65p31q0_ok : Clean w65p31q0 := by
  apply clean; decide +kernel

private def w65p31q1 : List Slot := packet 3 0x122380cc24060504e03309018104300cc24060

private theorem w65p31q1_ok : Clean w65p31q1 := by
  apply clean; decide +kernel

private def w65p31q2 : List Slot := packet 4 0x409003309018121400cc24060501003309018103380cc24060

private theorem w65p31q2_ok : Clean w65p31q2 := by
  apply clean; decide +kernel

private def w65p31q3 : List Slot := packet 1 0x120480cc24060

private theorem w65p31q3_ok : Clean w65p31q3 := by
  apply clean; decide +kernel

private def w65p31q4 : List Slot := packet 2 0x389203309018101480cc24060

private theorem w65p31q4_ok : Clean w65p31q4 := by
  apply clean; decide +kernel

private def w65p31q5 : List Slot := packet 1 0x100500cc24060

private theorem w65p31q5_ok : Clean w65p31q5 := by
  apply clean; decide +kernel

private def w65p31q6 : List Slot := packet 1 0xe1500cc24060

private theorem w65p31q6_ok : Clean w65p31q6 := by
  apply clean; decide +kernel

private def w65p31q7 : List Slot := packet 1 0xe0580cc24060

private theorem w65p31q7_ok : Clean w65p31q7 := by
  apply clean; decide +kernel

private def w65p31q8 : List Slot := packet 1 0xc0600cc24060

private theorem w65p31q8_ok : Clean w65p31q8 := by
  apply clean; decide +kernel

private def w65p31q9 : List Slot := packet 11 0x80700cc24402281a033091008c0600cc24402381603309100900500cc24402389203309100901480cc24402481203309100900408cc24060201c033090180a0680cc24060

private theorem w65p31q9_ok : Clean w65p31q9 := by
  apply clean; decide +kernel

private theorem w65p31_done : Done 65 w65p31 := by
  apply consume (r:=(((w65p31q0 ++ w65p31q1) ++ (w65p31q2 ++ (w65p31q3 ++ w65p31q4))) ++ ((w65p31q5 ++ w65p31q6) ++ (w65p31q7 ++ (w65p31q8 ++ w65p31q9)))))
  · decide +kernel
  · exact (merge (merge (merge w65p31q0_ok w65p31q1_ok) (merge w65p31q2_ok (merge w65p31q3_ok w65p31q4_ok))) (merge (merge w65p31q5_ok w65p31q6_ok) (merge w65p31q7_ok (merge w65p31q8_ok w65p31q9_ok))))

private def w65p32 : List Counts := block 1 0xcc2b4a0

private def w65p32q0 : List Slot := packet 2 0x490a0330ad28143280cc2b4a0

private theorem w65p32q0_ok : Clean w65p32q0 := by
  apply clean; decide +kernel

private def w65p32q1 : List Slot := packet 3 0x123300cc2b4a0508c0330ad28105280cc2b4a0

private theorem w65p32q1_ok : Clean w65p32q1 := by
  apply clean; decide +kernel

private def w65p32q2 : List Slot := packet 5 0x121400cc2b4a040ce0330ad28122380cc2b4a0504e0330ad28104300cc2b4a0

private theorem w65p32q2_ok : Clean w65p32q2 := by
  apply clean; decide +kernel

private def w65p32q3 : List Slot := packet 7 0xe0580cc2b4a038540330ad28100500cc2b4a038920330ad28101480cc2b4a048120330ad28102400cc2b4a0

private theorem w65p32q3_ok : Clean w65p32q3 := by
  apply clean; decide +kernel

private def w65p32q4 : List Slot := packet 1 0xc1580cc2b4a0

private theorem w65p32q4_ok : Clean w65p32q4 := by
  apply clean; decide +kernel

private def w65p32q5 : List Slot := packet 1 0xc0600cc2b4a0

private theorem w65p32q5_ok : Clean w65p32q5 := by
  apply clean; decide +kernel

private def w65p32q6 : List Slot := packet 1 0xa0680cc2b4a0

private theorem w65p32q6_ok : Clean w65p32q6 := by
  apply clean; decide +kernel

private theorem w65p32_done : Done 65 w65p32 := by
  apply consume (r:=((w65p32q0 ++ (w65p32q1 ++ w65p32q2)) ++ ((w65p32q3 ++ w65p32q4) ++ (w65p32q5 ++ w65p32q6))))
  · decide +kernel
  · exact (merge (merge w65p32q0_ok (merge w65p32q1_ok w65p32q2_ok)) (merge (merge w65p32q3_ok w65p32q4_ok) (merge w65p32q5_ok w65p32q6_ok)))

private def w65p33 : List Counts := block 1 0xcc2b842

private def w65p33q0 : List Slot := packet 9 0x80700cc2b842281a0330ae108c0600cc2b84238160330ae10900500cc2b84248120330ae10902400cc2b84240ce0330ae10922380cc2b842

private theorem w65p33q0_ok : Clean w65p33q0 := by
  apply clean; decide +kernel

private theorem w65p33_done : Done 65 w65p33 := by
  apply consume (r:=w65p33q0)
  · decide +kernel
  · exact w65p33q0_ok

private def w65p34 : List Counts := block 1 0xcc328e0

private def w65p34q0 : List Slot := packet 2 0x49480330ca38144200cc328e0

private theorem w65p34q0_ok : Clean w65p34q0 := by
  apply clean; decide +kernel

private def w65p34q1 : List Slot := packet 3 0x124280cc328e050ca0330ca38106200cc328e0

private theorem w65p34q1_ok : Clean w65p34q1 := by
  apply clean; decide +kernel

private def w65p34q2 : List Slot := packet 8 0x48120330ca38102400cc328e040ce0330ca38122380cc328e0410c0330ca38123300cc328e0508c0330ca38105280cc328e0

private theorem w65p34q2_ok : Clean w65p34q2 := by
  apply clean; decide +kernel

private def w65p34q3 : List Slot := packet 4 0x30142330ca380c2500cc328e040140330ca380e2480cc328e0

private theorem w65p34q3_ok : Clean w65p34q3 := by
  apply clean; decide +kernel

private theorem w65p34_done : Done 65 w65p34 := by
  apply consume (r:=((w65p34q0 ++ w65p34q1) ++ (w65p34q2 ++ w65p34q3)))
  · decide +kernel
  · exact (merge (merge w65p34q0_ok w65p34q1_ok) (merge w65p34q2_ok w65p34q3_ok))

private def w65p35 : List Counts := block 2 0x330cc090cc32c82

private def w65p35q0 : List Slot := packet 12 0x30180330cc090e0580cc3302440140330cc09120480cc3302430161330cb208e0580cc32c8240140330cb20920480cc32c8248cc0330cb20905280cc32c82490a0330cb20943280cc32c82

private theorem w65p35q0_ok : Clean w65p35q0 := by
  apply clean; decide +kernel

private theorem w65p35_done : Done 65 w65p35 := by
  apply consume (r:=w65p35q0)
  · decide +kernel
  · exact w65p35q0_ok

private def w65p36 : List Counts := block 1 0xcc39d20

private def w65p36q0 : List Slot := packet 2 0x49860330e748145180cc39d20

private theorem w65p36q0_ok : Clean w65p36q0 := by
  apply clean; decide +kernel

private def w65p36q1 : List Slot := packet 5 0x143280cc39d2041880330e748125200cc39d2051080330e748107180cc39d20

private theorem w65p36q1_ok : Clean w65p36q1 := by
  apply clean; decide +kernel

private def w65p36q2 : List Slot := packet 4 0x40ce0330e748123300cc39d20414a0330e748124280cc39d20

private theorem w65p36q2_ok : Clean w65p36q2 := by
  apply clean; decide +kernel

private theorem w65p36_done : Done 65 w65p36 := by
  apply consume (r:=(w65p36q0 ++ (w65p36q1 ++ w65p36q2)))
  · decide +kernel
  · exact (merge w65p36q0_ok (merge w65p36q1_ok w65p36q2_ok))

private def w65p37 : List Counts := block 2 0x330e9190cc3a0c2

private def w65p37q0 : List Slot := packet 6 0x41880330e830925200cc3a0c251080330e830907180cc3a0c249860330e830945180cc3a0c2

private theorem w65p37q0_ok : Clean w65p37q0 := by
  apply clean; decide +kernel

private def w65p37q1 : List Slot := packet 1 0x120480cc3a464

private theorem w65p37q1_ok : Clean w65p37q1 := by
  apply clean; decide +kernel

private theorem w65p37_done : Done 65 w65p37 := by
  apply consume (r:=(w65p37q0 ++ w65p37q1))
  · decide +kernel
  · exact (merge w65p37q0_ok w65p37q1_ok)

private def w65p38 : List Counts := block 2 0x33105408cc41160

private def w65p38q0 : List Slot := packet 2 0x49c403310458146100cc41160

private theorem w65p38q0_ok : Clean w65p38q0 := by
  apply clean; decide +kernel

private def w65p38q1 : List Slot := packet 7 0x108008cc4116049c023310458146008cc41160418803310458144200cc41160498603310458108100cc41160

private theorem w65p38q1_ok : Clean w65p38q1 := by
  apply clean; decide +kernel

private def w65p38q2 : List Slot := packet 4 0x498603310540908100cc4150249c403310540946100cc41502

private theorem w65p38q2_ok : Clean w65p38q2 := by
  apply clean; decide +kernel

private theorem w65p38_done : Done 65 w65p38 := by
  apply consume (r:=(w65p38q0 ++ (w65p38q1 ++ w65p38q2)))
  · decide +kernel
  · exact (merge w65p38q0_ok (merge w65p38q1_ok w65p38q2_ok))

private def w65p39 : List Counts := block 3 0xcd0cc0233432180cc485a0

private def w65p39q0 : List Slot := packet 2 0x424203312168147080cc485a0

private theorem w65p39q0_ok : Clean w65p39q0 := by
  apply clean; decide +kernel

private def w65p39q1 : List Slot := packet 3 0x141380cd0c860580e03343218161300cd0c860

private theorem w65p39q1_ok : Clean w65p39q1 := by
  apply clean; decide +kernel

private def w65p39q2 : List Slot := packet 3 0x120480cd0c860485003343218140400cd0c860

private theorem w65p39q2_ok : Clean w65p39q2 := by
  apply clean; decide +kernel

private def w65p39q3 : List Slot := packet 3 0xe0580cd0c860401403343218101480cd0c860

private theorem w65p39q3_ok : Clean w65p39q3 := by
  apply clean; decide +kernel

private def w65p39q4 : List Slot := packet 1 0xc0600cd0c860

private theorem w65p39q4_ok : Clean w65p39q4 := by
  apply clean; decide +kernel

private def w65p39q5 : List Slot := packet 6 0x3018033433008e0580cd0cc02401403343300901480cd0cc02481203343300900408cd0c860

private theorem w65p39q5_ok : Clean w65p39q5 := by
  apply clean; decide +kernel

private theorem w65p39_done : Done 65 w65p39 := by
  apply consume (r:=((w65p39q0 ++ (w65p39q1 ++ w65p39q2)) ++ (w65p39q3 ++ (w65p39q4 ++ w65p39q5))))
  · decide +kernel
  · exact (merge (merge w65p39q0_ok (merge w65p39q1_ok w65p39q2_ok)) (merge w65p39q3_ok (merge w65p39q4_ok w65p39q5_ok)))

private def w65p40 : List Counts := block 2 0x33450108cd13ca0

private def w65p40q0 : List Slot := packet 3 0x142300cd13ca0584c03344f28162280cd13ca0

private theorem w65p40q0_ok : Clean w65p40q0 := by
  apply clean; decide +kernel

private def w65p40q1 : List Slot := packet 4 0x501003344f28122380cd13ca0504e03344f28160380cd13ca0

private theorem w65p40q1_ok : Clean w65p40q1 := by
  apply clean; decide +kernel

private def w65p40q2 : List Slot := packet 8 0x281a03344f280c0600cd13ca0381603344f28100500cd13ca0405203344f28120480cd13ca0409003344f28121400cd13ca0

private theorem w65p40q2_ok : Clean w65p40q2 := by
  apply clean; decide +kernel

private def w65p40q3 : List Slot := packet 12 0x4810133450108a0680cd140423018033450108e0580cd14042401403345010920480cd14042409003345010921400cd14042501003345010922380cd14042504e03345010920388cd13ca0

private theorem w65p40q3_ok : Clean w65p40q3 := by
  apply clean; decide +kernel

private theorem w65p40_done : Done 65 w65p40 := by
  apply consume (r:=((w65p40q0 ++ w65p40q1) ++ (w65p40q2 ++ w65p40q3)))
  · decide +kernel
  · exact (merge (merge w65p40q0_ok w65p40q1_ok) (merge w65p40q2_ok w65p40q3_ok))

private def w65p41 : List Counts := block 2 0x3346d208cd1b0e0

private def w65p41q0 : List Slot := packet 3 0x143280cd1b0e0588a03346c38163200cd1b0e0

private theorem w65p41q0_ok : Clean w65p41q0 := by
  apply clean; decide +kernel

private def w65p41q1 : List Slot := packet 6 0x501003346c38122380cd1b0e0504e03346c38123300cd1b0e0508c03346c38161300cd1b0e0

private theorem w65p41q1_ok : Clean w65p41q1 := by
  apply clean; decide +kernel

private def w65p41q2 : List Slot := packet 11 0x142300cd1b48250ca03346d20962280cd1b482301803346c380e0580cd1b0e0385403346c38100500cd1b0e0405203346c38120480cd1b0e0409003346c38121400cd1b0e0

private theorem w65p41q2_ok : Clean w65p41q2 := by
  apply clean; decide +kernel

private def w65p41q3 : List Slot := packet 8 0x281a03346d208c0600cd1b482381603346d20900500cd1b482481203346d20940400cd1b482488e03346d20923300cd1b482

private theorem w65p41q3_ok : Clean w65p41q3 := by
  apply clean; decide +kernel

private theorem w65p41_done : Done 65 w65p41 := by
  apply consume (r:=((w65p41q0 ++ w65p41q1) ++ (w65p41q2 ++ w65p41q3)))
  · decide +kernel
  · exact (merge (merge w65p41q0_ok w65p41q1_ok) (merge w65p41q2_ok w65p41q3_ok))

private def w65p42 : List Counts := block 2 0x33489480cd1b824

private def w65p42q0 : List Slot := packet 7 0x163200cd225205906033489480a0680cd1b824301803346e090e0580cd1b824401403346e09120480cd1b824

private theorem w65p42q0_ok : Clean w65p42q0 := by
  apply clean; decide +kernel

private def w65p42q1 : List Slot := packet 6 0x48cc03348948142300cd22520490a03348948143280cd22520588a03348948144200cd22520

private theorem w65p42q1_ok : Clean w65p42q1 := by
  apply clean; decide +kernel

private def w65p42q2 : List Slot := packet 6 0x3812233489480e2480cd22520481203348948102400cd22520501003348948122380cd22520

private theorem w65p42q2_ok : Clean w65p42q2 := by
  apply clean; decide +kernel

private theorem w65p42_done : Done 65 w65p42 := by
  apply consume (r:=(w65p42q0 ++ (w65p42q1 ++ w65p42q2)))
  · decide +kernel
  · exact (merge w65p42q0_ok (merge w65p42q1_ok w65p42q2_ok))

private def w65p43 : List Counts := block 2 0x334a6580cd228c2

private def w65p43q0 : List Slot := packet 8 0x381413348a30900500cd228c2481203348a30940400cd228c250ca03348a30944200cd228c258c803348a30964180cd228c2

private theorem w65p43q0_ok : Clean w65p43q0 := by
  apply clean; decide +kernel

private def w65p43q1 : List Slot := packet 4 0x58c80334a658145180cd2996059060334a658165100cd29960

private theorem w65p43q1_ok : Clean w65p43q1 := by
  apply clean; decide +kernel

private def w65p43q2 : List Slot := packet 5 0x165008cd2996048cc0334a658143280cd2996049480334a658144200cd29960

private theorem w65p43q2_ok : Clean w65p43q2 := by
  apply clean; decide +kernel

private theorem w65p43_done : Done 65 w65p43 := by
  apply consume (r:=(w65p43q0 ++ (w65p43q1 ++ w65p43q2)))
  · decide +kernel
  · exact (merge w65p43q0_ok (merge w65p43q1_ok w65p43q2_ok))

private def w65p44 : List Counts := block 4 0x39a41480ce0ad203380f208ce038e0

private def w65p44q0 : List Slot := packet 9 0x160380ce03c82500c23380e380c0600ce038e0381603380e38100500ce038e0481203380e38140400ce038e0580e03380e38180300ce038e0

private theorem w65p44q0_ok : Clean w65p44q0 := by
  apply clean; decide +kernel

private def w65p44q1 : List Slot := packet 11 0x140400ce0ad20504e03382b48160380ce0ad20584c03382b48181280ce0ad20500e13380f208c0600ce03c82381603380f20900500ce03c82481203380f20940400ce03c82

private theorem w65p44q1_ok : Clean w65p44q1 := by
  apply clean; decide +kernel

private def w65p44q2 : List Slot := packet 5 0xe0580ce0ad20401403382b48101480ce0ad20481203382b48121400ce0ad20

private theorem w65p44q2_ok : Clean w65p44q2 := by
  apply clean; decide +kernel

private theorem w65p44_done : Done 65 w65p44 := by
  apply consume (r:=(w65p44q0 ++ (w65p44q1 ++ w65p44q2)))
  · decide +kernel
  · exact (merge w65p44q0_ok (merge w65p44q1_ok w65p44q2_ok))

private def w65p45 : List Counts := block 3 0xe771c8239dc6380e76a842

private def w65p45q0 : List Slot := packet 1 0xe6200e7718e0

private theorem w65p45q0_ok : Clean w65p45q0 := by
  apply clean; decide +kernel

private def w65p45q1 : List Slot := packet 1 0xc7200e7718e0

private theorem w65p45q1_ok : Clean w65p45q1 := by
  apply clean; decide +kernel

private def w65p45q2 : List Slot := packet 1 0xa8200e7718e0

private theorem w65p45q2_ok : Clean w65p45q2 := by
  apply clean; decide +kernel

private def w65p45q3 : List Slot := packet 1 0xc6280e7718e0

private theorem w65p45q3_ok : Clean w65p45q3 := by
  apply clean; decide +kernel

private def w65p45q4 : List Slot := packet 3 0xc6280e771c82298c039dc6380e4300e7718e0

private theorem w65p45q4_ok : Clean w65p45q4 := by
  apply clean; decide +kernel

private theorem w65p45_done : Done 65 w65p45 := by
  apply consume (r:=((w65p45q0 ++ w65p45q1) ++ (w65p45q2 ++ (w65p45q3 ++ w65p45q4))))
  · decide +kernel
  · exact (merge (merge w65p45q0_ok w65p45q1_ok) (merge w65p45q2_ok (merge w65p45q3_ok w65p45q4_ok)))

private def w65p46 : List Counts := block 4 0x39e01408e78016039de4308e778d20

private def w65p46q0 : List Slot := packet 3 0xe7180e7790c22a46039de3480e7180e778d20

private theorem w65p46q0_ok : Clean w65p46q0 := by
  apply clean; decide +kernel

private def w65p46q1 : List Slot := packet 4 0x2a80239e00580e8008e7801602a46039de4308c8180e7790c2

private theorem w65p46q1_ok : Clean w65p46q1 := by
  apply clean; decide +kernel

private theorem w65p46_done : Done 65 w65p46 := by
  apply consume (r:=(w65p46q0 ++ w65p46q1))
  · decide +kernel
  · exact (merge w65p46q0_ok w65p46q1_ok)

private def w65p47 : List Counts := block 1 0xe84b860

private def w65p47q0 : List Slot := packet 1 0x103300e84b860

private theorem w65p47q0_ok : Clean w65p47q0 := by
  apply clean; decide +kernel

private def w65p47q1 : List Slot := packet 1 0xe4300e84b860

private theorem w65p47q1_ok : Clean w65p47q1 := by
  apply clean; decide +kernel

private def w65p47q2 : List Slot := packet 3 0xe3380e84b860408e03a12e180c5300e84b860

private theorem w65p47q2_ok : Clean w65p47q2 := by
  apply clean; decide +kernel

private def w65p47q3 : List Slot := packet 3 0xe2400e84b860405003a12e180c4380e84b860

private theorem w65p47q3_ok : Clean w65p47q3 := by
  apply clean; decide +kernel

private def w65p47q4 : List Slot := packet 2 0x385203a12e180c3400e84b860

private theorem w65p47q4_ok : Clean w65p47q4 := by
  apply clean; decide +kernel

private def w65p47q5 : List Slot := packet 1 0xc2480e84b860

private theorem w65p47q5_ok : Clean w65p47q5 := by
  apply clean; decide +kernel

private def w65p47q6 : List Slot := packet 1 0xe0500e84b860

private theorem w65p47q6_ok : Clean w65p47q6 := by
  apply clean; decide +kernel

private def w65p47q7 : List Slot := packet 2 0x289403a12e180c1500e84b860

private theorem w65p47q7_ok : Clean w65p47q7 := by
  apply clean; decide +kernel

private def w65p47q8 : List Slot := packet 1 0xc0580e84b860

private theorem w65p47q8_ok : Clean w65p47q8 := by
  apply clean; decide +kernel

private def w65p47q9 : List Slot := packet 1 0xa1580e84b860

private theorem w65p47q9_ok : Clean w65p47q9 := by
  apply clean; decide +kernel

private def w65p47q10 : List Slot := packet 1 0xa0600e84b860

private theorem w65p47q10_ok : Clean w65p47q10 := by
  apply clean; decide +kernel

private def w65p47q11 : List Slot := packet 1 0x81600e84b860

private theorem w65p47q11_ok : Clean w65p47q11 := by
  apply clean; decide +kernel

private def w65p47q12 : List Slot := packet 1 0x80680e84b860

private theorem w65p47q12_ok : Clean w65p47q12 := by
  apply clean; decide +kernel

private def w65p47q13 : List Slot := packet 1 0x60700e84b860

private theorem w65p47q13_ok : Clean w65p47q13 := by
  apply clean; decide +kernel

private theorem w65p47_done : Done 65 w65p47 := by
  apply consume (r:=(((w65p47q0 ++ (w65p47q1 ++ w65p47q2)) ++ ((w65p47q3 ++ w65p47q4) ++ (w65p47q5 ++ w65p47q6))) ++ ((w65p47q7 ++ (w65p47q8 ++ w65p47q9)) ++ ((w65p47q10 ++ w65p47q11) ++ (w65p47q12 ++ w65p47q13)))))
  · decide +kernel
  · exact (merge (merge (merge w65p47q0_ok (merge w65p47q1_ok w65p47q2_ok)) (merge (merge w65p47q3_ok w65p47q4_ok) (merge w65p47q5_ok w65p47q6_ok))) (merge (merge w65p47q7_ok (merge w65p47q8_ok w65p47q9_ok)) (merge (merge w65p47q10_ok w65p47q11_ok) (merge w65p47q12_ok w65p47q13_ok))))

private def w65p48 : List Counts := block 1 0xe84bc02

private def w65p48q0 : List Slot := packet 2 0x381403a12f008c2480e84bc02

private theorem w65p48q0_ok : Clean w65p48q0 := by
  apply clean; decide +kernel

private def w65p48q1 : List Slot := packet 1 0xc0580e84bc02

private theorem w65p48q1_ok : Clean w65p48q1 := by
  apply clean; decide +kernel

private def w65p48q2 : List Slot := packet 1 0xa0600e84bc02

private theorem w65p48q2_ok : Clean w65p48q2 := by
  apply clean; decide +kernel

private def w65p48q3 : List Slot := packet 1 0x80680e84bc02

private theorem w65p48q3_ok : Clean w65p48q3 := by
  apply clean; decide +kernel

private def w65p48q4 : List Slot := packet 2 0x101e03a12f00860700e84bc02

private theorem w65p48q4_ok : Clean w65p48q4 := by
  apply clean; decide +kernel

private theorem w65p48_done : Done 65 w65p48 := by
  apply consume (r:=((w65p48q0 ++ w65p48q1) ++ (w65p48q2 ++ (w65p48q3 ++ w65p48q4))))
  · decide +kernel
  · exact (merge (merge w65p48q0_ok w65p48q1_ok) (merge w65p48q2_ok (merge w65p48q3_ok w65p48q4_ok)))

private def w65p49 : List Counts := block 1 0xe852ca0

private def w65p49q0 : List Slot := packet 1 0x104280e852ca0

private theorem w65p49q0_ok : Clean w65p49q0 := by
  apply clean; decide +kernel

private def w65p49q1 : List Slot := packet 1 0xe5280e852ca0

private theorem w65p49q1_ok : Clean w65p49q1 := by
  apply clean; decide +kernel

private def w65p49q2 : List Slot := packet 2 0x40cc03a14b280c6280e852ca0

private theorem w65p49q2_ok : Clean w65p49q2 := by
  apply clean; decide +kernel

private def w65p49q3 : List Slot := packet 3 0x102380e852ca0314c03a14b280e4300e852ca0

private theorem w65p49q3_ok : Clean w65p49q3 := by
  apply clean; decide +kernel

private def w65p49q4 : List Slot := packet 1 0xe3380e852ca0

private theorem w65p49q4_ok : Clean w65p49q4 := by
  apply clean; decide +kernel

private def w65p49q5 : List Slot := packet 4 0x309203a14b280c3400e852ca0389003a14b280c4380e852ca0

private theorem w65p49q5_ok : Clean w65p49q5 := by
  apply clean; decide +kernel

private def w65p49q6 : List Slot := packet 1 0xe0500e852ca0

private theorem w65p49q6_ok : Clean w65p49q6 := by
  apply clean; decide +kernel

private def w65p49q7 : List Slot := packet 1 0xa2500e852ca0

private theorem w65p49q7_ok : Clean w65p49q7 := by
  apply clean; decide +kernel

private def w65p49q8 : List Slot := packet 1 0xc0580e852ca0

private theorem w65p49q8_ok : Clean w65p49q8 := by
  apply clean; decide +kernel

private def w65p49q9 : List Slot := packet 2 0x201623a14b28082580e852ca0

private theorem w65p49q9_ok : Clean w65p49q9 := by
  apply clean; decide +kernel

private theorem w65p49_done : Done 65 w65p49 := by
  apply consume (r:=(((w65p49q0 ++ w65p49q1) ++ (w65p49q2 ++ (w65p49q3 ++ w65p49q4))) ++ ((w65p49q5 ++ w65p49q6) ++ (w65p49q7 ++ (w65p49q8 ++ w65p49q9)))))
  · decide +kernel
  · exact (merge (merge (merge w65p49q0_ok w65p49q1_ok) (merge w65p49q2_ok (merge w65p49q3_ok w65p49q4_ok))) (merge (merge w65p49q5_ok w65p49q6_ok) (merge w65p49q7_ok (merge w65p49q8_ok w65p49q9_ok))))

private def w65p50 : List Counts := block 1 0xe853042

private def w65p50q0 : List Slot := packet 2 0x381403a14c108e3380e853042

private theorem w65p50q0_ok : Clean w65p50q0 := by
  apply clean; decide +kernel

private def w65p50q1 : List Slot := packet 1 0xc0580e853042

private theorem w65p50q1_ok : Clean w65p50q1 := by
  apply clean; decide +kernel

private def w65p50q2 : List Slot := packet 2 0x201813a14c108a0600e853042

private theorem w65p50q2_ok : Clean w65p50q2 := by
  apply clean; decide +kernel

private theorem w65p50_done : Done 65 w65p50 := by
  apply consume (r:=(w65p50q0 ++ (w65p50q1 ++ w65p50q2)))
  · decide +kernel
  · exact (merge w65p50q0_ok (merge w65p50q1_ok w65p50q2_ok))

private def w65p51 : List Counts := block 1 0xe85a0e0

private def w65p51q0 : List Slot := packet 2 0x398803a16838105200e85a0e0

private theorem w65p51q0_ok : Clean w65p51q0 := by
  apply clean; decide +kernel

private def w65p51q1 : List Slot := packet 5 0x103300e85a0e0318a03a168380e5280e85a0e0410a03a168380c7200e85a0e0

private theorem w65p51q1_ok : Clean w65p51q1 := by
  apply clean; decide +kernel

private def w65p51q2 : List Slot := packet 4 0x30d003a168380e3380e85a0e0314c03a168380e4300e85a0e0

private theorem w65p51q2_ok : Clean w65p51q2 := by
  apply clean; decide +kernel

private theorem w65p51_done : Done 65 w65p51 := by
  apply consume (r:=(w65p51q0 ++ (w65p51q1 ++ w65p51q2)))
  · decide +kernel
  · exact (merge w65p51q0_ok (merge w65p51q1_ok w65p51q2_ok))

private def w65p52 : List Counts := block 2 0x3a16a090e85a482

private def w65p52q0 : List Slot := packet 4 0x381403a16a090c6280e85a482394a03a16920904280e85a482

private theorem w65p52q0_ok : Clean w65p52q0 := by
  apply clean; decide +kernel

private theorem w65p52_done : Done 65 w65p52 := by
  apply consume (r:=w65p52q0)
  · decide +kernel
  · exact w65p52q0_ok

private def w65p53 : List Counts := block 2 0x3a186308e861520

private def w65p53q0 : List Slot := packet 2 0x39c603a18548106180e861520

private theorem w65p53q0_ok : Clean w65p53q0 := by
  apply clean; decide +kernel

private def w65p53q1 : List Slot := packet 5 0x106180e8618c2318a03a18548104280e861520398803a185480c8180e861520

private theorem w65p53q1_ok : Clean w65p53q1 := by
  apply clean; decide +kernel

private def w65p53q2 : List Slot := packet 3 0xe6200e8618c2320603a186308e7180e8618c2

private theorem w65p53q2_ok : Clean w65p53q2 := by
  apply clean; decide +kernel

private theorem w65p53_done : Done 65 w65p53 := by
  apply consume (r:=(w65p53q0 ++ (w65p53q1 ++ w65p53q2)))
  · decide +kernel
  · exact (merge w65p53q0_ok (merge w65p53q1_ok w65p53q2_ok))

private def w65p54 : List Counts := block 3 0xe868d023a1a2580e861c64

private def w65p54q0 : List Slot := packet 5 0xc9008e8689603a0023a1a258107008e868960324403a1a258107100e868960

private theorem w65p54q0_ok : Clean w65p54q0 := by
  apply clean; decide +kernel

private def w65p54q1 : List Slot := packet 3 0xc9100e868d023a0403a1a340907100e868d02

private theorem w65p54q1_ok : Clean w65p54q1 := by
  apply clean; decide +kernel

private theorem w65p54_done : Done 65 w65p54 := by
  apply consume (r:=(w65p54q0 ++ w65p54q1))
  · decide +kernel
  · exact (merge w65p54q0_ok w65p54q1_ok)

private def w65p55 : List Counts := block 1 0xe934060

private def w65p55q0 : List Slot := packet 1 0x122300e934060

private theorem w65p55q0_ok : Clean w65p55q0 := by
  apply clean; decide +kernel

private def w65p55q1 : List Slot := packet 1 0x103300e934060

private theorem w65p55q1_ok : Clean w65p55q1 := by
  apply clean; decide +kernel

private def w65p55q2 : List Slot := packet 3 0x102380e934060484e03a4d0180e4300e934060

private theorem w65p55q2_ok : Clean w65p55q2 := by
  apply clean; decide +kernel

private def w65p55q3 : List Slot := packet 4 0x389003a4d018101400e934060481003a4d0180e3380e934060

private theorem w65p55q3_ok : Clean w65p55q3 := by
  apply clean; decide +kernel

private def w65p55q4 : List Slot := packet 1 0x100480e934060

private theorem w65p55q4_ok : Clean w65p55q4 := by
  apply clean; decide +kernel

private def w65p55q5 : List Slot := packet 2 0x309203a4d0180e1480e934060

private theorem w65p55q5_ok : Clean w65p55q5 := by
  apply clean; decide +kernel

private def w65p55q6 : List Slot := packet 1 0xe0500e934060

private theorem w65p55q6_ok : Clean w65p55q6 := by
  apply clean; decide +kernel

private def w65p55q7 : List Slot := packet 1 0xc1500e934060

private theorem w65p55q7_ok : Clean w65p55q7 := by
  apply clean; decide +kernel

private def w65p55q8 : List Slot := packet 1 0xc0580e934060

private theorem w65p55q8_ok : Clean w65p55q8 := by
  apply clean; decide +kernel

private def w65p55q9 : List Slot := packet 1 0xa0600e934060

private theorem w65p55q9_ok : Clean w65p55q9 := by
  apply clean; decide +kernel

private def w65p55q10 : List Slot := packet 1 0x80680e934060

private theorem w65p55q10_ok : Clean w65p55q10 := by
  apply clean; decide +kernel

private def w65p55q11 : List Slot := packet 2 0x381023a4d018060700e934060

private theorem w65p55q11_ok : Clean w65p55q11 := by
  apply clean; decide +kernel

private theorem w65p55_done : Done 65 w65p55 := by
  apply consume (r:=(((w65p55q0 ++ (w65p55q1 ++ w65p55q2)) ++ (w65p55q3 ++ (w65p55q4 ++ w65p55q5))) ++ ((w65p55q6 ++ (w65p55q7 ++ w65p55q8)) ++ (w65p55q9 ++ (w65p55q10 ++ w65p55q11)))))
  · decide +kernel
  · exact (merge (merge (merge w65p55q0_ok (merge w65p55q1_ok w65p55q2_ok)) (merge w65p55q3_ok (merge w65p55q4_ok w65p55q5_ok))) (merge (merge w65p55q6_ok (merge w65p55q7_ok w65p55q8_ok)) (merge w65p55q9_ok (merge w65p55q10_ok w65p55q11_ok))))

private def w65p56 : List Counts := block 1 0xe934402

private def w65p56q0 : List Slot := packet 4 0x381403a4d1008c2480e934402385203a4d100900480e934402

private theorem w65p56q0_ok : Clean w65p56q0 := by
  apply clean; decide +kernel

private def w65p56q1 : List Slot := packet 1 0xc0580e934402

private theorem w65p56q1_ok : Clean w65p56q1 := by
  apply clean; decide +kernel

private def w65p56q2 : List Slot := packet 1 0xa0600e934402

private theorem w65p56q2_ok : Clean w65p56q2 := by
  apply clean; decide +kernel

private def w65p56q3 : List Slot := packet 2 0x181c03a4d100880680e934402

private theorem w65p56q3_ok : Clean w65p56q3 := by
  apply clean; decide +kernel

private theorem w65p56_done : Done 65 w65p56 := by
  apply consume (r:=((w65p56q0 ++ w65p56q1) ++ (w65p56q2 ++ w65p56q3)))
  · decide +kernel
  · exact (merge (merge w65p56q0_ok w65p56q1_ok) (merge w65p56q2_ok w65p56q3_ok))

private def w65p57 : List Counts := block 1 0xe93b4a0

private def w65p57q0 : List Slot := packet 2 0x410a03a4ed28123280e93b4a0

private theorem w65p57q0_ok : Clean w65p57q0 := by
  apply clean; decide +kernel

private def w65p57q1 : List Slot := packet 3 0x103300e93b4a0488c03a4ed280e5280e93b4a0

private theorem w65p57q1_ok : Clean w65p57q1 := by
  apply clean; decide +kernel

private def w65p57q2 : List Slot := packet 5 0x101400e93b4a038ce03a4ed28102380e93b4a0484e03a4ed280e4300e93b4a0

private theorem w65p57q2_ok : Clean w65p57q2 := by
  apply clean; decide +kernel

private def w65p57q3 : List Slot := packet 1 0xe2400e93b4a0

private theorem w65p57q3_ok : Clean w65p57q3 := by
  apply clean; decide +kernel

private def w65p57q4 : List Slot := packet 1 0x100480e93b4a0

private theorem w65p57q4_ok : Clean w65p57q4 := by
  apply clean; decide +kernel

private def w65p57q5 : List Slot := packet 2 0x309203a4ed280e1480e93b4a0

private theorem w65p57q5_ok : Clean w65p57q5 := by
  apply clean; decide +kernel

private def w65p57q6 : List Slot := packet 1 0xe0500e93b4a0

private theorem w65p57q6_ok : Clean w65p57q6 := by
  apply clean; decide +kernel

private def w65p57q7 : List Slot := packet 1 0xc1500e93b4a0

private theorem w65p57q7_ok : Clean w65p57q7 := by
  apply clean; decide +kernel

private def w65p57q8 : List Slot := packet 1 0xc0580e93b4a0

private theorem w65p57q8_ok : Clean w65p57q8 := by
  apply clean; decide +kernel

private def w65p57q9 : List Slot := packet 1 0xa1580e93b4a0

private theorem w65p57q9_ok : Clean w65p57q9 := by
  apply clean; decide +kernel

private def w65p57q10 : List Slot := packet 1 0xa0600e93b4a0

private theorem w65p57q10_ok : Clean w65p57q10 := by
  apply clean; decide +kernel

private def w65p57q11 : List Slot := packet 1 0x80680e93b4a0

private theorem w65p57q11_ok : Clean w65p57q11 := by
  apply clean; decide +kernel

private theorem w65p57_done : Done 65 w65p57 := by
  apply consume (r:=(((w65p57q0 ++ (w65p57q1 ++ w65p57q2)) ++ (w65p57q3 ++ (w65p57q4 ++ w65p57q5))) ++ ((w65p57q6 ++ (w65p57q7 ++ w65p57q8)) ++ (w65p57q9 ++ (w65p57q10 ++ w65p57q11)))))
  · decide +kernel
  · exact (merge (merge (merge w65p57q0_ok (merge w65p57q1_ok w65p57q2_ok)) (merge w65p57q3_ok (merge w65p57q4_ok w65p57q5_ok))) (merge (merge w65p57q6_ok (merge w65p57q7_ok w65p57q8_ok)) (merge w65p57q9_ok (merge w65p57q10_ok w65p57q11_ok))))

private def w65p58 : List Counts := block 1 0xe93b842

private def w65p58q0 : List Slot := packet 5 0xe0500e93b842401203a4ee108e2400e93b84238ce03a4ee10902380e93b842

private theorem w65p58q0_ok : Clean w65p58q0 := by
  apply clean; decide +kernel

private def w65p58q1 : List Slot := packet 1 0xc0580e93b842

private theorem w65p58q1_ok : Clean w65p58q1 := by
  apply clean; decide +kernel

private def w65p58q2 : List Slot := packet 1 0xa0600e93b842

private theorem w65p58q2_ok : Clean w65p58q2 := by
  apply clean; decide +kernel

private def w65p58q3 : List Slot := packet 2 0x181c03a4ee10880680e93b842

private theorem w65p58q3_ok : Clean w65p58q3 := by
  apply clean; decide +kernel

private theorem w65p58_done : Done 65 w65p58 := by
  apply consume (r:=((w65p58q0 ++ w65p58q1) ++ (w65p58q2 ++ w65p58q3)))
  · decide +kernel
  · exact (merge (merge w65p58q0_ok w65p58q1_ok) (merge w65p58q2_ok w65p58q3_ok))

private def w65p59 : List Counts := block 1 0xe9428e0

private def w65p59q0 : List Slot := packet 2 0x414803a50a38124200e9428e0

private theorem w65p59q0_ok : Clean w65p59q0 := by
  apply clean; decide +kernel

private def w65p59q1 : List Slot := packet 3 0x104280e9428e048ca03a50a380e6200e9428e0

private theorem w65p59q1_ok : Clean w65p59q1 := by
  apply clean; decide +kernel

private def w65p59q2 : List Slot := packet 7 0xe2400e9428e038ce03a50a38102380e9428e0390c03a50a38103300e9428e0488c03a50a380e5280e9428e0

private theorem w65p59q2_ok : Clean w65p59q2 := by
  apply clean; decide +kernel

private def w65p59q3 : List Slot := packet 5 0xa0508e9428e0289403a50a380e0500e9428e0309203a50a38100480e9428e0

private theorem w65p59q3_ok : Clean w65p59q3 := by
  apply clean; decide +kernel

private theorem w65p59_done : Done 65 w65p59 := by
  apply consume (r:=((w65p59q0 ++ w65p59q1) ++ (w65p59q2 ++ w65p59q3)))
  · decide +kernel
  · exact (merge (merge w65p59q0_ok w65p59q1_ok) (merge w65p59q2_ok w65p59q3_ok))

private def w65p60 : List Counts := block 2 0x3a50c090e942c82

private def w65p60q0 : List Slot := packet 12 0x281803a50c090c0580e943024381403a50c09100480e943024281613a50b208c0580e942c82381403a50b20900480e942c8240cc03a50b208e5280e942c82410a03a50b20923280e942c82

private theorem w65p60q0_ok : Clean w65p60q0 := by
  apply clean; decide +kernel

private theorem w65p60_done : Done 65 w65p60 := by
  apply consume (r:=w65p60q0)
  · decide +kernel
  · exact w65p60q0_ok

private def w65p61 : List Counts := block 1 0xe949d20

private def w65p61q0 : List Slot := packet 2 0x418603a52748125180e949d20

private theorem w65p61q0_ok : Clean w65p61q0 := by
  apply clean; decide +kernel

private def w65p61q1 : List Slot := packet 5 0x123280e949d20398803a52748105200e949d20490803a527480e7180e949d20

private theorem w65p61q1_ok : Clean w65p61q1 := by
  apply clean; decide +kernel

private def w65p61q2 : List Slot := packet 4 0x38ce03a52748103300e949d20394a03a52748104280e949d20

private theorem w65p61q2_ok : Clean w65p61q2 := by
  apply clean; decide +kernel

private theorem w65p61_done : Done 65 w65p61 := by
  apply consume (r:=(w65p61q0 ++ (w65p61q1 ++ w65p61q2)))
  · decide +kernel
  · exact (merge w65p61q0_ok (merge w65p61q1_ok w65p61q2_ok))

private def w65p62 : List Counts := block 1 0xe94a0c2

private def w65p62q0 : List Slot := packet 6 0x398803a52830905200e94a0c2490803a528308e7180e94a0c2418603a52830925180e94a0c2

private theorem w65p62q0_ok : Clean w65p62q0 := by
  apply clean; decide +kernel

private theorem w65p62_done : Done 65 w65p62 := by
  apply consume (r:=w65p62q0)
  · decide +kernel
  · exact w65p62q0_ok

private def w65p63 : List Counts := block 1 0xe951160

private def w65p63q0 : List Slot := packet 2 0x41c403a54458126100e951160

private theorem w65p63q0_ok : Clean w65p63q0 := by
  apply clean; decide +kernel

private def w65p63q1 : List Slot := packet 7 0xe8008e95116041c023a54458126008e951160398803a54458124200e951160418603a544580e8100e951160

private theorem w65p63q1_ok : Clean w65p63q1 := by
  apply clean; decide +kernel

private theorem w65p63_done : Done 65 w65p63 := by
  apply consume (r:=(w65p63q0 ++ w65p63q1))
  · decide +kernel
  · exact (merge w65p63q0_ok w65p63q1_ok)

private def w65p64 : List Counts := block 2 0x3a873008ea1c860

private def w65p64q0 : List Slot := packet 2 0x488c03a87218141300ea1c860

private theorem w65p64q0_ok : Clean w65p64q0 := by
  apply clean; decide +kernel

private def w65p64q1 : List Slot := packet 3 0x121380ea1c860500e03a87218103300ea1c860

private theorem w65p64q1_ok : Clean w65p64q1 := by
  apply clean; decide +kernel

private def w65p64q2 : List Slot := packet 3 0x101400ea1c860481003a87218102380ea1c860

private theorem w65p64q2_ok : Clean w65p64q2 := by
  apply clean; decide +kernel

private def w65p64q3 : List Slot := packet 1 0x100480ea1c860

private theorem w65p64q3_ok : Clean w65p64q3 := by
  apply clean; decide +kernel

private def w65p64q4 : List Slot := packet 1 0xe1480ea1c860

private theorem w65p64q4_ok : Clean w65p64q4 := by
  apply clean; decide +kernel

private def w65p64q5 : List Slot := packet 1 0xe0500ea1c860

private theorem w65p64q5_ok : Clean w65p64q5 := by
  apply clean; decide +kernel

private def w65p64q6 : List Slot := packet 1 0xc0580ea1c860

private theorem w65p64q6_ok : Clean w65p64q6 := by
  apply clean; decide +kernel

private def w65p64q7 : List Slot := packet 1 0xa0600ea1c860

private theorem w65p64q7_ok : Clean w65p64q7 := by
  apply clean; decide +kernel

private def w65p64q8 : List Slot := packet 5 0xc0580ea1cc02381403a873008e1480ea1cc02401203a873008e0408ea1c860

private theorem w65p64q8_ok : Clean w65p64q8 := by
  apply clean; decide +kernel

private def w65p64q9 : List Slot := packet 1 0xa0600ea1cc02

private theorem w65p64q9_ok : Clean w65p64q9 := by
  apply clean; decide +kernel

private theorem w65p64_done : Done 65 w65p64 := by
  apply consume (r:=(((w65p64q0 ++ w65p64q1) ++ (w65p64q2 ++ (w65p64q3 ++ w65p64q4))) ++ ((w65p64q5 ++ w65p64q6) ++ (w65p64q7 ++ (w65p64q8 ++ w65p64q9)))))
  · decide +kernel
  · exact (merge (merge (merge w65p64q0_ok w65p64q1_ok) (merge w65p64q2_ok (merge w65p64q3_ok w65p64q4_ok))) (merge (merge w65p64q5_ok w65p64q6_ok) (merge w65p64q7_ok (merge w65p64q8_ok w65p64q9_ok))))

private def w65p65 : List Counts := block 1 0xea23ca0

private def w65p65q0 : List Slot := packet 2 0x48ca03a88f28142280ea23ca0

private theorem w65p65q0_ok : Clean w65p65q0 := by
  apply clean; decide +kernel

private def w65p65q1 : List Slot := packet 3 0x122300ea23ca0504c03a88f28104280ea23ca0

private theorem w65p65q1_ok : Clean w65p65q1 := by
  apply clean; decide +kernel

private def w65p65q2 : List Slot := packet 5 0x120400ea23ca0408e03a88f28121380ea23ca0500e03a88f28103300ea23ca0

private theorem w65p65q2_ok : Clean w65p65q2 := by
  apply clean; decide +kernel

private def w65p65q3 : List Slot := packet 4 0x385203a88f28100480ea23ca0389003a88f28101400ea23ca0

private theorem w65p65q3_ok : Clean w65p65q3 := by
  apply clean; decide +kernel

private def w65p65q4 : List Slot := packet 1 0xe0500ea23ca0

private theorem w65p65q4_ok : Clean w65p65q4 := by
  apply clean; decide +kernel

private def w65p65q5 : List Slot := packet 1 0xc0580ea23ca0

private theorem w65p65q5_ok : Clean w65p65q5 := by
  apply clean; decide +kernel

private def w65p65q6 : List Slot := packet 3 0x100388ea23ca0201a03a88f280a0600ea23ca0

private theorem w65p65q6_ok : Clean w65p65q6 := by
  apply clean; decide +kernel

private theorem w65p65_done : Done 65 w65p65 := by
  apply consume (r:=((w65p65q0 ++ (w65p65q1 ++ w65p65q2)) ++ ((w65p65q3 ++ w65p65q4) ++ (w65p65q5 ++ w65p65q6))))
  · decide +kernel
  · exact (merge (merge w65p65q0_ok (merge w65p65q1_ok w65p65q2_ok)) (merge (merge w65p65q3_ok w65p65q4_ok) (merge w65p65q5_ok w65p65q6_ok)))

private def w65p66 : List Counts := block 1 0xea24042

private def w65p66q0 : List Slot := packet 9 0xa0600ea24042301603a890108e0500ea24042401203a890108e2400ea24042405003a89010920400ea24042408e03a89010921380ea24042

private theorem w65p66q0_ok : Clean w65p66q0 := by
  apply clean; decide +kernel

private def w65p66q1 : List Slot := packet 2 0x401013a89010880680ea24042

private theorem w65p66q1_ok : Clean w65p66q1 := by
  apply clean; decide +kernel

private theorem w65p66_done : Done 65 w65p66 := by
  apply consume (r:=(w65p66q0 ++ w65p66q1))
  · decide +kernel
  · exact (merge w65p66q0_ok w65p66q1_ok)

private def w65p67 : List Counts := block 1 0xea2b0e0

private def w65p67q0 : List Slot := packet 2 0x490803a8ac38143200ea2b0e0

private theorem w65p67q0_ok : Clean w65p67q0 := by
  apply clean; decide +kernel

private def w65p67q1 : List Slot := packet 3 0x123280ea2b0e0508a03a8ac38105200ea2b0e0

private theorem w65p67q1_ok : Clean w65p67q1 := by
  apply clean; decide +kernel

private def w65p67q2 : List Slot := packet 5 0x121380ea2b0e040cc03a8ac38122300ea2b0e0504c03a8ac38104280ea2b0e0

private theorem w65p67q2_ok : Clean w65p67q2 := by
  apply clean; decide +kernel

private def w65p67q3 : List Slot := packet 9 0xc0580ea2b0e0305403a8ac380e0500ea2b0e0385203a8ac38100480ea2b0e0389003a8ac38101400ea2b0e0481003a8ac38102380ea2b0e0

private theorem w65p67q3_ok : Clean w65p67q3 := by
  apply clean; decide +kernel

private def w65p67q4 : List Slot := packet 1 0xa0600ea2b0e0

private theorem w65p67q4_ok : Clean w65p67q4 := by
  apply clean; decide +kernel

private theorem w65p67_done : Done 65 w65p67 := by
  apply consume (r:=((w65p67q0 ++ w65p67q1) ++ (w65p67q2 ++ (w65p67q3 ++ w65p67q4))))
  · decide +kernel
  · exact (merge (merge w65p67q0_ok w65p67q1_ok) (merge w65p67q2_ok (merge w65p67q3_ok w65p67q4_ok)))

private def w65p68 : List Counts := block 1 0xea2b482

private def w65p68q0 : List Slot := packet 11 0xa0600ea2b482301603a8ad208e0500ea2b482401203a8ad20920400ea2b482408e03a8ad20903300ea2b482488c03a8ad20904280ea2b48248ca03a8ad20942280ea2b482

private theorem w65p68q0_ok : Clean w65p68q0 := by
  apply clean; decide +kernel

private def w65p68q1 : List Slot := packet 1 0x80680ea2b482

private theorem w65p68q1_ok : Clean w65p68q1 := by
  apply clean; decide +kernel

private theorem w65p68_done : Done 65 w65p68 := by
  apply consume (r:=(w65p68q0 ++ w65p68q1))
  · decide +kernel
  · exact (merge w65p68q0_ok w65p68q1_ok)

private def w65p69 : List Counts := block 2 0x3ac14180ea32520

private def w65p69q0 : List Slot := packet 2 0x494603a8c948144180ea32520

private theorem w65p69q0_ok : Clean w65p69q0 := by
  apply clean; decide +kernel

private def w65p69q1 : List Slot := packet 3 0x124200ea3252050c803a8c948106180ea32520

private theorem w65p69q1_ok : Clean w65p69q1 := by
  apply clean; decide +kernel

private def w65p69q2 : List Slot := packet 8 0x481003a8c948102380ea3252040cc03a8c948122300ea32520410a03a8c948123280ea32520508a03a8c948105200ea32520

private theorem w65p69q2_ok : Clean w65p69q2 := by
  apply clean; decide +kernel

private def w65p69q3 : List Slot := packet 5 0x160300eb05060301223a8c9480c2480ea32520401203a8c9480e2400ea32520

private theorem w65p69q3_ok : Clean w65p69q3 := by
  apply clean; decide +kernel

private def w65p69q4 : List Slot := packet 5 0xc0580eb05060381403ac1418100480eb05060481003ac1418140380eb05060

private theorem w65p69q4_ok : Clean w65p69q4 := by
  apply clean; decide +kernel

private theorem w65p69_done : Done 65 w65p69 := by
  apply consume (r:=((w65p69q0 ++ w65p69q1) ++ (w65p69q2 ++ (w65p69q3 ++ w65p69q4))))
  · decide +kernel
  · exact (merge (merge w65p69q0_ok w65p69q1_ok) (merge w65p69q2_ok (merge w65p69q3_ok w65p69q4_ok)))

private def w65p70 : List Counts := block 3 0xeb0c8423ac31280eb05402

private def w65p70q0 : List Slot := packet 5 0x160300eb0c4a0584a03ac31280c0580eb05402381403ac1500900480eb05402

private theorem w65p70q0_ok : Clean w65p70q0 := by
  apply clean; decide +kernel

private def w65p70q1 : List Slot := packet 3 0x121380eb0c4a0500e03ac3128141300eb0c4a0

private theorem w65p70q1_ok : Clean w65p70q1 := by
  apply clean; decide +kernel

private def w65p70q2 : List Slot := packet 7 0x140380eb0c842400e23ac31280c0580eb0c4a0381403ac3128100480eb0c4a0405003ac3128120400eb0c4a0

private theorem w65p70q2_ok : Clean w65p70q2 := by
  apply clean; decide +kernel

private def w65p70q3 : List Slot := packet 7 0x100404eb0c842301603ac32108e0500eb0c842401203ac3210901400eb0c842481003ac3210921380eb0c842

private theorem w65p70q3_ok : Clean w65p70q3 := by
  apply clean; decide +kernel

private theorem w65p70_done : Done 65 w65p70 := by
  apply consume (r:=((w65p70q0 ++ w65p70q1) ++ (w65p70q2 ++ w65p70q3)))
  · decide +kernel
  · exact (merge (merge w65p70q0_ok w65p70q1_ok) (merge w65p70q2_ok w65p70q3_ok))

private def w65p71 : List Counts := block 3 0x1047a84240e81480eb138e0

private def w65p71q0 : List Slot := packet 3 0x142280eb138e0584a03ac4e38162200eb138e0

private theorem w65p71q0_ok : Clean w65p71q0 := by
  apply clean; decide +kernel

private def w65p71q1 : List Slot := packet 4 0x500e03ac4e38122300eb138e0504c03ac4e38160300eb138e0

private theorem w65p71q1_ok : Clean w65p71q1 := by
  apply clean; decide +kernel

private def w65p71q2 : List Slot := packet 8 0x281803ac4e380c0580eb138e0381403ac4e38100480eb138e0405003ac4e38120400eb138e0408e03ac4e38121380eb138e0

private theorem w65p71q2_ok : Clean w65p71q2 := by
  apply clean; decide +kernel

private def w65p71q3 : List Slot := packet 1 0x120308eb138e0

private theorem w65p71q3_ok : Clean w65p71q3 := by
  apply clean; decide +kernel

private theorem w65p71_done : Done 65 w65p71 := by
  apply consume (r:=((w65p71q0 ++ w65p71q1) ++ (w65p71q2 ++ w65p71q3)))
  · decide +kernel
  · exact (merge (merge w65p71q0_ok w65p71q1_ok) (merge w65p71q2_ok w65p71q3_ok))

private def w65p72 : List Counts := block 6 0x412414090490160412243090488d204120720904818e0

private def w65p72q0 : List Slot := packet 5 0x8a00904901602246041224308891810488d20218c0412063808820104818e0

private theorem w65p72q0_ok : Clean w65p72q0 := by
  apply clean; decide +kernel

private theorem w65p72_done : Done 65 w65p72 := by
  apply consume (r:=w65p72q0)
  · decide +kernel
  · exact w65p72q0_ok

private def w65p73 : List Counts := block 2 0x4156f009055b860

private def w65p73q0 : List Slot := packet 3 0xa3401055b860290e04156e180a5301055b860

private theorem w65p73q0_ok : Clean w65p73q0 := by
  apply clean; decide +kernel

private def w65p73q1 : List Slot := packet 1 0xa2481055b860

private theorem w65p73q1_ok : Clean w65p73q1 := by
  apply clean; decide +kernel

private def w65p73q2 : List Slot := packet 2 0x209404156e180a1501055b860

private theorem w65p73q2_ok : Clean w65p73q2 := by
  apply clean; decide +kernel

private def w65p73q3 : List Slot := packet 1 0xa0581055b860

private theorem w65p73q3_ok : Clean w65p73q3 := by
  apply clean; decide +kernel

private def w65p73q4 : List Slot := packet 1 0x81581055b860

private theorem w65p73q4_ok : Clean w65p73q4 := by
  apply clean; decide +kernel

private def w65p73q5 : List Slot := packet 1 0x80601055b860

private theorem w65p73q5_ok : Clean w65p73q5 := by
  apply clean; decide +kernel

private def w65p73q6 : List Slot := packet 1 0x61601055b860

private theorem w65p73q6_ok : Clean w65p73q6 := by
  apply clean; decide +kernel

private def w65p73q7 : List Slot := packet 1 0x60681055b860

private theorem w65p73q7_ok : Clean w65p73q7 := by
  apply clean; decide +kernel

private def w65p73q8 : List Slot := packet 2 0x289204156f00840701055b860

private theorem w65p73q8_ok : Clean w65p73q8 := by
  apply clean; decide +kernel

private def w65p73q9 : List Slot := packet 1 0xa0581055bc02

private theorem w65p73q9_ok : Clean w65p73q9 := by
  apply clean; decide +kernel

private def w65p73q10 : List Slot := packet 1 0x80601055bc02

private theorem w65p73q10_ok : Clean w65p73q10 := by
  apply clean; decide +kernel

private def w65p73q11 : List Slot := packet 2 0x101c04156f00860681055bc02

private theorem w65p73q11_ok : Clean w65p73q11 := by
  apply clean; decide +kernel

private def w65p73q12 : List Slot := packet 1 0x20781055bc02

private theorem w65p73q12_ok : Clean w65p73q12 := by
  apply clean; decide +kernel

private theorem w65p73_done : Done 65 w65p73 := by
  apply consume (r:=(((w65p73q0 ++ (w65p73q1 ++ w65p73q2)) ++ (w65p73q3 ++ (w65p73q4 ++ w65p73q5))) ++ ((w65p73q6 ++ (w65p73q7 ++ w65p73q8)) ++ ((w65p73q9 ++ w65p73q10) ++ (w65p73q11 ++ w65p73q12)))))
  · decide +kernel
  · exact (merge (merge (merge w65p73q0_ok (merge w65p73q1_ok w65p73q2_ok)) (merge w65p73q3_ok (merge w65p73q4_ok w65p73q5_ok))) (merge (merge w65p73q6_ok (merge w65p73q7_ok w65p73q8_ok)) (merge (merge w65p73q9_ok w65p73q10_ok) (merge w65p73q11_ok w65p73q12_ok))))

private def w65p74 : List Counts := block 2 0x4158c1090562ca0

private def w65p74q0 : List Slot := packet 6 0x209404158b280a24810562ca028d004158b280a43810562ca0294c04158b280a62810562ca0

private theorem w65p74q0_ok : Clean w65p74q0 := by
  apply clean; decide +kernel

private def w65p74q1 : List Slot := packet 1 0xa05810562ca0

private theorem w65p74q1_ok : Clean w65p74q1 := by
  apply clean; decide +kernel

private def w65p74q2 : List Slot := packet 5 0x606050563042201804158c108a05810563042181624158b280625810562ca0

private theorem w65p74q2_ok : Clean w65p74q2 := by
  apply clean; decide +kernel

private theorem w65p74_done : Done 65 w65p74 := by
  apply consume (r:=(w65p74q0 ++ (w65p74q1 ++ w65p74q2)))
  · decide +kernel
  · exact (merge w65p74q0_ok (merge w65p74q1_ok w65p74q2_ok))

private def w65p75 : List Counts := block 3 0x1056a824415a9209056a0e0

private def w65p75q0 : List Slot := packet 5 0xa6281056a48228d00415a8380a5301056a0e0298a0415a8380a7201056a0e0

private theorem w65p75q0_ok : Clean w65p75q0 := by
  apply clean; decide +kernel

private theorem w65p75_done : Done 65 w65p75 := by
  apply consume (r:=w65p75q0)
  · decide +kernel
  · exact w65p75q0_ok

private def w65p76 : List Counts := block 3 0x10578960415c63090571520

private def w65p76q0 : List Slot := packet 5 0xa900905789602a440415e2580a818105718c2298a0415c5480a81810571520

private theorem w65p76q0_ok : Clean w65p76q0 := by
  apply clean; decide +kernel

private theorem w65p76_done : Done 65 w65p76 := by
  apply consume (r:=w65p76q0)
  · decide +kernel
  · exact w65p76q0_ok

private def w65p77 : List Counts := block 1 0x10644060

private def w65p77q0 : List Slot := packet 4 0x3052041910180c2401064406030ce041910180c43010644060

private theorem w65p77q0_ok : Clean w65p77q0 := by
  apply clean; decide +kernel

private def w65p77q1 : List Slot := packet 1 0xa24810644060

private theorem w65p77q1_ok : Clean w65p77q1 := by
  apply clean; decide +kernel

private def w65p77q2 : List Slot := packet 1 0xc05010644060

private theorem w65p77q2_ok : Clean w65p77q2 := by
  apply clean; decide +kernel

private def w65p77q3 : List Slot := packet 1 0xa15010644060

private theorem w65p77q3_ok : Clean w65p77q3 := by
  apply clean; decide +kernel

private def w65p77q4 : List Slot := packet 1 0xa05810644060

private theorem w65p77q4_ok : Clean w65p77q4 := by
  apply clean; decide +kernel

private def w65p77q5 : List Slot := packet 1 0x806010644060

private theorem w65p77q5_ok : Clean w65p77q5 := by
  apply clean; decide +kernel

private def w65p77q6 : List Slot := packet 1 0x606810644060

private theorem w65p77q6_ok : Clean w65p77q6 := by
  apply clean; decide +kernel

private def w65p77q7 : List Slot := packet 2 0x3010241910180407010644060

private theorem w65p77q7_ok : Clean w65p77q7 := by
  apply clean; decide +kernel

private theorem w65p77_done : Done 65 w65p77 := by
  apply consume (r:=(((w65p77q0 ++ w65p77q1) ++ (w65p77q2 ++ w65p77q3)) ++ ((w65p77q4 ++ w65p77q5) ++ (w65p77q6 ++ w65p77q7))))
  · decide +kernel
  · exact (merge (merge (merge w65p77q0_ok w65p77q1_ok) (merge w65p77q2_ok w65p77q3_ok)) (merge (merge w65p77q4_ok w65p77q5_ok) (merge w65p77q6_ok w65p77q7_ok)))

private def w65p78 : List Counts := block 2 0x4192d2810644402

private def w65p78q0 : List Slot := packet 4 0x2816041911008c050106444022892041911008c14810644402

private theorem w65p78q0_ok : Clean w65p78q0 := by
  apply clean; decide +kernel

private def w65p78q1 : List Slot := packet 3 0x407010644402181a041911008806010644402

private theorem w65p78q1_ok : Clean w65p78q1 := by
  apply clean; decide +kernel

private def w65p78q2 : List Slot := packet 4 0x309004192d280c3381064b4a0310c04192d280c5281064b4a0

private theorem w65p78q2_ok : Clean w65p78q2 := by
  apply clean; decide +kernel

private def w65p78q3 : List Slot := packet 3 0xc0501064b4a0289204192d280c1481064b4a0

private theorem w65p78q3_ok : Clean w65p78q3 := by
  apply clean; decide +kernel

private def w65p78q4 : List Slot := packet 1 0xa1501064b4a0

private theorem w65p78q4_ok : Clean w65p78q4 := by
  apply clean; decide +kernel

private def w65p78q5 : List Slot := packet 1 0xa0581064b4a0

private theorem w65p78q5_ok : Clean w65p78q5 := by
  apply clean; decide +kernel

private def w65p78q6 : List Slot := packet 2 0x201804192d28081581064b4a0

private theorem w65p78q6_ok : Clean w65p78q6 := by
  apply clean; decide +kernel

private def w65p78q7 : List Slot := packet 1 0x60681064b4a0

private theorem w65p78q7_ok : Clean w65p78q7 := by
  apply clean; decide +kernel

private theorem w65p78_done : Done 65 w65p78 := by
  apply consume (r:=(((w65p78q0 ++ w65p78q1) ++ (w65p78q2 ++ w65p78q3)) ++ ((w65p78q4 ++ w65p78q5) ++ (w65p78q6 ++ w65p78q7))))
  · decide +kernel
  · exact (merge (merge (merge w65p78q0_ok w65p78q1_ok) (merge w65p78q2_ok w65p78q3_ok)) (merge (merge w65p78q4_ok w65p78q5_ok) (merge w65p78q6_ok w65p78q7_ok)))

private def w65p79 : List Counts := block 1 0x1064b842

private def w65p79q0 : List Slot := packet 7 0x40701064b842181a04192e10880601064b842281604192e108c0501064b842309004192e108c3381064b842

private theorem w65p79q0_ok : Clean w65p79q0 := by
  apply clean; decide +kernel

private theorem w65p79_done : Done 65 w65p79 := by
  apply consume (r:=w65p79q0)
  · decide +kernel
  · exact w65p79q0_ok

private def w65p80 : List Counts := block 1 0x106528e0

private def w65p80q0 : List Slot := packet 8 0x209404194a380c050106528e0289204194a380c240106528e030ce04194a380c430106528e0314a04194a380c620106528e0

private theorem w65p80q0_ok : Clean w65p80q0 := by
  apply clean; decide +kernel

private def w65p80q1 : List Slot := packet 1 0x8050906528e0

private theorem w65p80q1_ok : Clean w65p80q1 := by
  apply clean; decide +kernel

private theorem w65p80_done : Done 65 w65p80 := by
  apply consume (r:=(w65p80q0 ++ w65p80q1))
  · decide +kernel
  · exact (merge w65p80q0_ok w65p80q1_ok)

private def w65p81 : List Counts := block 1 0x10652c82

private def w65p81q0 : List Slot := packet 4 0x201614194b208a05810652c82301404194b208c52810652c82

private theorem w65p81q0_ok : Clean w65p81q0 := by
  apply clean; decide +kernel

private theorem w65p81_done : Done 65 w65p81 := by
  apply consume (r:=w65p81q0)
  · decide +kernel
  · exact w65p81q0_ok

private def w65p82 : List Counts := block 1 0x10659d20

private def w65p82q0 : List Slot := packet 4 0x30ce041967480c52810659d203188041967480c71810659d20

private theorem w65p82q0_ok : Clean w65p82q0 := by
  apply clean; decide +kernel

private theorem w65p82_done : Done 65 w65p82 := by
  apply consume (r:=w65p82q0)
  · decide +kernel
  · exact w65p82q0_ok

private def w65p83 : List Counts := block 1 0x1072c860

private def w65p83q0 : List Slot := packet 3 0xe1401072c860388e041cb2180e3301072c860

private theorem w65p83q0_ok : Clean w65p83q0 := by
  apply clean; decide +kernel

private def w65p83q1 : List Slot := packet 3 0xc0501072c8603052041cb2180e0481072c860

private theorem w65p83q1_ok : Clean w65p83q1 := by
  apply clean; decide +kernel

private def w65p83q2 : List Slot := packet 1 0xa0581072c860

private theorem w65p83q2_ok : Clean w65p83q2 := by
  apply clean; decide +kernel

private def w65p83q3 : List Slot := packet 2 0x3010241cb218080601072c860

private theorem w65p83q3_ok : Clean w65p83q3 := by
  apply clean; decide +kernel

private theorem w65p83_done : Done 65 w65p83 := by
  apply consume (r:=((w65p83q0 ++ w65p83q1) ++ (w65p83q2 ++ w65p83q3)))
  · decide +kernel
  · exact (merge (merge w65p83q0_ok w65p83q1_ok) (merge w65p83q2_ok w65p83q3_ok))

private def w65p84 : List Counts := block 1 0x1072cc02

private def w65p84q0 : List Slot := packet 5 0x80601072cc022816041cb3008c0501072cc023052041cb3008e0481072cc02

private theorem w65p84q0_ok : Clean w65p84q0 := by
  apply clean; decide +kernel

private theorem w65p84_done : Done 65 w65p84 := by
  apply consume (r:=w65p84q0)
  · decide +kernel
  · exact w65p84q0_ok

private def w65p85 : List Counts := block 1 0x10733ca0

private def w65p85q0 : List Slot := packet 4 0x3850041ccf280e23810733ca038cc041ccf280e42810733ca0

private theorem w65p85q0_ok : Clean w65p85q0 := by
  apply clean; decide +kernel

private def w65p85q1 : List Slot := packet 8 0x380e241ccf280606810733ca02018041ccf280a05810733ca03014041ccf280c14810733ca03812041ccf280c24010733ca0

private theorem w65p85q1_ok : Clean w65p85q1 := by
  apply clean; decide +kernel

private theorem w65p85_done : Done 65 w65p85 := by
  apply consume (r:=(w65p85q0 ++ w65p85q1))
  · decide +kernel
  · exact (merge w65p85q0_ok w65p85q1_ok)

private def w65p86 : List Counts := block 1 0x10734042

private def w65p86q0 : List Slot := packet 9 0xe04050734042181a041cd01088060107340422816041cd0108c050107340423812041cd0108c240107340423850041cd0108e23810734042

private theorem w65p86q0_ok : Clean w65p86q0 := by
  apply clean; decide +kernel

private theorem w65p86_done : Done 65 w65p86 := by
  apply consume (r:=w65p86q0)
  · decide +kernel
  · exact w65p86q0_ok

private def w65p87 : List Counts := block 1 0x1073b0e0

private def w65p87q0 : List Slot := packet 4 0x388e041cec380e3301073b0e0390a041cec380e5201073b0e0

private theorem w65p87q0_ok : Clean w65p87q0 := by
  apply clean; decide +kernel

private def w65p87q1 : List Slot := packet 8 0x2018041cec380a0581073b0e02854041cec380c0501073b0e03052041cec380e0481073b0e03090041cec380e1401073b0e0

private theorem w65p87q1_ok : Clean w65p87q1 := by
  apply clean; decide +kernel

private theorem w65p87_done : Done 65 w65p87 := by
  apply consume (r:=(w65p87q0 ++ w65p87q1))
  · decide +kernel
  · exact (merge w65p87q0_ok w65p87q1_ok)

private def w65p88 : List Counts := block 2 0x420550090815060

private def w65p88q0 : List Slot := packet 6 0x2816042054180c050108150603812042054181004010815060404e042054181023010815060

private theorem w65p88q0_ok : Clean w65p88q0 := by
  apply clean; decide +kernel

private def w65p88q1 : List Slot := packet 3 0xa058108154023014042055008e04810815402

private theorem w65p88q1_ok : Clean w65p88q1 := by
  apply clean; decide +kernel

private theorem w65p88_done : Done 65 w65p88 := by
  apply consume (r:=(w65p88q0 ++ w65p88q1))
  · decide +kernel
  · exact (merge w65p88q0_ok w65p88q1_ok)

private def w65p89 : List Counts := block 8 0x4868058121990c2486634812191c8248646381218a842482c1481081c4a0

private def w65p89q0 : List Slot := packet 3 0x101381081c4a0408c04207128103281081c4a0

private theorem w65p89q0_ok : Clean w65p89q0 := by
  apply clean; decide +kernel

private def w65p89q1 : List Slot := packet 6 0x380e242071280a0581081c4a03014042071280e0481081c4a0385004207128100401081c4a0

private theorem w65p89q1_ok : Clean w65p89q1 := by
  apply clean; decide +kernel

private theorem w65p89_done : Done 65 w65p89 := by
  apply consume (r:=(w65p89q0 ++ w65p89q1))
  · decide +kernel
  · exact (merge w65p89q0_ok w65p89q1_ok)

private def w65p90 : List Counts := block 5 0x1227a0e0489cc1092272ca0489af009226b860

private def w65p90q0 : List Slot := packet 1 0x41601226b860

private theorem w65p90q0_ok : Clean w65p90q0 := by
  apply clean; decide +kernel

private def w65p90q1 : List Slot := packet 1 0x40681226b860

private theorem w65p90q1_ok : Clean w65p90q1 := by
  apply clean; decide +kernel

private def w65p90q2 : List Slot := packet 2 0x101a0489af00820701226b860

private theorem w65p90q2_ok : Clean w65p90q2 := by
  apply clean; decide +kernel

private def w65p90q3 : List Slot := packet 5 0x40605227304210162489cb280425812272ca0001e0489af00820701226bc02

private theorem w65p90q3_ok : Clean w65p90q3 := by
  apply clean; decide +kernel

private theorem w65p90_done : Done 65 w65p90 := by
  apply consume (r:=((w65p90q0 ++ w65p90q1) ++ (w65p90q2 ++ w65p90q3)))
  · decide +kernel
  · exact (merge (merge w65p90q0_ok w65p90q1_ok) (merge w65p90q2_ok w65p90q3_ok))

private def w65p91 : List Counts := block 4 0x48d51009235406048a05481227a482

private def w65p91q0 : List Slot := packet 1 0x606012354060

private theorem w65p91q0_ok : Clean w65p91q0 := by
  apply clean; decide +kernel

private def w65p91q1 : List Slot := packet 1 0x406812354060

private theorem w65p91q1_ok : Clean w65p91q1 := by
  apply clean; decide +kernel

private def w65p91q2 : List Slot := packet 4 0x81c048d510084068123544021818048d51008207012354060

private theorem w65p91q2_ok : Clean w65p91q2 := by
  apply clean; decide +kernel

private theorem w65p91_done : Done 65 w65p91 := by
  apply consume (r:=(w65p91q0 ++ (w65p91q1 ++ w65p91q2)))
  · decide +kernel
  · exact (merge w65p91q0_ok (merge w65p91q1_ok w65p91q2_ok))

private def w65p92 : List Counts := block 2 0x48d6e109235b4a0

private def w65p92q0 : List Slot := packet 6 0x81c048d6e10840681235b8421818048d6e10840681235b4a01818048d6d28061581235b4a0

private theorem w65p92q0_ok : Clean w65p92q0 := by
  apply clean; decide +kernel

private theorem w65p92_done : Done 65 w65p92 := by
  apply consume (r:=w65p92q0)
  · decide +kernel
  · exact w65p92q0_ok

private def w65p93 : List Counts := block 2 0x490f218123628e0

private def w65p93q0 : List Slot := packet 4 0x18180490f218080581243c8601814248d8a3806250123628e0

private theorem w65p93q0_ok : Clean w65p93q0 := by
  apply clean; decide +kernel

private theorem w65p93_done : Done 65 w65p93 := by
  apply consume (r:=w65p93q0)
  · decide +kernel
  · exact w65p93q0_ok

private def w65p94 : List Counts := block 2 0x4910f281243cc02

private def w65p94q0 : List Slot := packet 5 0x406812443ca0181804910f280805812443ca018180490f300880581243cc02

private theorem w65p94q0_ok : Clean w65p94q0 := by
  apply clean; decide +kernel

private theorem w65p94_done : Done 65 w65p94 := by
  apply consume (r:=w65p94q0)
  · decide +kernel
  · exact w65p94q0_ok

private def w65p95 : List Counts := block 4 0x501ad2814064402501901812525060

private def w65p95q0 : List Slot := packet 4 0x1c0501910080070140640602016049494180a05012525060

private theorem w65p95q0_ok : Clean w65p95q0 := by
  apply clean; decide +kernel

private theorem w65p95_done : Done 65 w65p95 := by
  apply consume (r:=w65p95q0)
  · decide +kernel
  · exact w65p95q0_ok

private def w65p96 : List Counts := block 1 0x1414c860

private theorem w65p96_done : Done 65 w65p96 := by
  apply consume (r:=[])
  · decide +kernel
  · apply clean; decide +kernel

theorem width65 : Clean (openings 65) := by
  have e : profiles (startRank 65) = ((((((w65p0 ++ (w65p1 ++ w65p2)) ++ (w65p3 ++ (w65p4 ++ w65p5))) ++ ((w65p6 ++ (w65p7 ++ w65p8)) ++ (w65p9 ++ (w65p10 ++ w65p11)))) ++ (((w65p12 ++ (w65p13 ++ w65p14)) ++ (w65p15 ++ (w65p16 ++ w65p17))) ++ ((w65p18 ++ (w65p19 ++ w65p20)) ++ (w65p21 ++ (w65p22 ++ w65p23))))) ++ ((((w65p24 ++ (w65p25 ++ w65p26)) ++ (w65p27 ++ (w65p28 ++ w65p29))) ++ ((w65p30 ++ (w65p31 ++ w65p32)) ++ (w65p33 ++ (w65p34 ++ w65p35)))) ++ (((w65p36 ++ (w65p37 ++ w65p38)) ++ (w65p39 ++ (w65p40 ++ w65p41))) ++ ((w65p42 ++ (w65p43 ++ w65p44)) ++ (w65p45 ++ (w65p46 ++ w65p47)))))) ++ (((((w65p48 ++ (w65p49 ++ w65p50)) ++ (w65p51 ++ (w65p52 ++ w65p53))) ++ ((w65p54 ++ (w65p55 ++ w65p56)) ++ (w65p57 ++ (w65p58 ++ w65p59)))) ++ (((w65p60 ++ (w65p61 ++ w65p62)) ++ (w65p63 ++ (w65p64 ++ w65p65))) ++ ((w65p66 ++ (w65p67 ++ w65p68)) ++ (w65p69 ++ (w65p70 ++ w65p71))))) ++ ((((w65p72 ++ (w65p73 ++ w65p74)) ++ (w65p75 ++ (w65p76 ++ w65p77))) ++ ((w65p78 ++ (w65p79 ++ w65p80)) ++ (w65p81 ++ (w65p82 ++ w65p83)))) ++ (((w65p84 ++ (w65p85 ++ w65p86)) ++ (w65p87 ++ (w65p88 ++ w65p89))) ++ ((w65p90 ++ (w65p91 ++ w65p92)) ++ ((w65p93 ++ w65p94) ++ (w65p95 ++ w65p96))))))) := by decide +kernel
  unfold openings
  rw [e]
  exact (combine_done (combine_done (combine_done (combine_done (combine_done (combine_done w65p0_done (combine_done w65p1_done w65p2_done)) (combine_done w65p3_done (combine_done w65p4_done w65p5_done))) (combine_done (combine_done w65p6_done (combine_done w65p7_done w65p8_done)) (combine_done w65p9_done (combine_done w65p10_done w65p11_done)))) (combine_done (combine_done (combine_done w65p12_done (combine_done w65p13_done w65p14_done)) (combine_done w65p15_done (combine_done w65p16_done w65p17_done))) (combine_done (combine_done w65p18_done (combine_done w65p19_done w65p20_done)) (combine_done w65p21_done (combine_done w65p22_done w65p23_done))))) (combine_done (combine_done (combine_done (combine_done w65p24_done (combine_done w65p25_done w65p26_done)) (combine_done w65p27_done (combine_done w65p28_done w65p29_done))) (combine_done (combine_done w65p30_done (combine_done w65p31_done w65p32_done)) (combine_done w65p33_done (combine_done w65p34_done w65p35_done)))) (combine_done (combine_done (combine_done w65p36_done (combine_done w65p37_done w65p38_done)) (combine_done w65p39_done (combine_done w65p40_done w65p41_done))) (combine_done (combine_done w65p42_done (combine_done w65p43_done w65p44_done)) (combine_done w65p45_done (combine_done w65p46_done w65p47_done)))))) (combine_done (combine_done (combine_done (combine_done (combine_done w65p48_done (combine_done w65p49_done w65p50_done)) (combine_done w65p51_done (combine_done w65p52_done w65p53_done))) (combine_done (combine_done w65p54_done (combine_done w65p55_done w65p56_done)) (combine_done w65p57_done (combine_done w65p58_done w65p59_done)))) (combine_done (combine_done (combine_done w65p60_done (combine_done w65p61_done w65p62_done)) (combine_done w65p63_done (combine_done w65p64_done w65p65_done))) (combine_done (combine_done w65p66_done (combine_done w65p67_done w65p68_done)) (combine_done w65p69_done (combine_done w65p70_done w65p71_done))))) (combine_done (combine_done (combine_done (combine_done w65p72_done (combine_done w65p73_done w65p74_done)) (combine_done w65p75_done (combine_done w65p76_done w65p77_done))) (combine_done (combine_done w65p78_done (combine_done w65p79_done w65p80_done)) (combine_done w65p81_done (combine_done w65p82_done w65p83_done)))) (combine_done (combine_done (combine_done w65p84_done (combine_done w65p85_done w65p86_done)) (combine_done w65p87_done (combine_done w65p88_done w65p89_done))) (combine_done (combine_done w65p90_done (combine_done w65p91_done w65p92_done)) (combine_done (combine_done w65p93_done w65p94_done) (combine_done w65p95_done w65p96_done)))))))

end Ternary.Thorn
