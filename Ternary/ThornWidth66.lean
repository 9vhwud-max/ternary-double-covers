import Ternary.ThornIndex

/-! Width 66: equality of each intermediate list, then kernel checks of every split. -/
namespace Ternary.Thorn
set_option maxHeartbeats 4400000
set_option maxRecDepth 4096

set_option maxHeartbeats 85000000
set_option maxRecDepth 28000
set_option Elab.async false


private def w66p0 : List Counts := block 2 0x2b52a108ac70520

private def w66p0q0 : List Slot := packet 12 0x29d002b52a108c6400ad4a842395002b52a10904400ad4a84248d002b52a10942400ad4a8422a0e02b52a108c7380ad4a842398e02b52a10905380ad4a842490e02b52a10943380ad4a842

private theorem w66p0q0_ok : Clean w66p0q0 := by
  apply clean; decide +kernel

private def w66p0q1 : List Slot := packet 9 0x100508ad4a842311402b52a108e3500ad4a842409402b52a108a6480ad4a842315202b52a108e4480ad4a84240d202b52a10922480ad4a842

private theorem w66p0q1_ok : Clean w66p0q1 := by
  apply clean; decide +kernel

private theorem w66p0_done : Done 66 w66p0 := by
  apply consume (r:=(w66p0q0 ++ w66p0q1))
  · decide +kernel
  · exact (merge w66p0q0_ok w66p0q1_ok)

private def w66p1 : List Counts := block 2 0x2b547208ad518e0

private def w66p1q0 : List Slot := packet 13 0x106208ad518e02a4c02b546380e7300ad518e0418c02b54638144300ad518e0324a02b546380e8280ad518e041ca02b54638126280ad518e03a4802b54638108200ad518e049c802b54638146200ad518e0

private theorem w66p1q0_ok : Clean w66p1q0 := by
  apply clean; decide +kernel

private def w66p1q1 : List Slot := packet 13 0xe7300ad51c82418c02b54720925300ad51c82510c02b547208c9280ad51c823a0a02b54720907280ad51c82498a02b54720945280ad51c8231ca22b546380a9208ad518e0320822b546380e7208ad518e0

private theorem w66p1q1_ok : Clean w66p1q1 := by
  apply clean; decide +kernel

private def w66p1q2 : List Slot := packet 6 0x31cc12b547208c7380ad51c82398e02b54720924380ad51c822a4c02b547208c8300ad51c82

private theorem w66p1q2_ok : Clean w66p1q2 := by
  apply clean; decide +kernel

private theorem w66p1_done : Done 66 w66p1 := by
  apply consume (r:=(w66p1q0 ++ (w66p1q1 ++ w66p1q2)))
  · decide +kernel
  · exact (merge w66p1q0_ok (merge w66p1q1_ok w66p1q2_ok))

private def w66p2 : List Counts := block 1 0xad58d20

private def w66p2q0 : List Slot := packet 8 0x2a8622b563480e8188ad58d20328422b563480e9108ad58d20420422b56348127108ad58d20424602b56348147180ad58d20

private theorem w66p2q0_ok : Clean w66p2q0 := by
  apply clean; decide +kernel

private theorem w66p2_done : Done 66 w66p2 := by
  apply consume (r:=w66p2q0)
  · decide +kernel
  · exact w66p2q0_ok

private def w66p3 : List Counts := block 1 0xae2b860

private def w66p3q0 : List Slot := packet 7 0x105380ae2b860490e02b8ae18143380ae2b860588e02b8ae18125300ae2b860510c02b8ae18163300ae2b860

private theorem w66p3q0_ok : Clean w66p3q0 := by
  apply clean; decide +kernel

private def w66p3q1 : List Slot := packet 3 0x123400ae2b860509002b8ae18161400ae2b860

private theorem w66p3q1_ok : Clean w66p3q1 := by
  apply clean; decide +kernel

private def w66p3q2 : List Slot := packet 2 0x395002b8ae18104400ae2b860

private theorem w66p3q2_ok : Clean w66p3q2 := by
  apply clean; decide +kernel

private def w66p3q3 : List Slot := packet 1 0x160480ae2b860

private theorem w66p3q3_ok : Clean w66p3q3 := by
  apply clean; decide +kernel

private def w66p3q4 : List Slot := packet 1 0x141480ae2b860

private theorem w66p3q4_ok : Clean w66p3q4 := by
  apply clean; decide +kernel

private def w66p3q5 : List Slot := packet 1 0x122480ae2b860

private theorem w66p3q5_ok : Clean w66p3q5 := by
  apply clean; decide +kernel

private def w66p3q6 : List Slot := packet 3 0xc5480ae2b860391202b8ae18103480ae2b860

private theorem w66p3q6_ok : Clean w66p3q6 := by
  apply clean; decide +kernel

private def w66p3q7 : List Slot := packet 2 0x485402b8ae18140500ae2b860

private theorem w66p3q7_ok : Clean w66p3q7 := by
  apply clean; decide +kernel

private def w66p3q8 : List Slot := packet 7 0xc3580ae2b860389602b8ae18101580ae2b860481602b8ae180c4500ae2b86038d402b8ae18102500ae2b860

private theorem w66p3q8_ok : Clean w66p3q8 := by
  apply clean; decide +kernel

private def w66p3q9 : List Slot := packet 1 0x100600ae2b860

private theorem w66p3q9_ok : Clean w66p3q9 := by
  apply clean; decide +kernel

private def w66p3q10 : List Slot := packet 16 0x281a22b8ae180c0608ae2b860381622b8ae18100508ae2b86030d222b8ae18120488ae2b860311022b8ae180e3408ae2b860409022b8ae18082700ae2b860301c02b8ae180a2680ae2b860305a02b8ae180e0680ae2b860309802b8ae180e1600ae2b860

private theorem w66p3q10_ok : Clean w66p3q10 := by
  apply clean; decide +kernel

private def w66p3q11 : List Slot := packet 1 0x80708ae2b860

private theorem w66p3q11_ok : Clean w66p3q11 := by
  apply clean; decide +kernel

private theorem w66p3_done : Done 66 w66p3 := by
  apply consume (r:=(((w66p3q0 ++ (w66p3q1 ++ w66p3q2)) ++ (w66p3q3 ++ (w66p3q4 ++ w66p3q5))) ++ ((w66p3q6 ++ (w66p3q7 ++ w66p3q8)) ++ (w66p3q9 ++ (w66p3q10 ++ w66p3q11)))))
  · decide +kernel
  · exact (merge (merge (merge w66p3q0_ok (merge w66p3q1_ok w66p3q2_ok)) (merge w66p3q3_ok (merge w66p3q4_ok w66p3q5_ok))) (merge (merge w66p3q6_ok (merge w66p3q7_ok w66p3q8_ok)) (merge w66p3q9_ok (merge w66p3q10_ok w66p3q11_ok))))

private def w66p4 : List Counts := block 1 0xae2bc02

private def w66p4q0 : List Slot := packet 6 0x315202b8af008e4480ae2bc0240d202b8af00922480ae2bc02505202b8af00960480ae2bc02

private theorem w66p4q0_ok : Clean w66p4q0 := by
  apply clean; decide +kernel

private def w66p4q1 : List Slot := packet 12 0x309802b8af008e1600ae2bc02401802b8af008c3580ae2bc02389602b8af00901580ae2bc02481602b8af008c4500ae2bc0238d402b8af00902500ae2bc02485402b8af00940500ae2bc02

private theorem w66p4q1_ok : Clean w66p4q1 := by
  apply clean; decide +kernel

private def w66p4q2 : List Slot := packet 8 0x281e02b8af00882700ae2bc02285c02b8af008c0700ae2bc02289a02b8af008c1680ae2bc02381a02b8af008a3600ae2bc02

private theorem w66p4q2_ok : Clean w66p4q2 := by
  apply clean; decide +kernel

private theorem w66p4_done : Done 66 w66p4 := by
  apply consume (r:=(w66p4q0 ++ (w66p4q1 ++ w66p4q2)))
  · decide +kernel
  · exact (merge w66p4q0_ok (merge w66p4q1_ok w66p4q2_ok))

private def w66p5 : List Counts := block 1 0xae32ca0

private def w66p5q0 : List Slot := packet 10 0x490e02b8cb28143380ae32ca0588e02b8cb28106300ae32ca0494c02b8cb28144300ae32ca058cc02b8cb28126280ae32ca0514a02b8cb28164280ae32ca0

private theorem w66p5q0_ok : Clean w66p5q0 := by
  apply clean; decide +kernel

private def w66p5q1 : List Slot := packet 13 0xc5480ae32ca0391202b8cb28103480ae32ca0489202b8cb28141480ae32ca0319002b8cb280e5400ae32ca0411002b8cb28123400ae32ca0509002b8cb28161400ae32ca0398e02b8cb28105380ae32ca0

private theorem w66p5q1_ok : Clean w66p5q1 := by
  apply clean; decide +kernel

private def w66p5q2 : List Slot := packet 15 0xe0588ae32ca0401422b8cb28120488ae32ca0390e22b8cb280c6308ae32ca0394c22b8cb28104308ae32ca048cc22b8cb280c3580ae32ca0389602b8cb28120580ae32ca038d402b8cb28102500ae32ca0485402b8cb28140500ae32ca0

private theorem w66p5q2_ok : Clean w66p5q2 := by
  apply clean; decide +kernel

private theorem w66p5_done : Done 66 w66p5 := by
  apply consume (r:=(w66p5q0 ++ (w66p5q1 ++ w66p5q2)))
  · decide +kernel
  · exact (merge w66p5q0_ok (merge w66p5q1_ok w66p5q2_ok))

private def w66p6 : List Counts := block 1 0xae33042

private def w66p6q0 : List Slot := packet 10 0x395002b8cc10904400ae3304248d002b8cc10942400ae33042585002b8cc108e6380ae33042414e02b8cc10924380ae3304250ce02b8cc10962380ae33042

private theorem w66p6q0_ok : Clean w66p6q0 := by
  apply clean; decide +kernel

private def w66p6q1 : List Slot := packet 14 0x389602b8cc10901580ae33042481602b8cc108c4500ae3304238d402b8cc10902500ae33042485402b8cc10940500ae33042315202b8cc108e4480ae3304240d202b8cc10922480ae33042505202b8cc108c6400ae33042

private theorem w66p6q1_ok : Clean w66p6q1 := by
  apply clean; decide +kernel

private def w66p6q2 : List Slot := packet 12 0x301822b8cc108e0588ae33042401422b8cc10920488ae33042381812b8cc10900584ae33042481412b8cc108e4404ae3304228d802b8cc108c2600ae33042401802b8cc108c3580ae33042

private theorem w66p6q2_ok : Clean w66p6q2 := by
  apply clean; decide +kernel

private theorem w66p6_done : Done 66 w66p6 := by
  apply consume (r:=(w66p6q0 ++ (w66p6q1 ++ w66p6q2)))
  · decide +kernel
  · exact (merge w66p6q0_ok (merge w66p6q1_ok w66p6q2_ok))

private def w66p7 : List Counts := block 1 0xae3a0e0

private def w66p7q0 : List Slot := packet 12 0x39cc02b8e838106300ae3a0e0494c02b8e838144300ae3a0e058cc02b8e838107280ae3a0e0498a02b8e838145280ae3a0e0590a02b8e838127200ae3a0e0518802b8e838165200ae3a0e0

private theorem w66p7q0_ok : Clean w66p7q0 := by
  apply clean; decide +kernel

private def w66p7q1 : List Slot := packet 14 0x31ca22b8e8380e6288ae3a0e0414a22b8e8380e7208ae3a0e0418822b8e838125208ae3a0e0510822b8e8380c6400ae3a0e0411002b8e838123400ae3a0e0398e02b8e838105380ae3a0e0490e02b8e838143380ae3a0e0

private theorem w66p7q1_ok : Clean w66p7q1 := by
  apply clean; decide +kernel

private theorem w66p7_done : Done 66 w66p7 := by
  apply consume (r:=(w66p7q0 ++ w66p7q1))
  · decide +kernel
  · exact (merge w66p7q0_ok w66p7q1_ok)

private def w66p8 : List Counts := block 2 0x2bc51008af14060

private def w66p8q0 : List Slot := packet 7 0x160480af14060509002bc5018161400af14060601002bc5018162380af14060604e02bc5018182300af14060

private theorem w66p8q0_ok : Clean w66p8q0 := by
  apply clean; decide +kernel

private def w66p8q1 : List Slot := packet 11 0xc2600af14060385802bc5018100600af14060389602bc5018101580af14060481602bc5018102500af14060485402bc5018140500af14060489202bc5018141480af14060

private theorem w66p8q1_ok : Clean w66p8q1 := by
  apply clean; decide +kernel

private def w66p8q2 : List Slot := packet 15 0x160480af14402281a22bc50180c0608af14060381622bc5018100508af14060405222bc5018120488af14060409022bc5018121408af14060501022bc50180a0780af14060285c02bc50180c0700af14060305a02bc50180e0680af14060

private theorem w66p8q2_ok : Clean w66p8q2 := by
  apply clean; decide +kernel

private def w66p8q3 : List Slot := packet 9 0x100600af14402389602bc5100901580af14402481602bc5100902500af14402485402bc5100940500af14402489202bc5100941480af14402

private theorem w66p8q3_ok : Clean w66p8q3 := by
  apply clean; decide +kernel

private def w66p8q4 : List Slot := packet 7 0xa0780af14402285c02bc51008c0700af14402305a02bc51008e0680af14402309802bc51008e1600af14402

private theorem w66p8q4_ok : Clean w66p8q4 := by
  apply clean; decide +kernel

private theorem w66p8_done : Done 66 w66p8 := by
  apply consume (r:=((w66p8q0 ++ w66p8q1) ++ (w66p8q2 ++ (w66p8q3 ++ w66p8q4))))
  · decide +kernel
  · exact (merge (merge w66p8q0_ok w66p8q1_ok) (merge w66p8q2_ok (merge w66p8q3_ok w66p8q4_ok)))

private def w66p9 : List Counts := block 2 0x32601480af1b4a0

private def w66p9q0 : List Slot := packet 11 0x160480af1b4a048d002bc6d28142400af1b4a0585002bc6d28180400af1b4a050ce02bc6d28162380af1b4a0604e02bc6d28163300af1b4a0608c02bc6d28183280af1b4a0

private theorem w66p9q0_ok : Clean w66p9q0 := by
  apply clean; decide +kernel

private def w66p9q1 : List Slot := packet 14 0x381a02bc6d280c2600af1b4a0385802bc6d28100600af1b4a0389602bc6d28101580af1b4a0481602bc6d280e3500af1b4a0409402bc6d28121500af1b4a0501402bc6d28103480af1b4a0489202bc6d28141480af1b4a0

private theorem w66p9q1_ok : Clean w66p9q1 := by
  apply clean; decide +kernel

private def w66p9q2 : List Slot := packet 12 0x281a22bc6d280c0608af1b4a0381622bc6d28100508af1b4a0481222bc6d28140408af1b4a040ce22bc6d28122388af1b4a048cc22bc6d28142308af1b4a0584c22bc6d280a2680af1b4a0

private theorem w66p9q2_ok : Clean w66p9q2 := by
  apply clean; decide +kernel

private theorem w66p9_done : Done 66 w66p9 := by
  apply consume (r:=(w66p9q0 ++ (w66p9q1 ++ w66p9q2)))
  · decide +kernel
  · exact (merge w66p9q0_ok (merge w66p9q1_ok w66p9q2_ok))

private def w66p10 : List Counts := block 1 0xca5a842

private def w66p10q0 : List Slot := packet 12 0x21d003296a108a6400ca5a842315003296a108e4400ca5a84240d003296a10922400ca5a842220e03296a108a7380ca5a842318e03296a108e5380ca5a842410e03296a10923380ca5a842

private theorem w66p10q0_ok : Clean w66p10q0 := by
  apply clean; decide +kernel

private def w66p10q1 : List Slot := packet 9 0xe0508ca5a842291403296a108c3500ca5a842389403296a10886480ca5a842295203296a108c4480ca5a84238d203296a10902480ca5a842

private theorem w66p10q1_ok : Clean w66p10q1 := by
  apply clean; decide +kernel

private theorem w66p10_done : Done 66 w66p10 := by
  apply consume (r:=(w66p10q0 ++ w66p10q1))
  · decide +kernel
  · exact (merge w66p10q0_ok w66p10q1_ok)

private def w66p11 : List Counts := block 1 0xca618e0

private def w66p11q0 : List Slot := packet 13 0xe6208ca618e0224c032986380c7300ca618e0398c03298638124300ca618e02a4a032986380c8280ca618e039ca03298638106280ca618e03248032986380e8200ca618e041c803298638126200ca618e0

private theorem w66p11q0_ok : Clean w66p11q0 := by
  apply clean; decide +kernel

private def w66p11q1 : List Slot := packet 4 0x29ca23298638089208ca618e02a08232986380c7208ca618e0

private theorem w66p11q1_ok : Clean w66p11q1 := by
  apply clean; decide +kernel

private theorem w66p11_done : Done 66 w66p11 := by
  apply consume (r:=(w66p11q0 ++ w66p11q1))
  · decide +kernel
  · exact (merge w66p11q0_ok w66p11q1_ok)

private def w66p12 : List Counts := block 1 0xcb3b860

private def w66p12q0 : List Slot := packet 10 0x318e032cee180e5380cb3b860410e032cee18123380cb3b860508e032cee180c7300cb3b860398c032cee18105300cb3b860490c032cee18143300cb3b860

private theorem w66p12q0_ok : Clean w66p12q0 := by
  apply clean; decide +kernel

private def w66p12q1 : List Slot := packet 6 0x2990032cee180c5400cb3b8603910032cee18103400cb3b8604890032cee18141400cb3b860

private theorem w66p12q1_ok : Clean w66p12q1 := by
  apply clean; decide +kernel

private def w66p12q2 : List Slot := packet 1 0x140480cb3b860

private theorem w66p12q2_ok : Clean w66p12q2 := by
  apply clean; decide +kernel

private def w66p12q3 : List Slot := packet 1 0x121480cb3b860

private theorem w66p12q3_ok : Clean w66p12q3 := by
  apply clean; decide +kernel

private def w66p12q4 : List Slot := packet 1 0x102480cb3b860

private theorem w66p12q4_ok : Clean w66p12q4 := by
  apply clean; decide +kernel

private def w66p12q5 : List Slot := packet 1 0xe3480cb3b860

private theorem w66p12q5_ok : Clean w66p12q5 := by
  apply clean; decide +kernel

private def w66p12q6 : List Slot := packet 1 0xc4480cb3b860

private theorem w66p12q6_ok : Clean w66p12q6 := by
  apply clean; decide +kernel

private def w66p12q7 : List Slot := packet 1 0xa5480cb3b860

private theorem w66p12q7_ok : Clean w66p12q7 := by
  apply clean; decide +kernel

private def w66p12q8 : List Slot := packet 1 0x120500cb3b860

private theorem w66p12q8_ok : Clean w66p12q8 := by
  apply clean; decide +kernel

private def w66p12q9 : List Slot := packet 1 0x101500cb3b860

private theorem w66p12q9_ok : Clean w66p12q9 := by
  apply clean; decide +kernel

private def w66p12q10 : List Slot := packet 1 0xe2500cb3b860

private theorem w66p12q10_ok : Clean w66p12q10 := by
  apply clean; decide +kernel

private def w66p12q11 : List Slot := packet 1 0xc3500cb3b860

private theorem w66p12q11_ok : Clean w66p12q11 := by
  apply clean; decide +kernel

private def w66p12q12 : List Slot := packet 1 0xa4500cb3b860

private theorem w66p12q12_ok : Clean w66p12q12 := by
  apply clean; decide +kernel

private def w66p12q13 : List Slot := packet 1 0x100580cb3b860

private theorem w66p12q13_ok : Clean w66p12q13 := by
  apply clean; decide +kernel

private def w66p12q14 : List Slot := packet 1 0xe1580cb3b860

private theorem w66p12q14_ok : Clean w66p12q14 := by
  apply clean; decide +kernel

private def w66p12q15 : List Slot := packet 1 0xc2580cb3b860

private theorem w66p12q15_ok : Clean w66p12q15 := by
  apply clean; decide +kernel

private def w66p12q16 : List Slot := packet 1 0xa3580cb3b860

private theorem w66p12q16_ok : Clean w66p12q16 := by
  apply clean; decide +kernel

private def w66p12q17 : List Slot := packet 1 0xe0600cb3b860

private theorem w66p12q17_ok : Clean w66p12q17 := by
  apply clean; decide +kernel

private def w66p12q18 : List Slot := packet 1 0xc1600cb3b860

private theorem w66p12q18_ok : Clean w66p12q18 := by
  apply clean; decide +kernel

private def w66p12q19 : List Slot := packet 1 0xa2600cb3b860

private theorem w66p12q19_ok : Clean w66p12q19 := by
  apply clean; decide +kernel

private def w66p12q20 : List Slot := packet 1 0xc0680cb3b860

private theorem w66p12q20_ok : Clean w66p12q20 := by
  apply clean; decide +kernel

private def w66p12q21 : List Slot := packet 3 0xa0700cb3b860209a032cee180a1680cb3b860

private theorem w66p12q21_ok : Clean w66p12q21 := by
  apply clean; decide +kernel

private def w66p12q22 : List Slot := packet 6 0x28d2232cee18100488cb3b8602910232cee180c3408cb3b8603890232cee18062700cb3b860

private theorem w66p12q22_ok : Clean w66p12q22 := by
  apply clean; decide +kernel

private def w66p12q23 : List Slot := packet 1 0xe0508cb3b860

private theorem w66p12q23_ok : Clean w66p12q23 := by
  apply clean; decide +kernel

private def w66p12q24 : List Slot := packet 1 0xc0588cb3b860

private theorem w66p12q24_ok : Clean w66p12q24 := by
  apply clean; decide +kernel

private def w66p12q25 : List Slot := packet 2 0x201a232cee180a0608cb3b860

private theorem w66p12q25_ok : Clean w66p12q25 := by
  apply clean; decide +kernel

private def w66p12q26 : List Slot := packet 1 0x60708cb3b860

private theorem w66p12q26_ok : Clean w66p12q26 := by
  apply clean; decide +kernel

private theorem w66p12_done : Done 66 w66p12 := by
  apply consume (r:=((((w66p12q0 ++ (w66p12q1 ++ w66p12q2)) ++ (w66p12q3 ++ (w66p12q4 ++ w66p12q5))) ++ ((w66p12q6 ++ (w66p12q7 ++ w66p12q8)) ++ ((w66p12q9 ++ w66p12q10) ++ (w66p12q11 ++ w66p12q12)))) ++ (((w66p12q13 ++ (w66p12q14 ++ w66p12q15)) ++ ((w66p12q16 ++ w66p12q17) ++ (w66p12q18 ++ w66p12q19))) ++ ((w66p12q20 ++ (w66p12q21 ++ w66p12q22)) ++ ((w66p12q23 ++ w66p12q24) ++ (w66p12q25 ++ w66p12q26))))))
  · decide +kernel
  · exact (merge (merge (merge (merge w66p12q0_ok (merge w66p12q1_ok w66p12q2_ok)) (merge w66p12q3_ok (merge w66p12q4_ok w66p12q5_ok))) (merge (merge w66p12q6_ok (merge w66p12q7_ok w66p12q8_ok)) (merge (merge w66p12q9_ok w66p12q10_ok) (merge w66p12q11_ok w66p12q12_ok)))) (merge (merge (merge w66p12q13_ok (merge w66p12q14_ok w66p12q15_ok)) (merge (merge w66p12q16_ok w66p12q17_ok) (merge w66p12q18_ok w66p12q19_ok))) (merge (merge w66p12q20_ok (merge w66p12q21_ok w66p12q22_ok)) (merge (merge w66p12q23_ok w66p12q24_ok) (merge w66p12q25_ok w66p12q26_ok)))))

private def w66p13 : List Counts := block 1 0xcb3bc02

private def w66p13q0 : List Slot := packet 9 0xe2500cb3bc024054032cef00920500cb3bc022952032cef008c4480cb3bc0238d2032cef00902480cb3bc024852032cef00940480cb3bc02

private theorem w66p13q0_ok : Clean w66p13q0 := by
  apply clean; decide +kernel

private def w66p13q1 : List Slot := packet 1 0xc3500cb3bc02

private theorem w66p13q1_ok : Clean w66p13q1 := by
  apply clean; decide +kernel

private def w66p13q2 : List Slot := packet 9 0x83600cb3bc022898032cef008c1600cb3bc023818032cef008a3580cb3bc023096032cef008e1580cb3bc024016032cef008a4500cb3bc02

private theorem w66p13q2_ok : Clean w66p13q2 := by
  apply clean; decide +kernel

private def w66p13q3 : List Slot := packet 7 0x80780cb3bc02189c032cef00881700cb3bc02281c032cef00882680cb3bc02285a032cef008c0680cb3bc02

private theorem w66p13q3_ok : Clean w66p13q3 := by
  apply clean; decide +kernel

private theorem w66p13_done : Done 66 w66p13 := by
  apply consume (r:=((w66p13q0 ++ w66p13q1) ++ (w66p13q2 ++ w66p13q3)))
  · decide +kernel
  · exact (merge (merge w66p13q0_ok w66p13q1_ok) (merge w66p13q2_ok w66p13q3_ok))

private def w66p14 : List Counts := block 1 0xcb42ca0

private def w66p14q0 : List Slot := packet 11 0x142380cb42ca031cc032d0b280e6300cb42ca0414c032d0b28124300cb42ca050cc032d0b280c8280cb42ca039ca032d0b28106280cb42ca0494a032d0b28144280cb42ca0

private theorem w66p14q0_ok : Clean w66p14q0 := by
  apply clean; decide +kernel

private def w66p14q1 : List Slot := packet 12 0x4852032d0b280a6400cb42ca03150032d0b280e4400cb42ca040d0032d0b28122400cb42ca05050032d0b280a7380cb42ca0318e032d0b280e5380cb42ca0410e032d0b28123380cb42ca0

private theorem w66p14q1_ok : Clean w66p14q1 := by
  apply clean; decide +kernel

private def w66p14q2 : List Slot := packet 7 0xe2500cb42ca04054032d0b28120500cb42ca02952032d0b280c4480cb42ca038d2032d0b28102480cb42ca0

private theorem w66p14q2_ok : Clean w66p14q2 := by
  apply clean; decide +kernel

private def w66p14q3 : List Slot := packet 1 0xc3500cb42ca0

private theorem w66p14q3_ok : Clean w66p14q3 := by
  apply clean; decide +kernel

private def w66p14q4 : List Slot := packet 11 0xc0588cb42ca03814232d0b28100488cb42ca0310e232d0b280a6308cb42ca0314c232d0b280e4308cb42ca040cc232d0b280a3580cb42ca03096032d0b28100580cb42ca0

private theorem w66p14q4_ok : Clean w66p14q4 := by
  apply clean; decide +kernel

private theorem w66p14_done : Done 66 w66p14 := by
  apply consume (r:=((w66p14q0 ++ w66p14q1) ++ (w66p14q2 ++ (w66p14q3 ++ w66p14q4))))
  · decide +kernel
  · exact (merge (merge w66p14q0_ok w66p14q1_ok) (merge w66p14q2_ok (merge w66p14q3_ok w66p14q4_ok)))

private def w66p15 : List Counts := block 1 0xcc24060

private def w66p15q0 : List Slot := packet 10 0x489003309018141400cc24060581003309018104380cc2406048ce03309018142380cc24060584e03309018124300cc2406050cc03309018162300cc24060

private theorem w66p15q0_ok : Clean w66p15q0 := by
  apply clean; decide +kernel

private def w66p15q1 : List Slot := packet 9 0x101500cc240604814033090180c4480cc2406038d203309018102480cc24060485203309018140480cc24060391003309018103400cc24060

private theorem w66p15q1_ok : Clean w66p15q1 := by
  apply clean; decide +kernel

private def w66p15q2 : List Slot := packet 5 0xc2580cc24060385603309018100580cc2406030d4033090180e2500cc24060

private theorem w66p15q2_ok : Clean w66p15q2 := by
  apply clean; decide +kernel

private def w66p15q3 : List Slot := packet 3 0xa2600cc240603058033090180e0600cc24060

private theorem w66p15q3_ok : Clean w66p15q3 := by
  apply clean; decide +kernel

private def w66p15q4 : List Slot := packet 13 0xa3488cc240603092233090180e1488cc240604012233090180c3408cc24060389023309018101408cc24060481023309018080780cc24060205c033090180a0700cc24060285a033090180c0680cc24060

private theorem w66p15q4_ok : Clean w66p15q4 := by
  apply clean; decide +kernel

private def w66p15q5 : List Slot := packet 4 0x201a233090180a0608cc240603016233090180e0508cc24060

private theorem w66p15q5_ok : Clean w66p15q5 := by
  apply clean; decide +kernel

private theorem w66p15_done : Done 66 w66p15 := by
  apply consume (r:=((w66p15q0 ++ (w66p15q1 ++ w66p15q2)) ++ (w66p15q3 ++ (w66p15q4 ++ w66p15q5))))
  · decide +kernel
  · exact (merge (merge w66p15q0_ok (merge w66p15q1_ok w66p15q2_ok)) (merge w66p15q3_ok (merge w66p15q4_ok w66p15q5_ok)))

private def w66p16 : List Counts := block 1 0xe84b860

private def w66p16q0 : List Slot := packet 10 0x38d003a12e18102400e84b860298e03a12e180c5380e84b860390e03a12e18103380e84b86029cc03a12e180c6300e84b860394c03a12e18104300e84b860

private theorem w66p16q0_ok : Clean w66p16q0 := by
  apply clean; decide +kernel

private def w66p16q1 : List Slot := packet 11 0xc2500e84b860385403a12e18100500e84b860215203a12e180a4480e84b86030d203a12e180e2480e84b860405203a12e18086400e84b860295003a12e180c4400e84b860

private theorem w66p16q1_ok : Clean w66p16q1 := by
  apply clean; decide +kernel

private def w66p16q2 : List Slot := packet 9 0x82600e84b860285803a12e180c0600e84b86020d603a12e180a2580e84b860305603a12e180e0580e84b860211403a12e180a3500e84b860

private theorem w66p16q2_ok : Clean w66p16q2 := by
  apply clean; decide +kernel

private def w66p16q3 : List Slot := packet 5 0x42700e84b860201c03a12e18062680e84b860205a03a12e180a0680e84b860

private theorem w66p16q3_ok : Clean w66p16q3 := by
  apply clean; decide +kernel

private def w66p16q4 : List Slot := packet 10 0x101c23a12e18060688e84b860201823a12e180a0588e84b860301423a12e18083488e84b860381223a12e18084408e84b86028d023a12e180c2408e84b860

private theorem w66p16q4_ok : Clean w66p16q4 := by
  apply clean; decide +kernel

private theorem w66p16_done : Done 66 w66p16 := by
  apply consume (r:=((w66p16q0 ++ w66p16q1) ++ (w66p16q2 ++ (w66p16q3 ++ w66p16q4))))
  · decide +kernel
  · exact (merge (merge w66p16q0_ok w66p16q1_ok) (merge w66p16q2_ok (merge w66p16q3_ok w66p16q4_ok)))

theorem width66 : Clean (openings 66) := by
  have e : profiles (startRank 66) = ((((w66p0 ++ w66p1) ++ (w66p2 ++ w66p3)) ++ ((w66p4 ++ w66p5) ++ (w66p6 ++ w66p7))) ++ (((w66p8 ++ w66p9) ++ (w66p10 ++ w66p11)) ++ ((w66p12 ++ w66p13) ++ (w66p14 ++ (w66p15 ++ w66p16))))) := by decide +kernel
  unfold openings
  rw [e]
  exact (combine_done (combine_done (combine_done (combine_done w66p0_done w66p1_done) (combine_done w66p2_done w66p3_done)) (combine_done (combine_done w66p4_done w66p5_done) (combine_done w66p6_done w66p7_done))) (combine_done (combine_done (combine_done w66p8_done w66p9_done) (combine_done w66p10_done w66p11_done)) (combine_done (combine_done w66p12_done w66p13_done) (combine_done w66p14_done (combine_done w66p15_done w66p16_done)))))

end Ternary.Thorn
