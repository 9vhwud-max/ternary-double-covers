import Ternary.ThornIndex

/-! Width 68: equality of each intermediate list, then kernel checks of every split. -/
namespace Ternary.Thorn
set_option maxHeartbeats 4400000
set_option maxRecDepth 4096

set_option maxHeartbeats 85000000
set_option maxRecDepth 28000
set_option Elab.async false


private def w68p0 : List Counts := block 1 0xae2b860

private def w68p0q0 : List Slot := packet 18 0x415202b8ae18124480ae2b86050d202b8ae18162480ae2b860605202b8ae181a0480ae2b860495002b8ae18144400ae2b86058d002b8ae18182400ae2b860685002b8ae18145380ae2b860590e02b8ae18183380ae2b860688e02b8ae18165300ae2b860610c02b8ae181a3300ae2b860

private theorem w68p0q0_ok : Clean w68p0q0 := by
  apply clean; decide +kernel

private def w68p0q1 : List Slot := packet 18 0x481a02b8ae180c4600ae2b86038d802b8ae18102600ae2b860485802b8ae18140600ae2b860315602b8ae180e4580ae2b86040d602b8ae18122580ae2b860505602b8ae18160580ae2b860395402b8ae18104500ae2b86048d402b8ae18142500ae2b860585402b8ae18180500ae2b860

private theorem w68p0q1_ok : Clean w68p0q1 := by
  apply clean; decide +kernel

private def w68p0q2 : List Slot := packet 18 0x491012b8ae18143404ae2b860589012b8ae18181404ae2b860681012b8ae18125384ae2b860510e12b8ae18163384ae2b860608e12b8ae181a1384ae2b86028dc02b8ae180c2700ae2b860385c02b8ae18100700ae2b860291a02b8ae180c3680ae2b860389a02b8ae18101680ae2b860

private theorem w68p0q2_ok : Clean w68p0q2 := by
  apply clean; decide +kernel

private def w68p0q3 : List Slot := packet 18 0x311612b8ae180e3584ae2b860409612b8ae18121584ae2b860501612b8ae180c5504ae2b860391412b8ae18103504ae2b860489412b8ae18141504ae2b860581412b8ae180e5484ae2b860411212b8ae18123484ae2b860509212b8ae18161484ae2b860601212b8ae18105404ae2b860

private theorem w68p0q3_ok : Clean w68p0q3 := by
  apply clean; decide +kernel

private def w68p0q4 : List Slot := packet 18 0x411022b8ae18123408ae2b860509022b8ae18161408ae2b860601022b8ae18083704ae2b860289c12b8ae180c1704ae2b860381c12b8ae180a3684ae2b860309a12b8ae180e1684ae2b860401a12b8ae180a4604ae2b86030d812b8ae180e2604ae2b860405812b8ae18120604ae2b860

private theorem w68p0q4_ok : Clean w68p0q4 := by
  apply clean; decide +kernel

private def w68p0q5 : List Slot := packet 18 0x401822b8ae180a4588ae2b86030d622b8ae180e2588ae2b860405622b8ae18120588ae2b860311422b8ae180e3508ae2b860409422b8ae18121508ae2b860501422b8ae180c5488ae2b860391222b8ae18103488ae2b860489222b8ae18141488ae2b860581222b8ae180e5408ae2b860

private theorem w68p0q5_ok : Clean w68p0q5 := by
  apply clean; decide +kernel

private def w68p0q6 : List Slot := packet 18 0x389432b8ae1810150cae2b860481432b8ae180c448cae2b86038d232b8ae1810248cae2b860485232b8ae1814048cae2b860209c22b8ae180a1708ae2b860301c22b8ae18083688ae2b860289a22b8ae180c1688ae2b860381a22b8ae180a3608ae2b860309822b8ae180e1608ae2b860

private theorem w68p0q6_ok : Clean w68p0q6 := by
  apply clean; decide +kernel

private def w68p0q7 : List Slot := packet 16 0x189c32b8ae1808170cae2b860281c32b8ae1808268cae2b860285a32b8ae180c068cae2b86020d832b8ae180a260cae2b860305832b8ae180e060cae2b86028d632b8ae180c258cae2b860385632b8ae1810058cae2b860291432b8ae180c350cae2b860

private theorem w68p0q7_ok : Clean w68p0q7 := by
  apply clean; decide +kernel

private theorem w68p0_done : Done 68 w68p0 := by
  apply consume (r:=(((w68p0q0 ++ w68p0q1) ++ (w68p0q2 ++ w68p0q3)) ++ ((w68p0q4 ++ w68p0q5) ++ (w68p0q6 ++ w68p0q7))))
  · decide +kernel
  · exact (merge (merge (merge w68p0q0_ok w68p0q1_ok) (merge w68p0q2_ok w68p0q3_ok)) (merge (merge w68p0q4_ok w68p0q5_ok) (merge w68p0q6_ok w68p0q7_ok)))

theorem width68 : Clean (openings 68) := by
  have e : profiles (startRank 68) = w68p0 := by decide +kernel
  unfold openings
  rw [e]
  exact w68p0_done

end Ternary.Thorn
