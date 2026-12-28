import Ternary.KoelRow

/-! Check all 1732 reduced signatures in the three roles of a letter layer. -/
namespace Ternary.Koel
open Lower Chart
set_option maxHeartbeats 2930000
set_option maxRecDepth 4096

open Poliolimnas Greylag
open Bluebill
set_option maxHeartbeats 14400000

theorem zero_a (j k : Fin 10) : Test 0 full (sample 0 j.val) (sample 0 k.val) := by
  revert j k;decide

theorem zero_b (i k : Fin 10) : Test 0 (sample 0 i.val) full (sample 0 k.val) := by
  revert i k;decide

theorem zero_c (i j : Fin 10) : Test 0 (sample 0 i.val) (sample 0 j.val) full := by
  revert i j;decide

theorem one (i j k : Fin 6) : Test 1 (sample 1 i.val) (sample 1 j.val) (sample 1 k.val) := by
  revert i j k;decide

theorem two (i j k : Fin 10) : Test 2 (sample 2 i.val) (sample 2 j.val) (sample 2 k.val) := by
  revert i j k;decide

theorem three (i j k : Fin 6) : Test 3 (sample 3 i.val) (sample 3 j.val) (sample 3 k.val) := by
  revert i j k;decide

end Ternary.Koel
