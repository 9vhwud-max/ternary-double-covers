import Ternary.BluebillFloor

/-! The six line taxes depend on one joint three-by-three support. -/
namespace Ternary.Bluebill
open Lower Chart
set_option maxHeartbeats 2920000
set_option maxRecDepth 4096

open Poliolimnas Greylag
def minimum : Nat → Nat → Nat
  | 0,0 => 46494
  | 0,1 => 47552
  | 0,2 => 48346
  | 0,3 => 48875
  | 0,4 => 49669
  | 0,5 => 50198
  | 0,6 => 50464
  | 0,7 => 50993
  | 0,8 => 51258
  | 0,9 => 51258
  | 1,0 => 68076
  | 1,1 => 70400
  | 1,2 => 71530
  | 1,3 => 72599
  | 1,4 => 72596
  | 1,5 => 73665
  | 1,6 => 73540
  | 1,7 => 74609
  | 1,8 => 74484
  | 1,9 => 74298
  | 2,0 => 76548
  | 2,1 => 77748
  | 2,2 => 78513
  | 2,3 => 79058
  | 2,4 => 79608
  | 2,5 => 80153
  | 2,6 => 80263
  | 2,7 => 80808
  | 2,8 => 80918
  | 2,9 => 80808
  | _,_ => 0

def rows (f : Nat) (q : Mat) := tri fun i => tax f (tri (q i))
def both (f : Nat) (q : Mat) := rows f q+rows f (Baldibis.rev q)

set_option maxHeartbeats 12000000 in
theorem binary_table (f : Fin 3) (a b c d e h j k n : Fin 2) :
    minimum f.val (a.val+b.val+c.val+(d.val+e.val+h.val)+(j.val+k.val+n.val)) ≤
      tax f.val (a.val+b.val+c.val)+tax f.val (d.val+e.val+h.val)+tax f.val (j.val+k.val+n.val)+
      (tax f.val (a.val+d.val+j.val)+tax f.val (b.val+e.val+k.val)+tax f.val (c.val+h.val+n.val)) := by
  revert f a b c d e h j k n
  decide

theorem floor_panel {f : Nat} (r : f≤2) (q : Mat) (v : ∀ i j, q i j≤1) :
    minimum f (sq q)≤both f q := by
  let u (i j) : Fin 2 := ⟨q i j,Nat.lt_succ_of_le (v i j)⟩
  exact binary_table ⟨f,Nat.lt_succ_of_le r⟩ (u 0 0) (u 0 1) (u 0 2)
    (u 1 0) (u 1 1) (u 1 2) (u 2 0) (u 2 1) (u 2 2)

end Ternary.Bluebill
