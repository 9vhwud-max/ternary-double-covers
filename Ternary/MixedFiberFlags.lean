import Ternary.MixedFiber

/-! A small line lookup table, checked at the fourth-cut representative
of each line. It speeds up independent verification of the degrees. -/
namespace Ternary.Active.Refine.Foot.Mixed
open Chart Lower SupportCode
attribute [local instance] eachCut

def table : Fin 5 → Nat
  | 0 => 0xff00f0f00ff00000a93093a03a90000056306350356000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 1 => 0x3300033030300000000000000000000000000000000000000000000000000000303033000330000000000000000000000000000000000000000000000000000003303030330000000000000000000000000000000000000000000000000
  | 2 => 0xff000000000000009a30000000000000653000000000000000000000000000000ff000000000000039a000000000000036500000000000000000000000000000f0f0000000000000a390000000000000536000000000000
  | 3 => 0xf000f000000030009000a000000030006000500000000000000000000000f000f000000000009000a0003000000060005000300000000000000000000000f0000000f0000000a000300090000000500030006000
  | _ => 0x88000880808000008800088080800000000000000000000000000000000000008080880008800000808088000880000000000000000000000000000000000000088080808800000008808080880

def flag (i : Fin 5) (x : Window 5) : Nat := mask (bit (table i)) (put x i none)

set_option maxHeartbeats 900000 in
private theorem row0 : ∀ a b c d : Cut, flag 0 (none,a,b,c,d,()) =
    if allAt 0 fast (none,a,b,c,d,()) = 6 then 1 else 0 := by
  decide +kernel

set_option maxHeartbeats 900000 in
private theorem row1 : ∀ a b c d : Cut, flag 1 (a,none,b,c,d,()) =
    if allAt 1 fast (a,none,b,c,d,()) = 6 then 1 else 0 := by
  decide +kernel

set_option maxHeartbeats 900000 in
private theorem row2 : ∀ a b c d : Cut, flag 2 (a,b,none,c,d,()) =
    if allAt 2 fast (a,b,none,c,d,()) = 6 then 1 else 0 := by
  decide +kernel

set_option maxHeartbeats 900000 in
private theorem row3 : ∀ a b c d : Cut, flag 3 (a,b,c,none,d,()) =
    if allAt 3 fast (a,b,c,none,d,()) = 6 then 1 else 0 := by
  decide +kernel

set_option maxHeartbeats 900000 in
private theorem row4 : ∀ a b c d : Cut, flag 4 (a,b,c,d,none,()) =
    if allAt 4 fast (a,b,c,d,none,()) = 6 then 1 else 0 := by
  decide +kernel

theorem flag_eq (i : Fin 5) (x : Window 5) :
    flag i x = if allAt i (count B) x = 6 then 1 else 0 := by
  rw [count_eq]
  suffices flag i (put x i none) =
      if allAt i fast (put x i none) = 6 then 1 else 0 by
    have h : allAt i fast (put x i none) = allAt i fast x := by
      simp only [allAt,sum4,sum3,put_twice]
    have f : flag i (put x i none) = flag i x := by simp only [flag,put_twice]
    rw [h,f] at this
    exact this
  rcases x with ⟨a,b,c,d,e,⟨⟩⟩
  rcases (show i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 by omega) with rfl|rfl|rfl|rfl|rfl
  · exact row0 b c d e
  · exact row1 a c d e
  · exact row2 a b d e
  · exact row3 a b c e
  · exact row4 a b c d

end Ternary.Active.Refine.Foot.Mixed
