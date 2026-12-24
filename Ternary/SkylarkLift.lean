import Ternary.SkylarkSharp

/-! Two unconditional position-sensitive linear tests for six-dimensional rank profiles. -/
namespace Ternary.Skylark
open Lower Chart
set_option maxHeartbeats 8400000
set_option maxRecDepth 4096


open Joint Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn Support Larch

theorem top_lift {L : List (Box 6)} (h : Double L) :
    4500 ≤ 90*C L 0 + 100*C L 1 + 104*C L 2 + 96*C L 3 + 64*C L 4 := by
  have u := Hazel.lift_four (d:=5) (a:=15) (b:=14) (c:=12) (t:=8) (m:=250) h
    (fun _ p => price p)
  omega

theorem front_lift {L : List (Box 6)} (h : Double L) :
    21492 ≤ 666*C L 0 + 772*C L 1 + 680*C L 2 + 432*C L 3 + 192*C L 4 := by
  have u := Hazel.lift_four (d:=5) (a:=111) (b:=110) (c:=60) (t:=24) (m:=1194) h
    (fun _ p => front p)
  omega

theorem point_layers {L : List (Box 6)} (h : Double L) (a : C L 0=2) (b : C L 1=0) :
    ∃ k v z : Nat, C L 2 = 12+2*k ∧ C L 3+5*k = 20+2*v ∧
      C L 4+3*v = 18+4*k+2*z ∧ k ≤ 8*z := by
  have p := (six h a b).1
  have u := top_lift h
  have m := Hazel.pair_price (by decide) h
  have r := Hazel.mod32 h
  rw [a,b] at r
  have k : ∃ k : Nat, C L 2=12+2*k := ⟨(C L 2-12)/2, by omega⟩
  obtain ⟨k,hk⟩ := k
  have v : ∃ v : Nat, C L 3+5*k=20+2*v := ⟨(C L 3+5*k-20)/2, by omega⟩
  obtain ⟨v,hv⟩ := v
  exact ⟨k,v,(C L 4+3*v-(18+4*k))/2,hk,hv,by omega,by omega⟩

def phi (a b c t e : Nat) := 129*a + 98*b + 68*c + 40*t + 16*e

theorem point_alt {L : List (Box 6)} (h : Double L) (a : C L 0=2) (b : C L 1=0) :
    2194 ≤ phi (C L 0) (C L 1) (C L 2) (C L 3) (C L 4) ∨
      (C L 2=12 ∧ C L 3=20 ∧ C L 4=18) := by
  obtain ⟨k,v,z,x,y,w,t⟩ := point_layers h a b
  unfold phi
  omega

end Ternary.Skylark
