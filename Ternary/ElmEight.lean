import Ternary.ElmSplice

/-! Exact amplification by replacing one occurrence by eight. -/
namespace Ternary.Elm
open Lower Cycle CometCore Dawn
set_option maxHeartbeats 5200000
set_option maxRecDepth 4096

open Wall Lift

theorem growNine {r : Nat} {b : Box r} {B : List (Box r)}
    (p : Pure (b::B)) (h : Twice (b::B)) :
    ∃ L : List (Box (r+4)), Pure L ∧ Twice L ∧
      L.length = (b::B).length+7 ∧ bill L = 128*2^r + 16*bill (b::B) := by
  refine ⟨_,pureInsert pureNine p,twiceInsert eight h,?_,?_⟩
  · rw [insertLen,List.length_cons,show petals.length = 8 by rfl];omega
  · rw [insertBill eight (apartRoot eight (pureNine _ List.mem_cons_self)),petalsCost]

theorem amplify (s : Nat) :
    ∃ L : List (Box (4*s)), Pure L ∧ Twice L ∧
      L.length = 7*s+2 ∧ bill L = (8*s+1)*2^(4*s) := by
  induction s with
  | zero =>
    refine ⟨[(),()],fun _ _ => True.intro,fun _ => .inr rfl,rfl,rfl⟩
  | succ s ih =>
    obtain ⟨L,p,h,w,e⟩ := ih
    cases L with
    | nil => simp at w
    | cons b B =>
      obtain ⟨M,q,g,l,f⟩ := growNine p h
      rw [Nat.mul_succ]
      exact ⟨M,q,g,by omega,by rw [f,e,Nat.pow_add];grind⟩

/-- No smaller rational leading coefficient works, even with an arbitrary
additive constant in the normalized cost. -/
theorem barrier (a c K : Nat) (hac : 7*a < 8*c) :
    ∃ d, ∃ L : List (Box d), Pure L ∧ Twice L ∧
      (a*L.length + K)*2^d < c*bill L := by
  let s := 2*a + K + 1
  obtain ⟨L,p,h,w,e⟩ := amplify s
  have t := Nat.mul_le_mul_right s hac
  have f : a*L.length + K < c*(8*s+1) := by
    rw [w];unfold s at *;grind
  refine ⟨_,L,p,h,?_⟩
  rw [e,←Nat.mul_assoc]
  exact Nat.mul_lt_mul_of_pos_right f (Nat.two_pow_pos _)

theorem sixteen :
    ∃ L : List (Box 8), Pure L ∧ Twice L ∧ L.length = 16 ∧
      bill L = 4352 ∧ L.length*2^8 < bill L := by
  obtain ⟨L,p,h,w,e⟩ := amplify 2
  exact ⟨L,p,h,w,e,by rw [w,e];decide⟩

end Ternary.Elm
