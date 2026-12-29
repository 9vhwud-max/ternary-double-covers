import Ternary.SaltatorDepth

/-! Exact endpoint and matched-trace counts on a physical edge. -/
namespace Ternary.Saltator
open Lower Chart
set_option maxHeartbeats 3870000
set_option maxRecDepth 4096

open scoped Classical
open Active Active.Refine SupportCode Beacon CometInd Riverchat Scaup Stoneturner
open Active.Refine.Foot.Offset.Carrier
variable {d : Nat} {x y : Window d} {a b c : Box d} {L : List (Box d)}
theorem first_bill (p : live b c) : 2^depth b c*headcount b c=2^d := by
  induction d with
  | zero =>
    change 2^0*(1*1)=2^0
    rfl
  | succ d ih =>
    obtain ⟨s,b⟩ := b
    obtain ⟨t,c⟩ := c
    obtain ⟨u,v⟩ := meet_head p
    have r := ((column s t).2.2.1 u).2.1
    rw [depth,(recurrent s t b c).1,Nat.pow_add,Nat.pow_succ]
    calc
      _ = (2^depth b c * headcount b c) * (2^drop s t * quad (first s t)) := by ac_rfl
      _ = _ := by rw [ih v,r]

theorem same_bill (p : live b c) : 2*N2 b c=common b c*joined b c := by
  induction d with
  | zero => rfl
  | succ d ih =>
    obtain ⟨s,b⟩ := b
    obtain ⟨t,c⟩ := c
    obtain ⟨u,v⟩ := meet_head p
    obtain ⟨_,r,w⟩ := recurrent s t b c
    obtain ⟨z,_,e,m⟩ := column s t
    have l := ih v
    rw [common,w,r,z]
    rcases m with m|m
    · rw [m];grind
    rw [m,(e u).2.2 m]
    grind

end Ternary.Saltator
