import Ternary.BramblingCredit

/-! Equality table for a five-axis section with no low ordinary ranks. -/
namespace Ternary.Brambling
open Lower Chart
set_option maxHeartbeats 2520000
set_option maxRecDepth 4096

open Joint hiding row
open DawnMix Hillstar
variable {A U : List (Box 5)}

theorem tiny (a b t r : Nat)
    (p : 7*(4*a)+23*(5+2*b)≤215)
    (k : 5*t+3*b≤6*a) (j : 14*a+15*b+24*r=168+17*t) :
    a=0 ∧ b=0 ∧ t=0 := by
  have h : a=0 ∨ a=1 ∨ a=2 ∨ a=3 := by omega
  rcases h with rfl|rfl|rfl|rfl
  · omega
  · have : t=0 ∨ t=1 := by omega
    rcases this with rfl|rfl <;> omega
  · have : t=0 ∨ t=1 ∨ t=2 := by omega
    rcases this with rfl|rfl|rfl <;> omega
  · have : b=0 := by omega
    omega

theorem lock_arith (a b v w r : Nat)
    (q : 39*a+24*b+59*v+46*w=995)
    (z : 2*a+4*b+v+2*w+8*r=121)
    (t : 5≤v) (m : 20≤a+2*v+w)
    (p : 195≤8*a+6*b+9*v+9*w) :
    a=0 ∧ b=10 ∧ v=5 ∧ w=10 := by
  have h : 7*a+23*v+10*w≤215 := by omega
  have g : a+4*(10*a+7*b+15*v+12*w+2*r)=1116 := by omega
  have ax : ∃ i, a=4*i := by
    exact ⟨279-(10*a+7*b+15*v+12*w+2*r),by omega⟩
  have vx : ∃ i, v=5+2*i := by
    exact ⟨58-(a+2*b+w+4*r),by omega⟩
  obtain ⟨i,rfl⟩ := ax
  obtain ⟨j,rfl⟩ := vx
  have u := tiny i j (4*i+2*(5+2*j)+w-20) r (by omega) (by omega) (by omega)
  omega

theorem lock (h : Mixed A U) (s : C A 0+C A 1+C A 2=0)
    (m : C U 0=1) (r : C U 3=0)
    (eq : 125*C A 0+162*C A 1+178*C A 2+156*C A 3+96*C A 4+
      (250*C U 0+236*C U 1+184*C U 2+96*C U 3)=4230) :
    C A 3=0 ∧ C A 4=10 ∧ C U 1=5 ∧ C U 2=10 := by
  have v := Kokako.mass5 h
  have t := tri5 h
  have a := Kokako.first h
  have b := price5 h
  apply lock_arith (r:=C A 5+C U 4+2*C U 5) <;> omega

end Ternary.Brambling
