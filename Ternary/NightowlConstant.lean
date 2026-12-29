import Ternary.NightowlParts

/-! Passing the parity exclusion and mask budgets through a constant position. -/
namespace Ternary.Nightowl
open Lower Chart
set_option maxHeartbeats 4760000
set_option maxRecDepth 4766

open scoped Classical
open Chart.Step CometInd Coucal Ploverling
variable {d k : Nat} {a b c : Box d} {A B C L M : List (Box d)}
variable {s t u : Side} {v : Fin 3} {G : List (Box (d+1))}
open Duskywing

def lift (s : Side) (A : List (Box d)) : List (Box (d+1)) := A.map (fun b => (s,b))

theorem lift_length (s : Side) (A : List (Box d)) : (lift s A).length=A.length := by
  induction A with
  | nil => rfl
  | cons b A ih =>
    exact congrArg Nat.succ ih

theorem nonempty_side (s : Side) : ∃ v, s.hit v=1 := by
  cases s <;> rename_i i <;> revert i <;> decide +kernel

theorem side_bit (s : Side) (v : Fin 3) : s.hit v=0 ∨ s.hit v=1 := by
  cases s <;> rename_i i <;> revert i v <;> decide +kernel

theorem pin (b : Box d) : ∃ p, hit b p=1 := by
  induction d with
  | zero => exact ⟨(),rfl⟩
  | succ d ih =>
    obtain ⟨s,b⟩ := b
    obtain ⟨i,f⟩ := nonempty_side s
    obtain ⟨p,g⟩ := ih b
    exact ⟨(i,p),by change s.hit i*hit b p=1;rw [f,g]⟩

theorem pin_mass (s : Side) (A : List (Box d)) (v : Fin 3) (p : Point d) :
    tally (lift s A) (v,p)=s.hit v*tally A p := Redbird.lift_tally s A v p

theorem Solid.strip (e : Solid (lift s A)) : Solid A := by
  intro a b B u N f
  have t : (lift s A).Perm ((s,a)::(s,b)::lift s B) := u.map (fun x => (s,x))
  have r := e _ _ _ t (lift s N) (by
    rintro ⟨v,p⟩
    rw [pin_mass]
    change (s.hit v*hit a p+s.hit v*hit b p)%2=s.hit v*tally N p
    rcases side_bit s v with y|y <;> simp [y,f])
  rw [lift_length] at r
  exact r

theorem pay_lift (s : Side) (h : Pay A k) : Pay (lift s A) k := by
  obtain ⟨N,q,f⟩ := h
  refine ⟨lift s N,by rw [lift_length];exact q,?_⟩
  rintro ⟨i,p⟩
  rw [pin_mass,pin_mass,←f,Nat.mul_left_comm]

theorem twice_strip (h : CometCore.Twice (lift s A)) : CometCore.Twice A := by
  intro p
  obtain ⟨i,u⟩ := nonempty_side s
  have r := h (i,p)
  rwa [pin_mass,u,Nat.one_mul] at r

end Ternary.Nightowl
