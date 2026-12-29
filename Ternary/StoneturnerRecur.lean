import Ternary.StoneturnerProducts

/-! Recurrences for the three window totals. -/
namespace Ternary.Stoneturner
open Lower Chart
set_option maxHeartbeats 3860000
set_option maxRecDepth 4096

open scoped Classical
open Active Active.Refine SupportCode Beacon CometInd Riverchat Scaup
open Active.Refine.Foot.Offset.Carrier
variable {d : Nat} {x y : Window d} {a b c : Box d} {L : List (Box d)}
theorem fourfold (f : Window (d+1) → Nat) (g : Window d → Nat) (α : Cut → Nat)
    (e : ∀ u x, f (u,x)=α u*g x) :
    census 1 1 f=quad α*census 1 1 g := by
  rw [census]
  simp only [e,Nat.one_mul,←Nat.add_mul,quad,census_mul]

theorem coupled (f : Window (d+1) → Nat) (g h : Window d → Nat) (α β : Cut → Nat)
    (e : ∀ u x, f (u,x)=α u*g x+β u*h x) :
    census 1 1 f=quad α*census 1 1 g+quad β*census 1 1 h := by
  have v : f=fun x => α x.1*g x.2+β x.1*h x.2 := funext (fun x => e _ _)
  rw [v,census_add]
  congr 1
  · exact fourfold _ g α (fun _ _ => rfl)
  exact fourfold _ h β (fun _ _ => rfl)

def N2 (b c : Box d) := census 1 1 (fun x => matched x b c)

theorem recurrent (s t : Side) (b c : Box d) :
    headcount (d:=d+1) (s,b) (t,c)=quad (first s t)*headcount b c ∧
    joined (d:=d+1) (s,b) (t,c)=quad (both s t)*joined b c ∧
    N2 (d:=d+1) (s,b) (t,c)=quad (both s t)*N2 b c+quad (big s t)*joined b c := by
  exact ⟨fourfold _ _ _ (fun u x => (line s t u b c x).1),
    fourfold _ _ _ (fun u x => (line s t u b c x).2.1),
    coupled _ _ _ _ _ (fun u x => (line s t u b c x).2.2)⟩

end Ternary.Stoneturner
