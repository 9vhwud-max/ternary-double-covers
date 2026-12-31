import Ternary.MaskCostDirect

/-! An irreversible saturation property survives summation. -/
namespace Ternary.MaskAim
open Cycle Lift
set_option maxHeartbeats 8800000
set_option maxRecDepth 8806

open Marshjay
open Larkjay (put same)
variable {d : Nat}
open MaskGate (Rule Sub bot top compare)
open MaskFace (Watch)
def Mild (f : Bits d → Nat) :=
  ∀ i, ∃ c : Nat, c≤2 ∧ ∀ x : Bits d, x i=false → f (put x i true)=c*f x

def Steady (f : Bits d → Nat) :=
  ∀ x y i, x i=false → y i=false → Sub x y →
    f (put x i true)≤2*f x ∧
    (f (put x i true)=2*f x → f (put y i true)=2*f y)

theorem zero : Steady (d:=d) (fun _ => 0) := by
  intro x y i a b u
  exact ⟨Nat.le_refl 0,fun _ => rfl⟩

theorem plus {f g : Bits d → Nat} (p : Steady f) (q : Steady g) :
    Steady (fun x => f x+g x) := by
  intro x y i a b u
  obtain ⟨c,v⟩ := p x y i a b u
  obtain ⟨e,w⟩ := q x y i a b u
  dsimp only
  constructor
  · omega
  intro z
  rw [v (by omega),w (by omega),Nat.mul_add]

end Ternary.MaskAim
