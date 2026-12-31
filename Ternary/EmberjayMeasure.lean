import Ternary.DawnfinchPrices

/-! An integer point test and its restriction to a box. -/
namespace Ternary.Emberjay
open Cycle Lift
set_option maxHeartbeats 6920000
set_option maxRecDepth 6926

open Rustywing Amberwing Dawnfinch
variable {d k : Nat}

/-- Signed measures on the ternary cube, summed without normalization. -/
def mass : {n : Nat} → (Point n → Int) → Int
  | 0,w => w ()
  | _+1,w => total fun i => mass fun x => w (i,x)

def act (w : Point d → Int) (b : Box d) : Int :=
  mass fun x => w x * (hit b x : Int)

theorem add (w v : Point d → Int) :
    mass (fun x => w x+v x) = mass w+mass v := by
  induction d with
  | zero => rfl
  | succ d ih =>
    simp only [mass,total,ih]
    omega

theorem scalar (c : Int) (w : Point d → Int) :
    mass (fun x => c*w x)=c*mass w := by
  induction d with
  | zero => rfl
  | succ d ih =>
    simp only [mass,total,ih,Int.mul_add]

theorem zero : mass (n := d) (fun _ => 0) = 0 := by
  induction d with
  | zero => rfl
  | succ d ih => simp only [mass,total,ih,Int.add_zero]

theorem split (w : Point (d+1) → Int) (s : Side) (b : Box d) :
    act w (s,b) = dot (fun i => act (fun x => w (i,x)) b) s := by
  have one (i : Hue) : mass (n:=d) (fun x => w (i,x)*(hit (d:=d+1) (s,b) (i,x) : Int)) =
      act (fun x => w (i,x)) b*(s.hit i : Int) := by
    rw [act,Int.mul_comm _ (s.hit i : Int),←scalar]
    apply congrArg mass
    funext x
    simp only [hit,Int.natCast_mul]
    grind
  unfold act
  rw [mass]
  change total (fun i => mass (n:=d) (fun x => w (i,x)*(hit (d:=d+1) (s,b) (i,x) : Int))) = _
  simp only [one,total,dot,act]

end Ternary.Emberjay
