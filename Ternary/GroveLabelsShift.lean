import Ternary.GroveSpineRest

/-! A single common increment for every slice of the family. -/
namespace Ternary.GroveLabels
open Cycle Lift
set_option maxHeartbeats 9430000
set_option maxRecDepth 9436

open Greyshrike (glue glue_hit)
open ForkBoard (Floor tensor prod)
open ForkCells (rect)
variable {α β γ δ : Type} {m n k r : Nat} {R P Q S : Floor}
open GroveSeed (Slice after)
open GroveRoot (left right tagL tagR)
variable {s : R.Key → Nat} {f : P.Key → Nat} {g : Q.Key → Nat}
def Shift (s : R.Key → Nat) (f : P.Key → Nat) (e : Slice R P) :=
  ∀ i j, f (e.key i)+s j=f (e.key j)+s i

def add (P Q : Floor) (f : P.Key → Nat) (g : Q.Key → Nat) :
    (tensor P Q).Key → Nat := fun z => f z.1+g z.2

theorem tagLeft {e : Slice R Q} (u : Shift s g e) (a : P.Key) (f : P.Key → Nat) :
    Shift s (add P Q f g) (tagL P a e) := by
  intro i j
  change f a+g (e.key i)+s j=f a+g (e.key j)+s i
  rw [Nat.add_assoc,Nat.add_assoc,u]

theorem tagRight {e : Slice R P} (u : Shift s f e) (b : Q.Key) (g : Q.Key → Nat) :
    Shift s (add P Q f g) (tagR Q e b) := by
  intro i j
  change f (e.key i)+g b+s j=f (e.key j)+g b+s i
  have := u i j
  omega

theorem fresh (s : R.Key → Nat) (g : Q.Key → Nat) (b : Q.Key) :
    Shift s (add R Q s g) (right R Q b) := by
  intro i j
  change s i+g b+s j=s j+g b+s i
  omega

end Ternary.GroveLabels
