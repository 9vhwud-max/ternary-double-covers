import Ternary.RockjumperLift

/-! The projected pair parity passes by the same probes. -/
namespace Ternary.Rockjumper
open Lower Chart
set_option maxHeartbeats 2640000
set_option maxRecDepth 4096

open Wall Elm CometCore Fulmar Greylag Bulbul DawnMix
open scoped Classical
variable {d : Nat} {A M : List (Box (d+1))} {B P : List (Box (d+2))}
variable {T : Cut → Prop} {y : Cut} {w : Window d}
open Dovekie
open Shoveler
variable {r : Nat} {u : Cut} {C Q : List (Box (d+3))}
def field (B : List (Box (d+2))) (y : Cut) (w : Window d) :=
  carry (turn B) (y,w)

theorem field_add (b : Box (d+2)) (B : List (Box (d+2))) (y : Cut) (w : Window d) :
    field (b::B) y w % 2 =
    (isPair b.2.1 * mark (d:=d+1) (y,w) (Shoveler.tail b) + field B y w)%2 := by
  unfold field carry
  change total (swap b::turn B) _%2=_
  rw [total_cons]
  change (isPair b.2.1 * vol (d:=d+1) (y,w) (Shoveler.tail b)+_)%2=_
  have r (n m k : Nat) : (n*m+k)%2=(n*(m%2)+k)%2 := by
    rw [Nat.add_mod,Nat.mul_mod,Nat.add_mod (n*(m%2)),Nat.mul_mod n (m%2),Nat.mod_mod]
  exact r _ _ _

theorem field_tip (t : Tip u Pair C B) (y : Cut) (w : Window d) :
    field C y (sn w u)%2=field B y w%2 := by
  induction t with
  | nil => rfl
  | @cons X Y b a g h ih =>
    rw [field_add]
    change (isPair b.2.1 *
      mark (sn (show Window (d+1) from (y,w)) u) (sn (Shoveler.tail b) a)
      + field X y (sn w u))%2=_
    rw [sn_mark]
    split
    · next q => rw [q,Nat.mul_one,field_add,Nat.add_mod,Nat.add_mod _ (field Y y w) 2,ih]
    · next q =>
      have s : shows u a=0 := by unfold shows at q ⊢;omega
      rw [s,Nat.mul_zero,Nat.mul_zero,Nat.zero_add,ih]

end Ternary.Rockjumper
