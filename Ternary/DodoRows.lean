import Ternary.BlossomwingThreshold

/-! Binary frequencies and complementary pairs of counts. -/
namespace Ternary.Dodo
open Cycle Lift
set_option maxHeartbeats 6670000
set_option maxRecDepth 6676

open Rustywing Amberwing Greenbrow Nightbird Emutail Rosetail Sandwing Windhover Dryad Cloudwing Blossomwing
variable {d : Nat} {L : List Tile}

abbrev Row := Hue → Nat

def line (d : Nat) (L : List Tile) (r : Nat) : Row :=
  fun i => freq d L i r

def Binary (A : Row) := A 0 ≤ 1 ∧ A 1 ≤ 1 ∧ A 2 ≤ 1

def Opposed (A B : Row) :=
  A 0 + B 1 ≤ 1 ∧ A 0 + B 2 ≤ 1 ∧ A 1 + B 0 ≤ 1 ∧
  A 1 + B 2 ≤ 1 ∧ A 2 + B 0 ≤ 1 ∧ A 2 + B 1 ≤ 1

theorem opposite (v : LowCorners d L) {r s : Nat} (e : r+s=d) :
    Opposed (line d L r) (line d L s) := by
  have p := (end_frequencies v).1
  have a := profile_le v (i:=r) (j:=s) (k:=0) (by omega)
  have b := profile_le v (i:=r) (j:=0) (k:=s) (by omega)
  have c := profile_le v (i:=s) (j:=r) (k:=0) (by omega)
  have f := profile_le v (i:=0) (j:=r) (k:=s) (by omega)
  have g := profile_le v (i:=s) (j:=0) (k:=r) (by omega)
  have h := profile_le v (i:=0) (j:=s) (k:=r) (by omega)
  simp only [value,p,Opposed,line] at a b c f g h ⊢
  omega

theorem binary (v : LowCorners d L) {r : Nat} (m : r≤d) : Binary (line d L r) := by
  have k := opposite v (r:=r) (s:=d-r) (by omega)
  unfold Opposed at k
  unfold Binary
  omega

theorem no_repeat (A : Row) (p : Opposed A A) : tri A < 2 := by
  unfold Opposed at p
  unfold tri
  omega

end Ternary.Dodo
