import Ternary.BulbulPacking

/-! Strictness for double covers and a sharp non-nested example. -/
namespace Ternary.Bulbul
open Lower Chart
set_option maxHeartbeats 2600000
set_option maxRecDepth 4096

open Wall Elm CometCore Fulmar Greylag
open DawnMix
variable {d : Nat} {L M : List (Box d)} {B P : List (Box (d+1))}
variable {w : Window d}
variable {R D : List (Box d)} {U V : List (Box (d+1))} {a k : Nat}

theorem strict (h : Mixed L M) (c : Clean L) :
    2^d+live L ≤ L.length+M.length := by
  have g := live_price (even (mixed_even h)) c (mixed_back h) (by decide)
  have r := small L 0
  simp only [List.length_nil,List.length_append] at g
  omega

theorem exact_double (h : Double L) (c : Clean L) : 2^d < L.length := by
  have t : Mixed L [] := fun x => by rw [h x]; rfl
  have q := strict t c
  have z : 0<2^d := Nat.pow_pos (by decide)
  simp only [List.length_nil,live] at q
  split at q <;> omega

def cross : List (Box 2) :=
  [(.one 0,.omitOne 0,()),(.omitOne 0,.one 0,())]
def filler : List (Box 2) :=
  [(.one 0,.one 0,()),(.omitOne 0,.omitOne 0,())]

theorem small_clean (L : List (Box 1)) : Clean L :=
  ⟨⟨0,fun _ _ _ _ _ => trivial⟩,fun _ => trivial⟩

theorem cross_clean : Clean (cross++cross) := by
  refine ⟨⟨0,?_⟩,fun u => small_clean _⟩
  intro b hb v e n
  have one : b∈cross := (List.mem_append.mp hb).elim id id
  unfold cross at one
  rcases List.mem_cons.mp one with eq|eq
  · subst b; contradiction
  · have y := List.mem_singleton.mp eq
    subst b
    exact (n (Side.omitOne.inj e).symm).elim

theorem cross_mixed : Mixed (cross++cross) filler := by
  rintro ⟨a,b,⟨⟩⟩
  revert a b
  decide

theorem cross_pack : Supports cross (cross++cross) ∧ (∀ w, hits cross w≤1) := by
  refine ⟨fun w g => by rw [hits_join]; omega,?_⟩
  rintro ⟨a,b,⟨⟩⟩
  cases a <;> cases b
  · decide
  · rename_i v; revert v; decide
  · rename_i v; revert v; decide
  · rename_i v u; revert v u; decide

theorem cross_sharp : 2^2+cross.length=(cross++cross).length+filler.length ∧
    2^2+cross.length≤(cross++cross).length+filler.length :=
  ⟨rfl,packing cross_mixed cross_clean cross_pack.1 cross_pack.2⟩

end Ternary.Bulbul
