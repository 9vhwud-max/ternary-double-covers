import Ternary.SpoonbillCommon

/-! Local comparison at non-base letters. -/
namespace Ternary.Spoonbill
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open scoped Classical
open Peafowl Razorbill
variable {α : Type} {S : Tile α → Prop} {D : Base α} {T : α → α → Bool} {J K : Mask α}
variable {a b c d e i j k l : α} {u v w : Tile α}

/-- The complementary bit where x is non-base. Its value on base letters is immaterial. -/
def target (x : Tile α) : Mask α := fun i => !(x i).getD false

def Ink (x : Tile α) (i : α) := x i ≠ none

variable {x : Tile α}

theorem inked (y : Meets (tileAt D T J) x) (i : α) (p : J i = true) :
    Ink x i := fun e => y i (((tile_none D T J i).mpr p).trans e.symm)

theorem agree {t : Bool} (h : Meets v x) (p : v i = some t) (r : Ink x i) : target x i = t := by
  have m := h i
  cases e : x i with
  | none => exact False.elim (r e)
  | some b => cases t <;> cases b <;> simp [target,p,e] at m ⊢

theorem Good.of_hit (h : Tournament T) (s : Safe T (Ink x))
    (r : keep D T J = true) (m : Meets (tileAt D T J) x) : Good D T J :=
  ⟨h,r,s.restrict (inked m)⟩

theorem local_eq {p t : Bool} (h : Tournament T)
    (f : Kind T J p) (g : Kind T K t)
    (u : Meets (tileAt D T J) x) (v : Meets (tileAt D T K) x) (i : α) :
    Bool.xor (Bool.xor (J i && target x i) (K i && target x i))
      (Bool.xor (K i && flow D T J i) (J i && flow D T K i)) =
        (Bool.xor p t && (J i && K i)) := by
  cases a : J i <;> cases b : K i
  · simp
  · have e := agree u (show tileAt D T J i = some (flow D T J i) by
      simp [tileAt,a]) (inked v _ b)
    simp [e]
  · have e := agree v (show tileAt D T K i = some (flow D T K i) by
      simp [tileAt,b]) (inked u _ a)
    simp [e]
  · rw [f.inside h D a,g.inside h D b]
    simp

end Ternary.Spoonbill
