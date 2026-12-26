import Ternary.GannetCoherent

/-! A family with many exceptional faces. -/
namespace Ternary.Gannet
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint
variable {d : Nat} {r : Point d} {m : Word Bool d} {b c : Box d}

variable {a : Item d} {L : List (Item d)} {i : Fin d}


def dom (s t : Side) : Box 2 := (s,t,())

/-- A four-domino partition with its centre isolated. -/
def wheel : List (Box 2) :=
  [dom (.one 0) (.one 0),dom (.omitOne 2) (.one 1),dom (.one 1) (.omitOne 1),
   dom (.omitOne 1) (.one 2),dom (.one 2) (.omitOne 2)]

def start (r : Point d) : Point (d+1) := (0,r)
def prefixSide (s : Side) (b : Box d) : Box (d+1) := (s,b)

def origin : (n : Nat) → Point (n+2)
  | 0 => (0,0,())
  | n+1 => start (origin n)

def layer (s : Side) (B : List (Box d)) : List (Box (d+1)) :=
  B.map (prefixSide s)

def wheels : (n : Nat) → List (Box (n+2))
  | 0 => wheel
  | n+1 => layer (.omitOne 2) (wheels n) ++ layer (.one 2) (wheels n)

theorem layer_tally (B : List (Box d)) (s : Side) (x : Point (d+1)) :
    tally (layer s B) x = s.hit x.1 * tally B x.2 := by
  induction B with
  | nil => simp [layer,tally]
  | cons b B ih =>
    simp only [layer,tally,List.map_cons,List.sum_cons,hit,Nat.mul_add] at *
    rw [ih]; rfl

theorem wheels_tally (n : Nat) (x : Point (n+2)) : tally (wheels n) x = 1 := by
  induction n with
  | zero =>
    rcases x with ⟨u,v,⟨⟩⟩
    exact (by decide : ∀ u v : Fin 3, tally wheel (u,v,())=1) u v
  | succ n ih =>
    have app (A B : List (Box (n+2+1))) : tally (A++B) x = tally A x + tally B x :=
      by simp [tally]
    rw [wheels,app,layer_tally,layer_tally,ih,Nat.mul_one,Nat.mul_one]
    exact (by decide : ∀ y : Fin 3, (Side.omitOne 2).hit y + (Side.one 2).hit y=1) x.1

theorem wheels_len (n : Nat) : (wheels n).length=5*2^n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [wheels,layer,ih,Nat.pow_succ]; omega

end Ternary.Gannet
