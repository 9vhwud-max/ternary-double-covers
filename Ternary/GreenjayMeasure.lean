import Ternary.GreenjayProduct

/-! Product measures on native ternary boxes. -/
namespace Ternary.Greenjay
open Cycle Lift
set_option maxHeartbeats 7170000
set_option maxRecDepth 7176

open Rustywing (Hue)
open Amberwing (tag)
open Dawnfinch (sign dot total)
open Waterjay (coord)
open Marshjay Larkjay
variable {d k : Nat}

open Emberjay

abbrev Weights (n : Nat) := Fin n → Hue → Int

def tensor (z : Weights d) (x : Point d) :=
  mulAll (fun i => z i (coord x i))

def values (z : Weights d) (b : Box d) : Fin d → Int :=
  fun i => dot (z i) (coord b i)

theorem factor_mass (z : Weights d) :
    mass (tensor z)=mulAll (fun i => total (z i)) := by
  induction d with
  | zero => rfl
  | succ d ih =>
    have s (a : Hue) :
        (fun x => tensor z (a,x))=fun x => z 0 a*tensor (cut z) x := rfl
    rw [mass,mulAll]
    simp only [s,scalar,ih,total,Int.add_mul]
    rfl

theorem factor_act (z : Weights d) (b : Box d) :
    act (tensor z) b=mulAll (values z b) := by
  induction d with
  | zero => simp [act,mass,tensor,mulAll,hit]
  | succ d ih =>
    obtain ⟨s,b⟩ := b
    have m (a : Hue) : act (fun x => tensor z (a,x)) b = z 0 a * act (tensor (cut z)) b := by
      unfold act
      rw [←scalar]
      apply congrArg mass
      funext x
      change (z 0 a * tensor (cut z) x) * _=_
      rw [Int.mul_assoc]
    have l : values z (s,b) 0=dot (z 0) s := rfl
    have r : cut (values z (s,b))=values (cut z) b := rfl
    rw [Emberjay.split,mulAll,l,r]
    simp only [dot,m,ih]
    grind

theorem balanced_sum (L : List (Box d)) (h : ∀ x, tally L x=k)
    (z : Weights d) (i : Fin d) (p : total (z i)=0) :
    (L.map (fun b => mulAll (values z b))).sum=0 := by
  have s := Emberjay.constant (tensor z) h
  rw [factor_mass,has_zero _ i p,Int.mul_zero] at s
  simpa only [show act (tensor z)=(fun b => mulAll (values z b)) from
    funext (factor_act z)] using s

end Ternary.Greenjay
