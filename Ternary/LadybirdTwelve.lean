import Ternary.GoldwingJoint

/-! A twelve-position growth factor for four indexed profiles. -/
namespace Ternary.Ladybird
open Cycle Lift
set_option maxHeartbeats 6700000
set_option maxRecDepth 6706

open Rustywing Amberwing Greenbrow Nightbird Emutail Rosetail Sandwing Windhover Dryad Cloudwing Blossomwing Dodo
open Stonebird Goldwing

def a (d : Nat) := (d+1)/3
def b (d : Nat) := d-2*a d
def c (d : Nat) := d-2*b d
def h (d : Nat) := d/2
def j (d : Nat) := d-h d
def e (d : Nat) := d-a d-h d
def f (d : Nat) := d-a d-j d

def target (d : Nat) := 4*2^d*3^(d/12)

def Good (d i j k : Nat) := i+j+k=d ∧ Rich i j k ∧ target d ≤ 5*ways d i j k

def Quad (d : Nat) :=
  Good d (a d) (a d) (b d) ∧
  Good d (b d) (b d) (c d) ∧
  Good d (a d) (h d) (e d) ∧
  Good d (a d) (j d) (f d)

instance (d : Nat) : Decidable (Quad d) := by
  unfold Quad Good Rich
  infer_instance

theorem first_twelve : ∀ d : Fin 18, 6 ≤ d.val → Quad d.val := by decide +kernel

theorem factor12 (d : Nat) : target (d+12) = 12288*target d := by
  unfold target
  rw [show (d+12)/12=d/12+1 by omega, Nat.pow_add 2 d 12, Nat.pow_succ 3]
  have e : 2^12=(4096:Nat) := by decide
  rw [e]
  grind

theorem enlarge {d i j k r s t : Nat} (u : Good d i j k)
    (v : r+s+t=12) (w : 12288 ≤ ways 12 r s t) :
    Good (d+12) (i+r) (j+s) (k+t) := by
  obtain ⟨p,q,m⟩ := u
  refine ⟨by omega,?_,?_⟩
  · unfold Rich at *
    omega
  have n := concat p 12 r s t
  have z := Nat.mul_le_mul m w
  rw [factor12,Nat.mul_comm 12288]
  rw [Nat.mul_assoc] at z
  exact Nat.le_trans z (Nat.mul_le_mul_left 5 n)

theorem even_step {d i j k : Nat} (u : Good d i j k) :
    Good (d+12) (i+4) (j+4) (k+4) :=
  enlarge u (by decide) (by decide +kernel)

theorem split_step {d i j k : Nat} (u : Good d i j k) :
    Good (d+12) (i+4) (j+6) (k+2) :=
  enlarge u (by decide) (by decide +kernel)

end Ternary.Ladybird
