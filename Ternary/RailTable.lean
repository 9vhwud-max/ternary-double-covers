import Ternary.RailArm

/-! Sum the joint parity demands over a grid of 27 cells. -/
namespace Ternary.Rail
open Lower Chart
set_option maxHeartbeats 1300000
set_option maxRecDepth 4096

open Joint hiding row
open Sora Godwit

variable {d : Nat} {L : List (Box d)} {F G : Box d → Nat} {i j k l : Fin d}
variable {v w u : Z} {b : Box d}

abbrev Table := Z → Z → Z → Nat

def mass (a : Table) := sum3 (fun v => sum3 (fun w => sum3 (a v w)))

theorem mono {a b : Table} (e : ∀ v w u, a v w u≤b v w u) : mass a≤mass b :=
  sum_mono _ _ (fun v => sum_mono _ _ (fun w => sum_mono _ _ (e v w)))

theorem plus (a b : Table) : mass (fun v w u => a v w u+b v w u) = mass a+mass b := by
  have f (a b : Z → Nat) : sum3 (fun x => a x+b x)=sum3 a+sum3 b := by
    simp only [sum3]; omega
  unfold mass
  simp only [f]

theorem times (r : Nat) (a : Table) : mass (fun v w u => r*a v w u) = r*mass a := by
  have f (p : Z → Nat) : sum3 (fun x => r*p x)=r*sum3 p := by
    simp only [sum3,Nat.mul_add]
  unfold mass
  simp only [f]

def spent (L : List (Box d)) (i j k l : Fin d) : Table :=
  fun v w u => cells L (arm i j k l) i j k v w u / 3

def pay (L : List (Box d)) (i j k l : Fin d) : Table :=
  fun v w u => spent L i j k l v w u + cells L (late i j k l) i j k v w u % 2

theorem split_pay (L : List (Box d)) (i j k l : Fin d) :
    mass (pay L i j k l) = mass (spent L i j k l)+ink L (late i j k l) i j k := by
  unfold pay; rw [plus]; rfl

theorem Early.pay_line (H : Early L) (a : Four i j k l) (v w u : Z)
    (p : cells L (planar i j k) i j k v w u=0) :
    cells L (strand i j k l) i j k v w u % 2 ≤ pay L i j k l v w u := by
  have q : strand i j k l=fun b => arm i j k l b+late i j k l b := by
    funext b; unfold arm late; split <;> simp
  rw [q,cell_add]
  have := H.minimum a v w u p
  unfold pay spent
  omega

structure Grid (i j k l r s : Fin d) : Prop where
  front : Four i j k l
  middle : Four i j k r
  back : Four i j k s
  all : ∀ b : Box d, pairs b=width i j k b+wide b l+wide b r+wide b s

variable {r s : Fin d}

theorem Grid.split (d₀ : Grid i j k l r s) :
    residual i j k=fun b => strand i j k l b+strand i j k r b+strand i j k s b := by
  funext b
  have := d₀.all b
  unfold strand residual
  split <;> simp_all only [Nat.one_mul,Nat.zero_mul,Nat.add_zero] <;> omega

theorem Early.collect (H : Early L) (h : Double L) (D : Grid i j k l r s) :
    54 ≤ tray L (planar i j k) i j k+
    2*(mass (pay L i j k l)+mass (pay L i j k r)+mass (pay L i j k s)) := by
  let V := cells L (planar i j k) i j k
  let A := pay L i j k l
  let B := pay L i j k r
  let C := pay L i j k s
  have y (v w u : Z) :
      2 ≤ V v w u + 2*(A v w u+B v w u+C v w u) := by
    have z := triple_mod h D.front.three v w u
    by_cases x : V v w u=0
    · rw [D.split,cell_add,cell_add] at z
      have := H.pay_line D.front v w u x
      have := H.pay_line D.middle v w u x
      have := H.pay_line D.back v w u x
      unfold V at x
      unfold V A B C; omega
    have := plane_even h D.front.three v w u
    unfold V at x ⊢; omega
  have m := mono y
  rw [plus,times,plus,plus] at m
  exact m

end Ternary.Rail
