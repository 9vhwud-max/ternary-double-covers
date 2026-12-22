import Ternary.FlareNorm
/-! The joint directional price, with residuals formed before taking
the support. The chosen ordering of the prefix can change at a window. -/
namespace Ternary.Flare
open Lower Chart DawnMix EmberPattern SupportCode
set_option maxHeartbeats 2000000
variable {d : Nat}
abbrev Axis (d : Nat) := Box (d+3) → Side

def sideCost (u v w : Axis d) (b : Box (d+3)) (n : Nat) :=
  load (u b) (v b) (w b) n

def per (u v w : Axis d) (b : Box (d+3)) :=
  size (u b) * size (v b) * size (w b)

def flags (u v : Axis d) (b : Box (d+3)) := flag (u b) + flag (v b)
def raw (u v w : Axis d) (b : Box (d+3)) :=
  per u v w b * (4 + flags u v b * pairs (tail b))
def mask (u v w : Axis d) (b : Box (d+3)) :=
  per u v w b * (2 * flags u v b)

def taxes (u v w : Axis d) (S M : List (Box (d+3))) :=
  total S (raw u v w) + total M (mask u v w)

def residue (u v w : Axis d) (S M : List (Box (d+3))) (x : Window d) : Array3 :=
  fun i j k => arr S u v w (tailVol x) i j k + 2*arr M u v w (tailVol x) i j k

def due (u v w : Axis d) (S M : List (Box (d+3))) (x : Window d) :=
  total S (fun b => sideCost u v w b (tailVol x b)) +
  total M (fun b => sideCost u v w b (2*tailVol x b))

theorem normSum (u v w : Axis d) (S M : List (Box (d+3))) (x : Window d) :
    norm (residue u v w S M x) ≤ due u v w S M x := by
  induction S with
  | cons b S ih =>
    have h : residue u v w (b::S) M x = fun i j k =>
        block (u b) (v b) (w b) (tailVol x b) i j k + residue u v w S M x i j k := by
      funext i j k;simp only [residue,block,arr,total_cons,Nat.add_assoc]
    rw [h]
    apply Nat.le_trans (sub _ _)
    rw [normBlock]
    simp only [due,sideCost,total_cons] at ih ⊢;omega
  | nil =>
    induction M with
    | nil => exact Nat.le_refl 0
    | cons b M ih =>
      have h : residue u v w [] (b::M) x = fun i j k =>
          block (u b) (v b) (w b) (2*tailVol x b) i j k + residue u v w [] M x i j k := by
        funext i j k;simp only [residue,block,arr,total_cons,total_nil,Nat.zero_add,Nat.mul_add]
        rw [Nat.mul_left_comm 2]
      rw [h]
      apply Nat.le_trans (sub _ _)
      rw [normBlock]
      simp only [due,sideCost,total_cons] at ih ⊢;omega

theorem pointCost (u v w : Axis d) (b : Box (d+3)) :
    2*census 1 1 (fun x => sideCost u v w b (tailVol x b)) = raw u v w b * 2^d := by
  have e : flags u v b ≤ 2 := by
    have := sizes (u b);have := sizes (v b);unfold flags flag;omega
  have c : flags u v b + (2 - flags u v b) = 2 := by omega
  have o : census 1 1 (fun x => vol x (tail b) % 2) = 2^d := odd_count (tail b)
  have z (x : Window d) : sideCost u v w b (tailVol x b) = per u v w b *
      (flags u v b * fuel (vol x (tail b)) + (2-flags u v b) * (vol x (tail b) % 2)) := rfl
  simp only [z,census_mul,census_add,o,raw]
  have t := fuelOne (tail b)
  have := congrArg (fun y => per u v w b * (2*y*2^d)) c
  grind

theorem maskCost (u v w : Axis d) (b : Box (d+3)) :
    2*census 1 1 (fun x => sideCost u v w b (2*tailVol x b)) = mask u v w b * 2^d := by
  have z (x : Window d) : sideCost u v w b (2*tailVol x b) = per u v w b *
      (flags u v b * fuel (2*vol x (tail b))) := by
    simp [sideCost,load,tailVol,per,flags]
  simp only [z,census_mul,fuelTwo,mask];grind

theorem totalCost (u v w : Axis d) (S M : List (Box (d+3))) :
    2*census 1 1 (due u v w S M) = taxes u v w S M * 2^d := by
  have a : 2*census 1 1 (fun x => total S (fun b => sideCost u v w b (tailVol x b))) =
      total S (raw u v w)*2^d := by
    induction S with
    | nil => simp [census_const]
    | cons b S ih =>
      rw [show (fun x => total (b::S) (fun b => sideCost u v w b (tailVol x b))) =
        fun x => sideCost u v w b (tailVol x b) + total S (fun b => sideCost u v w b (tailVol x b))
        by funext x;rw [total_cons],census_add,Nat.mul_add,pointCost,ih,total_cons,Nat.add_mul]
  have c : 2*census 1 1 (fun x => total M (fun b => sideCost u v w b (2*tailVol x b))) =
      total M (mask u v w)*2^d := by
    induction M with
    | nil => simp [census_const]
    | cons b M ih =>
      simp only [total_cons,census_add,Nat.mul_add,maskCost,ih,Nat.add_mul]
  unfold due taxes
  rw [census_add,Nat.mul_add,a,c,Nat.add_mul]

end Ternary.Flare
