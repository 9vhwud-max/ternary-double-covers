import Ternary.BlackcapHigh

/-! Exact prices on three-dimensional grids. -/
namespace Ternary.Cassowary
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Auk Eider Blackcap
def tripleLine (E : Map2) : Map2 := fun x y => bit (E x y) 3

def aperture (v u k : Nat) := bit v 2*bit k 0*bit u 2

def vacant (P E : Map2) (x y : Ink) :=
  let i := horiz P x
  let j := vert P y
  let k := E x y
  exactVacant (bit i 2) (bit j 2) (bit k 2) (bit k 0)
    (aperture i (horiz (tripleLine E) x) k) (aperture j (vert (tripleLine E) y) k)

def exactDebit (P E Z : Map2) (x y : Ink) :=
  fee (P x y) (horiz P x) (vert P y) (E x y%2)
    (mass2 P) (Z x y) (vacant P E x y)

def depth (F : Map3) : Map2 := fun a b => sum3 (F a b)

def balance (F : Map3) (c : Ink) : Map2 := fun a b => bit (F a b (c+1)) (F a b (c+2))

def rate (F : Map3) (a b c : Ink) :=
  exactDebit (pageZ F c) (depth F) (balance F c) a b

def face (F : Map3) := volume3 (rate F)
def energy (F : Map3) := face F+face (turn F)+face (turn (turn F))

theorem aperture_small (v u k : Nat) : aperture v u k≤bit v 2 := by
  unfold aperture bit
  repeat' first | split | decide

theorem aperture_info {v u k : Nat} (h : aperture v u k≠0) :
    v=2 ∧ u=2 ∧ k=0 := by
  simp [aperture,bit] at h
  grind

theorem line_pair (f : Ink → Nat) (x : Ink) (z : f x=0)
    (e : sum3 (fun i => bit (f i) 3)=2) : sum3 (fun i => f i%2)=2 := by
  obtain ⟨y,t,u,v,w⟩ := other_two x
  rw [shuffled _ u v w] at e ⊢
  rw [z,show bit 0 3=0 from rfl] at e
  unfold bit at e
  split at e <;> split at e <;> omega

theorem double_open (P E : Map2) (x y : Ink) (hp : P x y=0) :
    aperture (horiz P x) (horiz (tripleLine E) x) (E x y) *
    aperture (vert P y) (vert (tripleLine E) y) (E x y) ≤ forkBit P (shade2 E) x y := by
  by_cases a : aperture (horiz P x) (horiz (tripleLine E) x) (E x y)=0
  · simp [a]
  by_cases b : aperture (vert P y) (vert (tripleLine E) y) (E x y)=0
  · simp [b]
  obtain ⟨f,g,h⟩ := aperture_info a
  obtain ⟨i,j,_⟩ := aperture_info b
  have hx : horiz (shade2 E) x=2 := line_pair (E x) y h g
  have hy : vert (shade2 E) y=2 := line_pair (fun t => E t y) x h j
  simp [aperture,forkBit,hp,hx,hy,f,g,h,i,j,bit]

theorem improve (P E Z : Map2) :
    area (debit (mass2 P) P (shade2 E) Z) ≤ area (exactDebit P E Z) := by
  apply grid_le
  intro x y
  simp only [debit,exactDebit,fee,shade2]
  split
  · rename_i h
    apply Nat.sub_le_sub_right
    apply Nat.add_le_add_left
    apply vacant_rebate _ _ _ _ _ _ _ _ (aperture_small ..) (aperture_small ..)
      (double_open P E x y h)
    unfold bit; repeat' first | split | omega
  · exact Nat.le_refl _

end Ternary.Cassowary
