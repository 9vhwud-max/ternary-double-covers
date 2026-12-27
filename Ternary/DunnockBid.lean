import Ternary.CassowaryGrid

/-! Actual opening counts and the three cyclic prices of a clean section. -/
namespace Ternary.Dunnock
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Plover Heron Pine Auk Eider Dotterel Flamingo Gallinule
open Blackcap Cassowary

variable {d : Nat} {L : List (Box d)} {v : Window d} {J : List (Fin d)}
  {i j k : Fin d} {x y z : Ink}
/-- Multiplicity of a two-axis section, independent of the third axis. -/
def mass (L : List (Box d)) (v : Window d) (i j : Fin d) :=
  lineSum i (fun w => loadAt L w j) v/2

def breach (L : List (Box d)) (v : Window d) (k i : Fin d) :=
  aperture (loadAt L v i) (lineSum i (fun w => bit (loadAt L w k) 3) v) (loadAt L v k)

def emptyBid (L : List (Box d)) (v : Window d) (i j k : Fin d) :=
  exactVacant (bit (loadAt L v j) 2) (bit (loadAt L v i) 2)
    (bit (loadAt L v k) 2) (bit (loadAt L v k) 0) (breach L v k j) (breach L v k i)

/-- A bid is defined even for repeated directions. -/
def bid (L : List (Box d)) (v : Window d) (i j k : Fin d) :=
  fee (halfAt L v) (loadAt L v j) (loadAt L v i) (loadAt L v k%2)
    (mass L v i j) (Xantus.balanced L v k) (emptyBid L v i j k)

variable {V : Chart3 d}

theorem balance_marking (h : Marking V i j k) (L : List (Box d)) (a b c : Ink) :
    Xantus.balanced L (V a b c) k=balance (marks L V) c a b := by
  simp only [Xantus.balanced,Xantus.gap,(h.read a b c).2.2,Option.getD,Xantus.swing,
    h.third,balance,marks,bit]
  exact (show ∀ r s : Nat, (if r-s+(s-r)=0 then 1 else 0)=(if r=s then 1 else 0)
    by intros; split <;> split <;> omega) _ _

theorem marking_bid (h : Marking V i j k) (L : List (Box d)) (a b c : Ink) :
    bid L (V a b c) i j k=rate (marks L V) a b c := by
  rw [bid,balance_marking h]
  simp only [emptyBid,mass,breach,loadAt,lineSum,h.first,h.second,h.third]
  rfl

theorem marking_face (h : Marking V i j k) (L : List (Box d)) :
    volume3 (fun a b c => bid L (V a b c) i j k)=face (marks L V) := by
  simp only [marking_bid h]
  rfl

theorem three_faces (h : Marking V i j k) (L : List (Box d)) :
    volume3 (fun a b c => cycle3 (bid L (V a b c)) i j k)=energy (marks L V) := by
  have e (f : Weight d) : volume3 (fun a b c => f (V a b c))=
      volume3 (fun a b c => f (shift V a b c)) :=
    (volume_rotate (fun a b c => f (V a b c))).symm
  have f (p : Weight d) : volume3 (fun a b c => p (shift V a b c))=
      volume3 (fun a b c => p (shift (shift V) a b c)) :=
    (volume_rotate (fun a b c => p (shift V a b c))).symm
  unfold cycle3
  rw [volume_add,volume_add,marking_face h,e (fun w => bid L w j k i),marking_face h.rotate,
    e (fun w => bid L w k i j),f (fun w => bid L w k i j),marking_face h.rotate.rotate]
  rfl

def asking (L : List (Box d)) (v : Window d) := base+19*halfAt L v

theorem volume_asking (V : Chart3 d) (L : List (Box d)) :
    volume3 (fun a b c => asking L (V a b c))=27*base+19*volume3 (marks L V) := by
  simp only [asking,marks,volume3,pageZ,area,horiz,sum3]; omega

theorem separated (h : Cell L J v) (hi : i∈J) (hj : j∈J) (hk : k∈J)
    (ij : i≠j) (ik : i≠k) (jk : j≠k) :
    3*sumOn i j k (asking L) v ≤ sumOn i j k (fun w => cycle3 (bid L w) i j k) v := by
  have hu := Cassowary.grid (h.real hi hj hk ij ik jk)
  unfold sumOn
  rw [volume_asking,three_faces (marking_tile v ij ik jk)]
  change 81*base+57*volume3 (marks L (tile v i j k)) ≤ energy (marks L (tile v i j k)) at hu
  omega

end Ternary.Dunnock
