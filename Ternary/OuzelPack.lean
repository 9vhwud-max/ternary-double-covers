import Ternary.OuzelClean

/-! Parity on a matched pair, separating the two coincident points. -/
namespace Ternary.Ouzel
open Lower Chart
set_option maxHeartbeats 1300000
set_option maxRecDepth 4096

open Joint hiding row
open Sora Godwit Rail

variable {d : Nat} {L : List (Box d)} {F G : Box d → Nat} {i j k l : Fin d}
variable {v w u : Z} {b : Box d}

open Wagtail (line line_total)
open Finch (point)

def pack (i j : Fin d) (b : Box d) := line j b+pair i j b

theorem pack_Y (L : List (Box d)) (ij : i≠j) (v : Z) :
    freqAt L (pack i j) i v = Y L i j v := by
  apply same; intro b _
  change pack i j b * touch b i v =
    (if i=j then 0 else if pairs b=wide b i+1 then touch b i v*wide b j else 0)
  rw [ite_eq_right ij]
  have t := wide2 b ij
  unfold pack line pair
  rcases wide_bit b i with e|e <;> rcases wide_bit b j with f|f <;>
    simp only [e,f] at t ⊢ <;> grind

theorem pack_inside (ij : i≠j) (e : pack i j b≠0) :
    pairs b=wide b i+wide b j := by
  have := wide2 b ij
  have := wide_bit b i; have := wide_bit b j
  unfold pack line pair at e; grind

theorem line_empty (z : Xi L i=0) (hb : b∈L) : line i b=0 :=
  Nat.eq_zero_of_le_zero (Nat.le_trans (term hb (line i)) (Nat.le_of_eq z))

theorem pair_empty (ij : i≠j) (z : Xij L i j=0) (hb : b∈L) : pair i j b=0 := by
  have p := term hb (pair i j); rw [Sora.pair_total L ij,z] at p; omega

theorem face_zero (L : List (Box d)) (F : Box d → Nat) (i j : Fin d) (v w : Z)
    (z : total L F=0) : face L F i j v w=0 := by
  have := face_sub L F i j v w
  have := freq_sub L F i v
  omega

def Twins (L : List (Box d)) := ∀ F : Box d → Nat, total L (fun b => point b*F b)%2=0

theorem no_points (z : C L 0=0) : Twins L := by
  intro F
  have h (b) (hb : b∈L) : point b=0 :=
    Nat.eq_zero_of_le_zero (Nat.le_trans (term hb point) (Nat.le_of_eq z))
  rw [vanish (A:=L) (F:=fun b => point b*F b) (fun b hb => by rw [h b hb,Nat.zero_mul])]

theorem two_points (h : Double L) (a : C L 0=2) (b : C L 1=0) : Twins L := by
  obtain ⟨x,R,hx,p,_⟩ := Harrier.with_parts h a b
  have s : total R point=0 := by
    change total L point=2 at a
    rw [p,show point x=1 by simp [point,hx]] at a; omega
  have t (y) (hy : y∈R) : point y=0 :=
    Nat.eq_zero_of_le_zero (Nat.le_trans (term hy point) (Nat.le_of_eq s))
  intro F
  rw [p,vanish (A:=R) (F:=fun b => point b*F b) (fun y hy => by rw [t y hy,Nat.zero_mul])]
  omega

theorem pack_even (h : Double L) (a : Twins L) (ij : i≠j)
    (z : Xi L i=0) (v w : Z) : face L (pack i j) i j v w%2=0 := by
  have s := point_even h ij v w
  rw [Finch.points_split L ij,face_zero L (line i) i j v w z] at s
  have p : face L point i j v w%2=0 := by
    unfold face; simp only [Nat.mul_assoc]; exact a _
  unfold pack; rw [face_add]; omega

end Ternary.Ouzel
