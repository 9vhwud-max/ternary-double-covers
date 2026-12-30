import Ternary.RedcrestClash

/-! Three orientations cannot be pairwise different. -/
namespace Ternary.Ridgetop
open Lower Chart
set_option maxHeartbeats 5910000
set_option maxRecDepth 5916

variable {d : Nat} {L : List (Box d)} {b e : Box d} {c : Window d} {I J : List (Fin d)}
open Plover Heron Pine Auk Brant
variable {i j k l : Fin d} {v z : Window d}
open scoped Classical
open Whiteneck
open Violetcap
open Specklewing
variable {x y a t : Ink}
open Moorhen
open Olivewing
open Bluehood
open Redcrest
variable {m : Fin d} {q : Nat}

theorem split_colours (h : Double L) (p : Fans L z i j k) (f : Fans L z i j l)
    (kl : k≠l) (cu : dirty L i k l z=0) (cv : dirty L j k l z=0)
    (cap : ∀ w, shares [i,j,k,l] z w → countAt L w ≤ 2) : False := by
  unfold dirty at cu cv
  apply opposed h p f kl cap
  · apply Classical.byContradiction; intro ne
    have := close_bill (I:=[j,k]) (Exists.choose_spec (Exists.choose_spec f)).left.end_tick (same [l,j,k] z)
      (by intro t ht; simp at ht ⊢; grind) ne
    omega
  · apply Classical.byContradiction; intro ne
    have := close_bill (I:=[i,k]) (Exists.choose_spec (Exists.choose_spec f)).left.end_tick (same [l,i,k] z)
      (by intro t ht; simp at ht ⊢; grind) ne
    omega
  · apply Classical.byContradiction; intro ne
    have := close_bill (I:=[j,l]) (Exists.choose_spec (Exists.choose_spec p)).left.end_tick (same [k,j,l] z)
      (by intro t ht; simp at ht ⊢; grind) ne
    omega
  apply Classical.byContradiction; intro ne
  have := close_bill (I:=[i,l]) (Exists.choose_spec (Exists.choose_spec p)).left.end_tick (same [k,i,l] z)
    (by intro t ht; simp at ht ⊢; grind) ne
  omega

def Separated (L : List (Box d)) (z : Window d) (i j k l : Fin d) :=
  k≠l ∧ dirty L i k l z=0 ∧ dirty L j k l z=0 ∧ shower L i j k l z=0

theorem avoid_same (h : Double L) (s : Separated L z i j k l) :
    (Fans L z i j k → Fans L z i j l → False) ∧
    (Fans L z j i k → Fans L z j i l → False) := by
  obtain ⟨ne,ci,cj,sh⟩ := s
  have cap (v : Window d) (hv : shares [i,j,k,l] z v) : countAt L v≤2 := by
    have hu : storm L v ≤ shower L i j k l z := resample hv _
    have hr : countAt L v%2=0 := even_units h v
    unfold storm at hu
    split at hu <;> omega
  exact ⟨fun p f => split_colours h p f ne ci cj cap,
    fun p f => split_colours h p f ne cj ci
      (fun v hv => cap v (hv.restrict (by intro r hr; simp at hr ⊢; grind)))⟩

theorem three_rows (h : Double L)
    (sk : Fans L z i j k ∨ Fans L z j i k)
    (sl : Fans L z i j l ∨ Fans L z j i l)
    (sm : Fans L z i j m ∨ Fans L z j i m)
    (kl : Separated L z i j k l) (km : Separated L z i j k m)
    (lm : Separated L z i j l m) : False := by
  have := avoid_same h kl
  have := avoid_same h km
  have := avoid_same h lm
  grind

end Ternary.Ridgetop
