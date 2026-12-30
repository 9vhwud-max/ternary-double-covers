import Ternary.SpecklewingClash

/-! The exceptions at the centre lose one index. -/
namespace Ternary.Specklewing
open Lower Chart
set_option maxHeartbeats 5750000
set_option maxRecDepth 5756

variable {d : Nat} {L : List (Box d)} {b e : Box d} {c : Window d} {I J : List (Fin d)}
open Plover Heron Pine Auk Brant
variable {i j k l : Fin d} {v z : Window d}
open scoped Classical
open Whiteneck
open Violetcap

def shower (L : List (Box d)) (i j k l : Fin d) := sweep [i,j,k,l] (storm L)

theorem shower_count (L : List (Box d)) (i j k l : Fin d) :
    Brant.tally (shower L i j k l) = 256*haze L := uniform_sweep [i,j,k,l] _

noncomputable def dirty (L : List (Box d)) (i k l : Fin d) (z : Window d) :=
  bill L [i,k] l z + bill L [i,l] k z

theorem wash (h : Double L) (p : Signal L z i j k) (q : Signal L z i j l) (kl : k≠l) :
    1 ≤ shower L i j k l z + dirty L i k l z + dirty L j k l z := by
  apply Nat.le_of_not_gt
  intro lt
  unfold dirty at lt
  have cap (v : Window d) (hv : shares [i,j,k,l] z v) : countAt L v≤2 := by
    have hu : storm L v ≤ shower L i j k l z := resample hv _
    have hr : countAt L v%2=0 := even_units h v
    unfold storm at hu
    split at hu <;> omega
  apply incompat p q kl cap
  · apply Classical.byContradiction; intro ne
    have := close_bill (I:=[j,k]) (Exists.choose_spec q).ask (same [l,j,k] z)
      (by intro t ht; simp at ht ⊢; grind) ne
    omega
  · apply Classical.byContradiction; intro ne
    have := close_bill (I:=[i,k]) (Exists.choose_spec q).ask (same [l,i,k] z)
      (by intro t ht; simp at ht ⊢; grind) ne
    omega
  · apply Classical.byContradiction; intro ne
    have := close_bill (I:=[j,l]) (Exists.choose_spec p).ask (same [k,j,l] z)
      (by intro t ht; simp at ht ⊢; grind) ne
    omega
  apply Classical.byContradiction; intro ne
  have := close_bill (I:=[i,l]) (Exists.choose_spec p).ask (same [k,i,l] z)
    (by intro t ht; simp at ht ⊢; grind) ne
  omega

end Ternary.Specklewing
