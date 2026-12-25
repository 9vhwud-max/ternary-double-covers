import Ternary.MartinUniform

/-! Round a solitary blank edge in groups of four. -/
namespace Ternary.Finch
open Lower Chart
set_option maxHeartbeats 625000
set_option maxRecDepth 4096

open Joint hiding row
open Sora hiding credit

variable {d : Nat} {L : List (Box d)} {s i j k l : Fin d} {o : Fin d → Z}
variable {v u w : Z} {b : Box d}

open Ibis hiding degree
variable {f : Fin d → Fin d}

open Wagtail


open Magpie

def parcel (n : Nat) := 4*(n/4)+2*((n%4)/3)

theorem parcel_value {a b m : Nat} (a₀ : a≤2) (b₀ : b≤2)
    (x : 0<a → 3≤m) (y : 0<b → 3≤m) (z : 0<a → 0<b → 4≤m) :
    a+b≤parcel m ∧ a+b≤4 := by
  unfold parcel
  by_cases h : 4≤m
  · omega
  omega

theorem parcel_two (m n : Nat) : parcel m+parcel n ≤ parcel (m+n) := by
  unfold parcel
  omega

theorem parcel_three {a b c x y z : Nat} (p : x≤parcel a ∧ x≤4)
    (q : y≤parcel b ∧ y≤4) (r : z≤parcel c ∧ z≤4) :
    x+y+z≤min 12 (parcel (a+b+c)) := by
  have := parcel_two a b
  have := parcel_two (a+b) c
  omega

theorem ordinary (H : Hub L s o) (P : Strip L i j k)
    (a : i≠s) (b : j≠s) (w : Z) :
    col L s o i j k w + col L s o j i k w ≤ parcel (loadAt L i j k w) ∧
    col L s o i j k w + col L s o j i k w ≤ 4 := by
  have r : j=s → w≠o k := fun e => (b e).elim
  have t : i=s → w≠o k := fun e => (a e).elim
  have f := col_even_cap (s:=s) (o:=o) (i:=i) (j:=j) (k:=k) L w
    (by rw [P.col_sum H w r]; omega)
  have g := col_even_cap (s:=s) (o:=o) (i:=j) (j:=i) (k:=k) L w
    (by rw [P.rev.col_sum H w t]; omega)
  have h := P.rev.active H t
  rw [load_rev L j i] at h
  exact parcel_value f g (P.active H r) h (P.paid H r t)

theorem ordinary_sum (H : Hub L s o) (P : Strip L i j k) (a : i≠s) (b : j≠s) :
    cells L s o i j k + cells L s o j i k ≤
      min 12 (parcel (Xij L i j+2*count L i j k)) := by
  have t := parcel_three (ordinary H P a b 0) (ordinary H P a b 1) (ordinary H P a b 2)
  rw [← load_sum L P.dist]
  simp only [cells,sum3]; omega

end Ternary.Finch
