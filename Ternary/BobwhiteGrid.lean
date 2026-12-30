import Ternary.BatbirdPass

/-! The line-spread price on every realized grid. -/
namespace Ternary.Bobwhite
open Lower Chart
set_option maxHeartbeats 6300000
set_option maxRecDepth 6306

open Plover Heron Pine Auk Eider Dotterel Flamingo Gallinule
open Blackcap Cassowary Dunnock Hoatzin
open Skua hiding fund
open Stiltfinch Dovelet Bricktail Tricolour Batbird

variable {d : Nat} {L : List (Box d)} {v : Window d} {J : List (Fin d)}
  {i j k : Fin d} {x y z : Ink}


variable {F : Map3} {T : Family}

theorem low_total (h : represents F T) (m : size T≤8) : 81*fund ≤ allSum F := by
  obtain ⟨s,e,f⟩ := arrange (fun i => (T i).length)
  let U := fun i => T (s.atOld i)
  let G := change sameLabels sameLabels s F
  have hs : represents G U := h.permute s
  have ht : (U 0).length+(U 1).length+(U 2).length≤8 :=
    Nat.le_trans (Nat.le_of_eq (s.sum (fun i => (T i).length))) m
  have ab := hs.parity 2 0 1 (by decide) (by decide) (by decide)
  have bc := hs.parity 0 1 2 (by decide) (by decide) (by decide)
  have k := before_sort ab bc ht (passed_fee e f ht)
  rw [←hs.build] at k
  have hg : allSum G=allSum F := total_move _ _ _ _
  rw [hg] at k
  exact k

theorem all_grids (h : Eider.Realized F) : 81*fund≤allSum F := by
  by_cases e : 36≤volume3 F
  · exact high_total h e
  obtain ⟨α,l,u,v,w,hp⟩ := h
  have ht := in_groups u v w hp
  exact low_total ht (by rw [ht.volume] at e; omega)

end Ternary.Bobwhite
