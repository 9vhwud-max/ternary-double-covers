import Ternary.MynahSection

/-! Every other tricoloured pair column is forced to have a fourfold colour. -/
namespace Ternary.Mynah
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Active DawnMix HaloAxis HaloLiftAxis SupportCode
open Active.Refine Active.Refine.Foot.Offset.Carrier
open KiteCore KiteFace Quartz Greylag Hoopoe Jackdaw Hawfinch Icterine Jay Kea Lyrebird Motmot
open scoped Classical
variable {d : Nat} {A M : List (Box d)} {L U : List (Box (d+1))}
  {i : Fin (d+1)} {j k : Fin d}


variable {m : Fin d}

theorem Fan.forced (f : Fan L i j k m) (g : Paired L (old i k))
    (h : Paired L (old i m)) :
    ∃ u v, u≠v ∧ ¬Tri (block L i u++block L i v) j := by
  apply Classical.byContradiction;intro no
  have t (u v) (e : u≠v) := f.vertical g h e (Classical.byContradiction
    (fun r => no ⟨u,v,e,r⟩))
  have b (l) (s : Tri L (old i l)) :
      ¬(Still L i l 0 1 ∧ Still L i l 1 2) ∧
      ¬(Still L i l 1 2 ∧ Still L i l 2 0) ∧
      ¬(Still L i l 2 0 ∧ Still L i l 0 1) :=
    ⟨fun w => f.two s (by decide) (by decide) (by decide) w.1 w.2,
     fun w => f.two s (by decide) (by decide) (by decide) w.1 w.2,
     fun w => f.two s (by decide) (by decide) (by decide) w.1 w.2⟩
  have a := t 0 1 (by decide)
  have u := t 1 2 (by decide)
  have v := t 2 0 (by decide)
  have := b k f.mid
  have := b m f.right
  grind

theorem Fan.skew (f : Fan L i j k m) (r : Paired L (old i j))
    (g : Paired L (old i k)) (h : Paired L (old i m)) :
    ∃ s, 4≤pop L (old i j) s := by
  obtain ⟨u,v,e,q⟩ := f.forced g h
  exact f.pop_four r e ((f.either_col e r).resolve_left q)

end Ternary.Mynah
