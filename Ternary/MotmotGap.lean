import Ternary.MotmotMinimal

/-! Exact deficit identity, including the excess in each of the three letter children. -/
namespace Ternary.Motmot
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Active DawnMix HaloAxis HaloLiftAxis SupportCode
open Active.Refine Active.Refine.Foot.Offset.Carrier
open KiteCore KiteFace Quartz Greylag Hoopoe Jackdaw Hawfinch Icterine Jay Kea Lyrebird
open scoped Classical
variable {d : Nat} {A M : List (Box d)} {L U : List (Box (d+1))}
  {i : Fin (d+1)} {j k : Fin d}


def gap (A M : List (Box d)) := 2^d-(A.length+M.length)
def over (A M : List (Box d)) := A.length+M.length-(2^d+1)
def extra (L U : List (Box (d+1))) (i : Fin (d+1)) :=
  sum3 fun v => over (restrictList L i v) (restrictList U i v)
def deficit (L U : List (Box (d+1))) (i : Fin (d+1)) :=
  gap (singles L i) (singles U i)

theorem Minimal.fixed (g : Minimal L U) (i : Fin (d+1)) (v : Fin 3) :
    Enough (restrictList L i v) (restrictList U i v) 0 :=
  g.below _ _ (child_fixed L i v) (LimeProfile.fixed g.even i v) _
    (fun x => pay_fixed L U i v x (g.filling _))

theorem Minimal.full (g : Minimal L U) (i : Fin (d+1)) : Tri L i := by
  apply Classical.byContradiction
  intro n
  have y := fresh g.even (each (fills_zero g.filling) i) n
  have h := g.below _ _ (child_free L i) (LimeFree.evenSingles g.even i) (singles U i)
    (fun w => y w (.inl rfl))
  apply g.fails
  apply settle i (g.fixed i) h
  have := reach_base L i
  omega

theorem Minimal.letter (g : Minimal L U) (i : Fin (d+1)) (v : Fin 3) :
    2^d+1≤(restrictList L i v).length+(restrictList U i v).length := by
  have h := g.fixed i v
  have := child_small (g.full i) v
  unfold Enough live at h
  split at h <;> omega

theorem Minimal.ledger (g : Minimal L U) (i : Fin (d+1)) :
    deficit L U i = 3+2*gap L U+extra L U i := by
  have h := NovaCover.lengths L i
  have q := NovaCover.lengths U i
  have := g.letter i 0
  have := g.letter i 1
  have := g.letter i 2
  have := g.short
  simp only [deficit,extra,gap,over,sum3,Nat.pow_succ] at *
  omega

theorem Minimal.colour (g : Minimal L U) (m : Solo L i) (v : Fin 3) :
    deficit L U i+1 ≤ pop L i v := by
  have t := g.below _ _ (child_free L i) (LimeFree.evenSingles g.even i) _
    (Umbra.glue g.even g.filling i v)
  unfold Enough at t
  rw [List.length_append,LimeFree.hueSize,show live (singles L i)=1 by
    simp [live,single_live m]] at t
  rw [pop_hue]
  have q := g.ledger i
  unfold deficit gap at *
  omega

theorem Minimal.rich (g : Minimal L U) (m : Solo L i) : Rich L i := by
  refine ⟨m,fun v => ?_⟩
  have := g.colour m v
  have := g.ledger i
  omega

end Ternary.Motmot
