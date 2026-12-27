import Ternary.MynahFlat

/-! Four different projections on each two-colour section. -/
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


/-- Three further pair columns remain to be paid after a large price. -/
structure Fan (L : List (Box (d+1))) (i : Fin (d+1)) (j k m : Fin d) : Prop where
  even : FlareCut.Balanced L
  six : L.length≤6
  big : Big L i
  odd : Signal L i
  left : Tri L (old i j)
  mid : Tri L (old i k)
  right : Tri L (old i m)
  lm : j≠k
  lr : j≠m
  mr : k≠m

variable {m : Fin d} {u v w : Fin 3}

theorem Fan.limit (f : Fan L i j k m) (e : u≠v) :
    ¬(Tri (block L i u++block L i v) j ∧ Tri (block L i u++block L i v) k ∧
      Tri (block L i u++block L i v) m) := by
  rintro ⟨a,b,c⟩
  exact no_three (two_blocks f.even (pairs f.six f.big) e)
    (by rw [List.length_append,block_two f.six f.big,block_two f.six f.big];decide)
    a b c f.lm f.lr f.mr

theorem Fan.nodup (f : Fan L i j k m) (e : u≠v) :
    (block L i u++block L i v).Nodup := by
  have no := distinct f.even f.six f.big f.odd
  refine List.nodup_append.mpr ⟨no u,no v,?_⟩
  rintro x hx y hy rfl
  have sub := common_member (two_blocks f.even (pairs f.six f.big) e)
    (block_two f.six f.big _) (block_two f.six f.big _) hx hy
  have z : ∀ u v : Fin 3, u≠v → ∃ w, v≠w ∧ ∀ l : Fin 3, l=u ∨ l=v ∨ l=w := by
    decide +kernel
  obtain ⟨w,g,t⟩ := z u v e
  have span : Span L i (block L i v++block L i w) := by
    intro b hb
    obtain ⟨r,h⟩ := pairs f.six f.big _ hb
    have b' := block_mem hb h
    apply List.mem_append.mpr
    rcases t r with rfl|rfl|rfl
    · exact .inl (sub b')
    · exact .inl b'
    exact .inr b'
  exact f.limit g ⟨span_tri span f.left,span_tri span f.mid,span_tri span f.right⟩

end Ternary.Mynah
