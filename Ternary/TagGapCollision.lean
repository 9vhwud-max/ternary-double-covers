import Ternary.TagGapSpare

/-! Exactly one opposite position has two slots. -/
namespace Ternary.TagGap
open Cycle Lift
set_option maxHeartbeats 7800000
set_option maxRecDepth 7806

open Rustywing (Hue)
open Marshjay
open Larkjay
open Fernjay (bend slope Flat)
open Rainjay (observe alt away alternatives alt_inj see_edit paint observe_paint)
open Reedjay (special sample)
open Bronzejay (Six Atlas)
open Snowjay (word)
variable {d : Nat}
open TagProjection
open TagBlock (Link)
open TagExterior (Square value plane)

structure DoubleCell (W : Atlas d) (t : Six) (i j : Fin d) (u v : Six) : Prop where
  ut : u≠t
  vt : v≠t
  edge : u≠v
  fst : W u i=W v i
  snd : W u j=W v j
  apart : ∀ x y, x≠t → y≠t → x≠v → y≠v →
    W x i=W y i → W x j=W y j → x=y

theorem pair {W : Atlas d} {g : Tables d} {i j : Fin d} {t : Six}
    (h : Exact W g) (r : Link W g t i j) :
    ∃ u v, DoubleCell W t i j u v := by
  have s := TagExterior.occupied h r
  obtain ⟨v,n,p,w⟩ := omit_one s
  obtain ⟨u,e,a,b⟩ := w _ _ (r.left _ n) (r.right _ n)
  have m : u≠t := fun z => r.left v n (a.symm.trans (congrArg (fun l => W l i) z))
  exact ⟨u,v,m,n,e,a,b,p⟩

theorem isolated {W : Atlas d} {t u v : Six} {i j : Fin d}
    (c : DoubleCell W t i j u v) {x y : Six}
    (p : x≠t) (q : y≠t) (r : x≠u) (s : x≠v)
    (a : W x i=W y i) (b : W x j=W y j) : x=y := by
  by_cases m : y=v
  · subst y
    exact (r (c.apart _ _ p c.ut s c.edge (a.trans c.fst.symm) (b.trans c.snd.symm))).elim
  exact c.apart _ _ p q s m a b

end Ternary.TagGap
