import Ternary.RedstartDirection

/-! The pressure direction can be anywhere in the block. -/
namespace Ternary.Redstart
open Lower Chart
set_option maxHeartbeats 3260000
set_option maxRecDepth 4096

open Active hiding Path
open DawnMix HaloAxis HaloLiftAxis SupportCode
open Active.Refine Active.Refine.Foot.Offset.Carrier
open KiteCore KiteFace Quartz Greylag Hoopoe Jackdaw Rosella Rufous Cisticola
open scoped Classical
variable {d : Nat} {A M : List (Box d)} {L U : List (Box (d+1))}
variable {B : List (Box d)} {V : List (Box (d+1))}
open Treecreeper
variable {X : Path (Fin d)} {j : Fin (d+1)} {u : Cut}
open Broadbill Fernbird
variable {i : Fin d} {N : List (Box d)} {Y : Path (Fin d)}
open Songlark Treepie
open Tinkerbird
open Trogon Elepaio
theorem perm_free (p : X.Perm Y) (k : Fin d) : Free X k ↔ Free Y k :=
  not_congr (p.map Prod.fst).mem_iff

theorem perm_guard (p : X.Perm Y) (r : Weka.Guard A X) : Weka.Guard A Y := by
  refine ⟨r.even,r.lower,?_,?_⟩
  · intro e
    apply r.start
    apply List.eq_nil_of_length_eq_zero
    rw [p.length_eq,e];rfl
  intro j h k e
  exact r.closed j (p.mem_iff.mpr h) k ((perm_free p _).mpr e)

theorem first_star {Z : Path (Fin (d+1))} (s : Valid Z) (e : (j,none)∈Z) :
    ∃ X : Path (Fin d), Valid X ∧ Z.Perm ((j,none)::relabel (old j) X) := by
  have t := List.perm_cons_erase e
  obtain ⟨a,b⟩ := List.nodup_cons.mp ((t.map Prod.fst).nodup s)
  obtain ⟨Y,y⟩ := shrink_path j a
  rw [←y] at b t
  exact ⟨Y,original (old_inj j) b,t⟩

theorem profit (s : Valid X) (r : Weka.Guard A X) (t : Safe A M X)
    (a : mass id A X=0) (e : (i,none)∈X) (z : Fires A X i) : Rich A M X i := by
  cases d with
  | zero => exact Fin.elim0 i
  | succ d =>
    obtain ⟨Y,m,p⟩ := first_star s e
    have b : Safe A M ((i,none)::relabel (old i) Y) := by
      rintro x ⟨k,f,u⟩
      exact t x ⟨k,(perm_free p k).mpr f,u⟩
    rw [mass_perm id A p,mass_cut] at a
    obtain ⟨x,h,c⟩ := z
    have y := initial m (perm_guard p r) b a ⟨x,fun u v => h u (p.mem_iff.mpr v),c⟩
    intro v
    have q : (replaceStar X i v).Perm (replaceStar ((i,none)::relabel (old i) Y) i v) := p.map _
    rw [p.length_eq,mass_perm id A q,mass_perm id M q]
    exact y v

end Ternary.Redstart
