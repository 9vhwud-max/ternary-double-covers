import Ternary.LyrebirdPool

/-! Transmit all the odd witnesses through one sequence of free cuts. -/
namespace Ternary.Lyrebird
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Active DawnMix HaloAxis HaloLiftAxis SupportCode
open Active.Refine Active.Refine.Foot.Offset.Carrier
open KiteCore KiteFace Quartz Greylag Hoopoe Jackdaw Hawfinch Icterine Jay Kea DawnDim CometCore
open scoped Classical
variable {d : Nat} {A M : List (Box d)} {L U : List (Box (d+1))}
  {i : Fin (d+1)} {j k : Fin d}


variable {n : Nat} {S : List (Fin d)}

theorem erase {B : List (Box (n+1))} {f : Fin (n+1) → Fin d} {r : Box d → Box (n+1)}
    (s : Strip A S B f r) (i : Fin (n+1)) :
    Strip A (f i :: S) (singles B i) (fun j => f (old i j)) (fun b => shrink (r b) i) := by
  refine ⟨link s.frame (child_frame (child_free B i)),?_,?_,LimeFree.evenSingles s.even i,?_⟩
  · intro t
    simp only [List.mem_cons,not_or,s.rest]
    constructor
    · rintro ⟨ne,k,rfl⟩
      obtain ⟨j,e⟩ := old_onto i k (fun h => ne (by rw [h]))
      exact ⟨j,congrArg f e⟩
    rintro ⟨j,rfl⟩
    exact ⟨fun e => old_ne i j (s.frame.inj e),old i j,rfl⟩
  · rw [s.list,pool,reindex (f:=f) i s.frame.read]
  intro w hw
  obtain ⟨y,e,g⟩ := s.windows w (fun t ht => hw t (List.mem_cons_of_mem _ ht))
  have t : axis y i=none := (e i).trans (hw _ List.mem_cons_self)
  obtain ⟨x,rfl⟩ := star_view t
  exact ⟨x,fun j => (old_window x i _ j).symm.trans (e _),
    fun j h => drop_hot (g _ h)⟩

theorem strip (p : FlareCut.Balanced A) (S : List (Fin d)) (h : S.Nodup) :
    ∃ n, ∃ B : List (Box n), ∃ f r, Strip A S B f r := by
  induction S with
  | nil => exact ⟨_,_,_,_,start p⟩
  | cons j S ih =>
    obtain ⟨ne,g⟩ := List.nodup_cons.mp h
    obtain ⟨n,B,f,r,s⟩ := ih g
    obtain ⟨i,rfl⟩ := (s.rest j).mp ne
    cases n with
    | zero => exact Fin.elim0 i
    | succ n => exact ⟨_,_,_,_,erase s i⟩

end Ternary.Lyrebird
