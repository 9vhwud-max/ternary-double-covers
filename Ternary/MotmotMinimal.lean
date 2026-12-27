import Ternary.LyrebirdSharp

/-! A deficient projection with strict bounds after any next ordinary cut. -/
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


/-- One deficient pair of lists, not a different realization for each cut. -/
structure Minimal (L U : List (Box (d+1))) : Prop where
  even : FlareCut.Balanced L
  filling : Fills L U
  fails : ¬Enough L U 0
  below : ∀ i B, Child L i B → FlareCut.Balanced B →
    ∀ N, Fills B N → Enough B N 0

def Located (A : List (Box d)) :=
  ∃ n, ∃ L U : List (Box (n+1)), ∃ f r, Frame A L f r ∧ Minimal L U

theorem parent (c : Child L i A) (h : Located A) : Located L := by
  obtain ⟨n,B,N,f,r,p,q⟩ := h
  exact ⟨n,B,N,_,_,link (child_frame c) p,q⟩

theorem descend (p : FlareCut.Balanced A) (h : Fills A M) (g : ¬Enough A M 0) :
    Located A := by
  induction d with
  | zero =>
    exact (g (at_zero.basic _ _ p (fun i => Fin.elim0 i) 0 (by decide) (fills_zero h))).elim
  | succ d ih =>
    apply Classical.byContradiction
    intro z
    apply z
    refine ⟨d,A,M,id,id,base_frame A,p,h,g,?_⟩
    intro i B c u N y
    exact Classical.byContradiction (fun a => z (parent c (ih u y a)))

theorem locate (h : Mixed A M) (hp : A≠[]) (hn : A.length+M.length≤2^d) :
    Located A := by
  apply descend (M:=M) (fun x => by have := h x;omega) (Quartz.fills h)
  simp [Enough,live,hp];omega

theorem Minimal.many (g : Minimal L U) : ¬Small L :=
  fun s => g.fails ((stages (d+1)).plain _ _ g.even (rank_small s) 0 (by decide)
    (fills_zero g.filling))

theorem Minimal.live_list (g : Minimal L U) : L≠[] := by
  obtain ⟨i,_,_,_,⟨b,hb,_⟩,_⟩ := group_size g.many
  exact List.ne_nil_of_mem hb

theorem Minimal.short (g : Minimal L U) : L.length+U.length≤2^(d+1) := by
  have h := g.fails
  simp [Enough,live,g.live_list] at h
  omega

end Ternary.Motmot
