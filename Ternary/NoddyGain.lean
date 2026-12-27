import Ternary.NoddyLetters

/-! Two hot exits retain two different singleton classes at every letter. -/
namespace Ternary.Noddy
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Active DawnMix HaloAxis HaloLiftAxis SupportCode
open Active.Refine Active.Refine.Foot.Offset.Carrier
open KiteCore KiteFace Quartz Greylag Hoopoe Jackdaw Hawfinch Icterine Jay Kea Lyrebird Motmot Mynah
open scoped Classical
variable {d : Nat} {A M : List (Box d)} {L U : List (Box (d+1))}
  {i : Fin (d+1)} {j k : Fin d}


theorem shut (q : Apart L) (s : Solo L i) (h : ¬ OpenAt L i) :
    chip L=8 ∧ 16≤letters L i := by
  have all (b) (m : b∈L) : ∃ v, axis b i=.one v := by
    cases e : axis b i with
    | one v => exact ⟨v,rfl⟩
    | omitOne v => exact (h ⟨_,m,_,e⟩).elim
  have g (v) : Pairs (restrictList L i v) := by
    rintro j ⟨a,ha,w,e⟩
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
    have t := (List.mem_filter.mp hb).1
    obtain ⟨u,r⟩ := have_pair q _ t (all _ t) (old_ne i j)
    rw [old_box,r] at e;contradiction
  have n : ¬Pairs L := fun t => t i s
  have a : ¬BroadList L := fun r => h (r.2 i)
  obtain ⟨b,hb,v,w⟩ := s
  constructor
  · simp [chip,List.ne_nil_of_mem hb,n,a]
  have t := mark_live (i:=i) (v:=v) hb (by rw [w];exact (by decide : ∀ j, (Side.one j).hit j=1) v)
  have z : v=0 ∨ v=1 ∨ v=2 := (by decide : ∀ a : Fin 3, a=0 ∨ a=1 ∨ a=2) v
  simp only [letters,sum3,chip_pure (g _)]
  rcases z with rfl|rfl|rfl <;> omega

theorem no_signal (p : FlareCut.Balanced A) (h : ¬Tri A j) :
    sumI (rateNet A j)=0 := by
  have w (k) : ¬Sends A j k := by
    rintro ⟨_,x,t,_⟩;exact h (Lyrebird.tri p ⟨x,t⟩)
  rw [show rateNet A j = fun _ => 0 from funext (fun k => (no_edge (w k)).2),sumI_zero]

theorem joint_child (g : Joint L i (old i j)) (v : Fin 3) :
    Solo (restrictList L i v) j := by
  have t : ∀ v : Fin 3, ∃ r, (Side.omitOne r).hit v=1 := by decide +kernel
  obtain ⟨r,hr⟩ := t v
  obtain ⟨b,hb,e,w,q⟩ := g r
  exact ⟨_,letter_mem hb (by rw [e];exact hr),w,by rw [old_box];exact q⟩

theorem full_gain (p : FlareCut.Balanced L) (q : Apart L)
    {a b : Fin (d+1)} (ga : Sends L i a) (gb : Sends L i b) (e : a≠b) : 27≤letters L i := by
  obtain ⟨j,rfl⟩ := old_onto i a ga.1.symm
  obtain ⟨k,rfl⟩ := old_onto i b gb.1.symm
  have u (v) := broad_chip (broad_of_two (apart_child q (child_fixed L i v))
    (joint_child (Lyrebird.arrow p ga) v) (joint_child (Lyrebird.arrow p gb) v)
    (fun g => e (by rw [g])))
  have := u 0;have := u 1;have := u 2
  simp only [letters,sum3];omega

end Ternary.Noddy
