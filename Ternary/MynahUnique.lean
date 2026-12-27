import Ternary.MynahBlocks

/-! The cost of a nonempty colour in a distinct even list missing a pair side. -/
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


theorem side_extensional {a b : Box d} (h : ∀ j, axis a j=axis b j) : a=b := by
  induction d with
  | zero => rfl
  | succ d ih =>
    refine Prod.ext (h 0) (ih ?_)
    exact fun k => h k.succ

theorem unique_block (n : L.Nodup) (i : Fin (d+1)) (v : Fin 3) : (block L i v).Nodup := by
  unfold block bucket List.Nodup
  apply List.pairwise_map.mpr
  apply List.Pairwise.imp_of_mem _ (List.Pairwise.filter _ n)
  intro a b ha hb ne e
  apply ne
  apply side_extensional
  intro k
  by_cases eq : k=i
  · subst k
    exact (of_decide_eq_true (List.mem_filter.mp ha).2).trans
      (of_decide_eq_true (List.mem_filter.mp hb).2).symm
  obtain ⟨j,rfl⟩ := old_onto i k eq
  change shrink a i=shrink b i at e
  rw [←old_box,←old_box,e]

theorem long (p : FlareCut.Balanced A) (n : A.Nodup) (g : A≠[]) : 3≤A.length := by
  rcases A with _|⟨a,_|⟨b,B⟩⟩
  · contradiction
  · obtain ⟨x,e,_⟩ := Goldcrest.meet_self a
    have h := p x
    simp [tally,e] at h
  have h : a≠b := fun e => (List.nodup_cons.mp n).1 (by rw [e];simp)
  apply Nat.le_of_not_gt
  intro t
  exact h (twin p (by omega) (by simp) (by simp))

theorem missing_length (p : FlareCut.Balanced L) (a : Paired L i) (n : L.Nodup)
    (f : ¬Tri L i) {u : Fin 3} (r : ∃ b∈L, axis b i=.omitOne u) :
    3≤pop L i u := by
  obtain ⟨b,hb,e⟩ := r
  obtain ⟨v,t⟩ := no_hue f
  have z : block L i v=[] := List.length_eq_zero_iff.mp
    (by rw [block,LimeFree.hueSize,←pop_hue,t])
  have m := block_mem hb e
  have g : u≠v := by rintro rfl;rw [z] at m;contradiction
  have s := two_blocks p a g
  rw [z,List.append_nil] at s
  have y := long s (unique_block n _ _) (List.ne_nil_of_mem m)
  rw [block,LimeFree.hueSize,←pop_hue] at y
  exact y

end Ternary.Mynah
