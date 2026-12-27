import Ternary.NoddyChip

/-! A singleton at the source gives one letter a pure occurrence. -/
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


def OpenAt (L : List (Box (d+1))) (i : Fin (d+1)) :=
  ∃ b∈L, ∃ v, axis b i=.omitOne v

noncomputable def letters (L : List (Box (d+1))) (i : Fin (d+1)) :=
  sum3 (fun v => chip (restrictList L i v))

def present (L : List (Box (d+1))) (i : Fin (d+1)) :=
  sum3 (fun v => live (restrictList L i v))

theorem mark_live {v} {b} (m : b∈L) (r : (axis b i).hit v=1) :
    live (restrictList L i v)=1 := by
  have := List.length_pos_iff.mpr (List.ne_nil_of_mem (letter_mem m r))
  unfold live;split <;> omega

theorem twice (h : OpenAt L i) : 2≤present L i := by
  obtain ⟨b,hb,v,e⟩ := h
  have g (u : Fin 3) : (Side.omitOne v).hit u ≤ live (restrictList L i u) := by
    rcases Goldcrest.side01 (.omitOne v) u with t|t
    · rw [t];exact Nat.zero_le _
    rw [mark_live (i:=i) (v:=u) hb (by rw [e,t]),t]
    exact Nat.le_refl _
  have y : ∀ x : Fin 3, (Side.omitOne x).hit 0+(Side.omitOne x).hit 1+
      (Side.omitOne x).hit 2=2 := by decide +kernel
  have := g 0;have := g 1;have := g 2;have := y v
  simp only [present,sum3];omega

theorem broad_letter (q : Apart L) (h : Solo L i) :
    ∃ v, BroadList (restrictList L i v) := by
  obtain ⟨b,hb,u,t⟩ := h
  have m : shrink b i ∈ restrictList L i u :=
    letter_mem hb (by rw [t];exact (by decide : ∀ i, (Side.one i).hit i=1) u)
  refine ⟨u,List.ne_nil_of_mem m,fun j => ⟨_,m,?_⟩⟩
  rw [old_box]
  exact have_pair q _ hb ⟨u,t⟩ (old_ne i j)

theorem plus_one (q : Apart L) (h : Solo L i) :
    8*present L i + 1 ≤ letters L i := by
  obtain ⟨v,r⟩ := broad_letter q h
  have u := broad_chip r
  have e : 8*live (restrictList L i v)+1≤chip (restrictList L i v) := by
    unfold live;split <;> omega
  have := minimum_chip (restrictList L i 0)
  have := minimum_chip (restrictList L i 1)
  have := minimum_chip (restrictList L i 2)
  have z : v=0 ∨ v=1 ∨ v=2 := (by decide : ∀ a : Fin 3, a=0 ∨ a=1 ∨ a=2) v
  simp only [letters,present,sum3]
  rcases z with rfl|rfl|rfl <;> omega

end Ternary.Noddy
