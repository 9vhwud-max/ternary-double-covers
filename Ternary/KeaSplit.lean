import Ternary.KeaJoin

/-! The pivot sections and transfer in the retained coordinates. -/
namespace Ternary.Kea
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Active DawnMix HaloAxis HaloLiftAxis SupportCode
open Active.Refine Active.Refine.Foot.Offset.Carrier
open KiteCore KiteFace Quartz Greylag Hoopoe Jackdaw Hawfinch Icterine Jay
variable {d : Nat} {A M : List (Box d)} {L U : List (Box (d+1))}
  {i : Fin (d+1)} {j k : Fin d}


theorem cut (p : FlareCut.Balanced L) (s : L.length≤5) (g : Tri L i) :
    ∃ A B : List (Box d), Team A B ∧ A.length+B.length=L.length+1 ∧ Span L i (A++B) := by
  obtain ⟨v,h,r⟩ := cheap_pivot s g
  obtain ⟨u,w,e,f,q⟩ := pick_letters v
  obtain ⟨a,ha,ea⟩ := g v
  have au : shrink a i∈restrictList L i u := letter_mem ha (by rw [ea];exact e)
  have aw : shrink a i∈restrictList L i w := letter_mem ha (by rw [ea];exact f)
  have z := meet_count (i:=i) r q
  rw [h] at z
  have both (b) (hb : b∈L) :
      shrink b i∈restrictList L i u ∨ shrink b i∈restrictList L i w := by
    have eq := q _ (r b hb)
    by_cases t : (axis b i).hit u=1
    · exact .inl (letter_mem hb t)
    have := Goldcrest.side01 (axis b i) u
    have := Goldcrest.side01 (axis b i) w
    exact .inr (letter_mem hb (by split at eq <;> omega))
  rcases Nat.le_total (restrictList L i u).length (restrictList L i w).length with o|o
  · exact ⟨_,_,⟨LimeProfile.fixed p i u,LimeProfile.fixed p i w,child_small g u,o,_,au,aw⟩,
      z,fun b hb => List.mem_append.mpr (both b hb)⟩
  exact ⟨_,_,⟨LimeProfile.fixed p i w,LimeProfile.fixed p i u,child_small g w,o,_,aw,au⟩,
    by omega,fun b hb => List.mem_append.mpr (both b hb).symm⟩

theorem span_tri (e : Span L i A) (u : Tri L (old i j)) : Tri A j := by
  intro v
  obtain ⟨b,hb,z⟩ := u v
  exact ⟨_,e b hb,by rw [old_box];exact z⟩

theorem span_flat (e : Span L i A) (u : Flat A j) : Flat L (old i j) := by
  intro b hb c hc
  rw [←old_box,←old_box]
  exact u _ (e b hb) _ (e c hc)

theorem span_pair (e : Span L i A) (u : Paired A j) : Paired L (old i j) := by
  intro b hb
  rw [←old_box]
  exact u _ (e b hb)

end Ternary.Kea
