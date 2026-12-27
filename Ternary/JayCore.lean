import Ternary.JayInherit

/-! A single projected family without cheap shared repairs. -/
namespace Ternary.Jay
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Active DawnMix HaloAxis HaloLiftAxis SupportCode
open Active.Refine Active.Refine.Foot.Offset.Carrier
open KiteCore KiteFace Quartz Greylag Hoopoe Jackdaw Hawfinch Icterine
variable {d : Nat} {A M : List (Box d)} {L U : List (Box (d+1))}
  {i : Fin (d+1)} {j k : Fin d}


theorem no_discount (ih : Absence d) (p : FlareCut.Balanced L) (z : ¬Projected L)
    (h : Fills L U) (r : Rich L i) (n : ¬Enough L U 0) : Resistant L i := by
  intro D s
  have t : Tri L i := by
    apply Classical.byContradiction
    intro ht
    obtain ⟨v,hv⟩ := no_hue ht
    have := r.2 v
    omega
  have q := sponsored s p h
  have a := LimeFree.evenSingles p i
  have e := reach_all t r.1
  have w (k) (g : Enough (singles L i) (singles U i) k) : 4≤k := by
    apply Nat.le_of_not_gt
    intro b
    apply n
    apply settle i (child_pay ih z p h i) g
    have : live L≤1 := by unfold live;split <;> decide
    omega
  have len : (singles L i).length=singlesAt L i := LimeProfile.singles L i
  constructor
  · intro sz
    have g := (levels d).basic _ _ a (small_free (by omega)) 1 (by decide) q
    have k : 4≤D.length+1 := by
      apply w
      unfold Enough at *
      rw [List.length_append,List.length_map] at g
      omega
    omega
  intro pure
  have g := firm a pure q (single_live r.1)
  apply w
  rw [List.length_append,List.length_map] at g
  unfold Enough live
  split <;> omega

theorem absence (d : Nat) : Absence d := by
  induction d with
  | zero =>
    intro A M p _ h
    exact at_zero.basic _ _ p (fun i => Fin.elim0 i) 0 (by decide) (fills_zero h)
  | succ d ih =>
    intro L U p z h
    rcases light_or_all (A:=L) with ⟨i,m,v,hv⟩|r
    · exact no_light ih p z h m hv
    apply Classical.byContradiction
    intro n
    have many : ¬Small L := fun u =>
      n ((stages (d+1)).plain _ _ p (rank_small u) 0 (by decide) (fills_zero h))
    have net : ∃ R, Network L R := read_network (Classical.byContradiction (fun g =>
      n (Hawfinch.strong _ _ _ p g h)))
    exact z ⟨d,L,id,id,base_frame L,p,many,net,
      fun i a => ⟨r i a,no_discount ih p z h (r i a) n⟩⟩

theorem core_of_mixed (h : Mixed A M) (hp : A≠[]) (hn : A.length+M.length≤2^d) :
    Projected A := by
  apply Classical.byContradiction
  intro z
  have g := absence d _ _ (fun x => by have := h x;omega) z (Quartz.fills h)
  simp [Enough,live,hp] at g
  omega

end Ternary.Jay
