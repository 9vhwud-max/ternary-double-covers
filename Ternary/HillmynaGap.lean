import Ternary.HillmynaDebit

/-! A gap at surplus one through five ordinary labels. -/
namespace Ternary.Hillmyna
open Lower Chart
set_option maxHeartbeats 2720000
set_option maxRecDepth 4096

open Wall Elm CometCore Fulmar Greylag Flycatcher Goldcrest Coot Sungrebe Sparrowhawk Robinchat Pomarine Turnicid Petronia
variable {d : Nat} {L M : List (Box d)} {B P : List (Box (d+1))}
  {A : List (List (Box d))} {V : List (List (Box (d+1)))}
  {R T : List (Sheet d)} {Q S : List (Sheet (d+1))}
variable {x y : Nat} {e f : Sheet d}
variable {b c : Box d}
open scoped Classical

theorem gain (hs : Even L) (hd : Uses L T) (ht : Filled [L] M [])
    (hk : T.length≤5) (hm : Many L) : 2^d+2≤L.length+M.length := by
  cases d with
  | zero => exact False.elim (hm ⟨(),fun _ _ => trivial⟩)
  | succ d =>
    rcases pivot hs hd with ho|⟨r,hr,ho,hp,hl,hc⟩
    · exact separate ho hd ht hk hm
    have he := five_conflict (even_move r hs) (turn r hd)
      (rotated r hr ht) ho hp hl hc (by simpa using hk)
    simpa using he

/-- With at most five labels, the first unit of surplus forces
a single label; the second is compulsory as soon as labels differ. -/
theorem two_units (h : DawnMix.Mixed L M) (hd : Uses L T) (hk : T.length≤5)
    (hm : Many L) : 2^d+2≤L.length+M.length := by
  have hs := even (mixed_even h)
  have ht : DawnMix.Mixed [L].flatten M := by simpa using h
  exact gain hs hd (mixed_filled ht (solo hs)) hk hm

theorem first_five (h : DawnMix.Mixed L M) (hd : Uses L T) (hk : T.length≤5)
    (hn : L.length+M.length≤2^d+1) :
    (∃ e, Uses L [e]) ∧ L.length≤Hillstar.rate d ∧
    (2≤d → 2*d≤L.length → Pure L ∧ L.length=2*d) := by
  have hm : ¬Many L := fun h' => by have := two_units h hd hk h';omega
  obtain ⟨e,he⟩ := Classical.byContradiction (p:=∃ e : Sheet d, ∀ b∈L, Matches e b) hm
  have hh : Uses L [e] := fun _ hb => ⟨e,List.mem_cons_self,he _ hb⟩
  exact ⟨⟨e,hh⟩,sharp_first h hh (by simp) hn⟩

end Ternary.Hillmyna
