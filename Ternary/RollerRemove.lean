import Ternary.RollerCollect

/-! Remove one isolated clique and reduce the packing bound by one. -/
namespace Ternary.Roller
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Wall Elm CometCore Fulmar Greylag Flycatcher Goldcrest Oilbird
open scoped Classical
variable {j : Nat} {L : List (Box j)} {A : List (List (Box j))} {M : List (Box j)}
  {B : List (Box (j+1))} {D : List (Box j)} {V : List (List (Box (j+1)))} {P : List (Box (j+1))}

variable {C W : List (Sheet j)} {E R : List (Sheet (j+1))} {k : Nat}

def Pack (n : Nat) (L : List (Box j)) :=
  ∃ Q : List (Box j), Q ⊆ L ∧ Q.length=n ∧ Q.Pairwise (fun a b => ¬Meet a b)

theorem untie {B0 : List (Box j)} (t : Twice L) (a : Apart B0 D) (g : ∀ x, tally B0 x+tally D x=tally L x) :
    Twice B0 ∧ Twice D := by
  have both (x : Point j) : (tally B0 x=0 ∨ tally B0 x=2) ∧
      (tally D x=0 ∨ tally D x=2) := by
    have := t x
    have := g x
    by_cases p : 0<tally B0 x ∧ 0<tally D x
    · obtain ⟨b,hb,eb⟩ := tally_witness p.1
      obtain ⟨c,hc,ec⟩ := tally_witness p.2
      exact False.elim (a b hb c hc ⟨x,eb,ec⟩)
    omega
  exact ⟨fun x => (both x).1,fun x => (both x).2⟩

theorem remove {n : Nat} (h : ¬Pack (n+1) L) (t : Twice L) (k : ¬Fork L)
    (b) (hb : b∈L) :
    ∃ B D : List (Box j), AllMeet B ∧ Twice B ∧ Twice D ∧ ¬Pack n D ∧ ¬Fork D ∧
      B.length+D.length=L.length ∧ ∀ x, tally B x+tally D x=tally L x := by
  have trans (u) (hu : u∈L) (v) (hv : v∈L) (w) (hw : w∈L)
      (p : Meet u v) (q : Meet v w) : Meet u w :=
    Classical.byContradiction (fun hn => k ⟨u,hu,v,hv,w,hw,p,q,hn⟩)
  let p := fun x => decide (Meet b x)
  let B := L.filter p
  let D := L.filter (fun c => !(p c))
  have left (c) : c∈B ↔ c∈L ∧ Meet b c := by simp [B,p]
  have right (c) : c∈D ↔ c∈L ∧ ¬Meet b c := by simp [D,p]
  obtain ⟨hl,ht⟩ := cut_list L p
  have ad : Apart B D := by
    intro u hu v hv e
    have a := (left _).mp hu
    have d := (right _).mp hv
    exact d.2 (trans b hb u a.1 v d.1 a.2 e)
  obtain ⟨c,d⟩ := untie t ad ht
  refine ⟨B,D,?_,c,d,?_,?_,hl,ht⟩
  · intro u hu v hv
    have x := (left _).mp hu
    have y := (left _).mp hv
    exact trans u x.1 b hb v y.1 (meet_swap x.2) y.2
  · rintro ⟨Q,hq,hn,hp⟩
    apply h
    refine ⟨b::Q,?_,by simp [hn],List.pairwise_cons.mpr ⟨?_,hp⟩⟩
    · intro x hx
      rcases List.mem_cons.mp hx with rfl|u
      · exact hb
      exact ((right x).mp (hq u)).1
    exact fun x hx => ((right x).mp (hq hx)).2
  rintro ⟨a,ha,c,hc,d,hd,m,r,n⟩
  exact k ⟨a,((right _).mp ha).1,c,((right _).mp hc).1,d,((right _).mp hd).1,m,r,n⟩

end Ternary.Roller
