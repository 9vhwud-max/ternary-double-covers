import Ternary.KeaOff

/-! Rigidity of a balanced triple, with singleton and pair sides allowed. -/
namespace Ternary.Kea
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Active DawnMix HaloAxis HaloLiftAxis SupportCode
open Active.Refine Active.Refine.Foot.Offset.Carrier
open KiteCore KiteFace Quartz Greylag Hoopoe Jackdaw Hawfinch Icterine Jay
variable {d : Nat} {A M : List (Box d)} {L U : List (Box (d+1))}
  {i : Fin (d+1)} {j k : Fin d}


theorem flat_eq {a b c : Box d} (u : axis a j=axis b j) (v : axis a j=axis c j) :
    Flat [a,b,c] j := by
  intro x hx y hy
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx hy
  rcases hx with rfl|rfl|rfl <;> rcases hy with rfl|rfl|rfl <;> grind

theorem short_flat (p : FlareCut.Balanced A) (t : A.length≤2) (j : Fin d) :
    Flat A j := by
  intro b hb c hc
  rw [twin p t hb hc]

theorem varying_three (p : FlareCut.Balanced A) (t : A.length≤3) (g : ¬Flat A j)
    (z : k≠j) : Flat A k := by
  cases d with
  | zero => exact Fin.elim0 j
  | succ d =>
    match A with
    | [] | [_] | [_,_] => exact (g (short_flat p (by simp) _)).elim
    | a::b::c::V =>
      have hn : V=[] := List.length_eq_zero_iff.mp (by simp only [List.length_cons] at t;omega)
      subst V
      have e := equation p j
      by_cases x : axis a j=axis b j
      · by_cases y : axis a j=axis c j
        · exact (g (flat_eq x y)).elim
        obtain ⟨m,n⟩ := fixed_off (swap_right e) y z
        exact flat_eq n m
      obtain ⟨m,n⟩ := fixed_off e x z
      exact flat_eq m n

theorem not_flat (t : Tri A j) : ¬Flat A j := by
  intro g
  obtain ⟨a,ha,e⟩ := t 0
  obtain ⟨b,hb,f⟩ := t 1
  have := g _ ha _ hb
  rw [e,f] at this
  contradiction

theorem paired_three (s : A.length≤3) (t : Tri A j) : Paired A j := by
  intro b hb
  obtain ⟨a,ha,e⟩ := t 0
  obtain ⟨u,hu,f⟩ := t 1
  obtain ⟨w,hw,g⟩ := t 2
  apply Classical.byContradiction
  intro no
  have nb (x : Fin 3) : axis b j≠.omitOne x := fun h => no ⟨x,h⟩
  have p : [a,u,w,b].Nodup := by
    simp only [List.nodup_cons,List.mem_cons,List.nodup_nil,
      List.not_mem_nil,not_false_eq_true,and_true,not_or]
    have := nb 0;have := nb 1;have := nb 2
    grind
  have h : [a,u,w,b]⊆A := by
    intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl|rfl|rfl <;> assumption
  have hz := p.length_le_of_subset h
  change 4≤_ at hz
  omega

end Ternary.Kea
