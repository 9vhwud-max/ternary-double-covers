import Ternary.EmutailRotate

/-! Multiplicity restrictions by removing two sides. -/
namespace Ternary.Emutail
open Cycle Lift
set_option maxHeartbeats 6600000
set_option maxRecDepth 6606

open Rustywing Amberwing Greenbrow Nightbird
variable {d : Nat} {L : List Tile} {b : Tile}

theorem take_two (s : Symmetric L) (k : b∈L)
    {a t : Side} (v : 0 < b.count a) (w : 0 < b.count t) (f : a≠t) :
    ∃ z, a::t::z ∈ L ∧ b.Perm (a::t::z) := by
  have p := List.perm_cons_erase (List.count_pos_iff.mp v)
  have m : t∈b.erase a :=
    (List.mem_cons.mp (p.mem_iff.mp (List.count_pos_iff.mp w))).resolve_left (Ne.symm f)
  have q := p.trans ((List.perm_cons_erase m).cons a)
  exact ⟨_,by_hist s k q,q⟩

theorem single_copy (h : Exact d L) (s : Symmetric L) (k : b∈L)
    {a t : Side} (v : 0 < b.count a) (w : 0 < b.count t) (f : a≠t)
    {i : Hue} (p : a.hit i=1) (q : t.hit i=1) : b.count a ≤ 1 := by
  obtain ⟨z,u,r⟩ := take_two s k v w f
  have y : a∉z := by
    intro g
    have l := by_hist s u (((List.perm_cons_erase g).cons t).cons a)
    exact f (collision h s l p q p)
  have t0 := List.count_eq_zero_of_not_mem y
  rw [r.count_eq a]
  simp [Ne.symm f,t0]

theorem third_side (h : Exact d L) (s : Symmetric L) (k : b∈L)
    {a t c : Side} (v : 0 < b.count a) (w : 0 < b.count t)
    (f : a≠t) (m : c≠a) (n : c≠t)
    {i : Hue} (p : a.hit i=1) (q : t.hit i=1) (g : c.hit i=1) :
    b.count c = 0 := by
  obtain ⟨z,u,r⟩ := take_two s k v w f
  apply List.count_eq_zero_of_not_mem
  intro bmem
  have w' := r.mem_iff.mp bmem
  simp only [List.mem_cons,m,n,false_or] at w'
  have l := by_hist s u (((List.perm_cons_erase w').cons t).cons a)
  exact f (collision h s l p q g)

end Ternary.Emutail
