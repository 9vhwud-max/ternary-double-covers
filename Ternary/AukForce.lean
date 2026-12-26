import Ternary.AukSpoke

/-! Local forcing and a prohibition on repeated openings. -/
namespace Ternary.Auk
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

variable {d : Nat} {L : List (Box d)} {b e : Box d} {c : Window d} {I J : List (Fin d)}

open Plover
open Heron Pine


variable {i j k l : Fin d}

/-- Equal two-axis colours yield a witness on a common three-axis section. -/
theorem force (h : Double L) (ij : i≠j) (ik : i≠k) (jk : j≠k)
    (hc : Firm L [i,j,k] c) (li : live L c i=1) (lj : live L c j=1)
    (lk : live L c k=1) (e : colour L c i k=colour L c j k) :
    ∃ v, shares [i,j,k] c v ∧ (Spoke L v i j k ∨ Spoke L v j i k) := by
  obtain ⟨x,hx⟩ := letter li
  obtain ⟨y,hy⟩ := letter lj
  obtain ⟨z,hz⟩ := letter lk
  have hp := bundle h ij ik jk hc
  obtain ⟨fi,fj,fk⟩ := full_base h ij ik jk hp hx hy hz li lj lk
  obtain ⟨t,a,b,ha,hb⟩ := gaps h ij ik jk hp hx hy hz fi fj fk e
  obtain ⟨ra,rb,pa|pb⟩ := hp.pin fi fj fk ha hb
  · exact ⟨_,inside c i j k a y t,.inl (left_spoke h ij ik jk (fk t) ra pa)⟩
  · exact ⟨_,inside c i j k x b t,.inr (right_spoke h ij ik jk (fk t) rb pb)⟩

/-- A second transverse opening forces a star mark or a heavy point. -/
theorem obstruct (h : Double L) (jk : j≠k) (jl : j≠l) (kl : k≠l)
    (u : Door L c j k) (v : Door L c j l) : ¬Firm L [j,k,l] c := by
  intro hc
  have hp := bundle h jk jl kl hc
  obtain ⟨⟨x,hx⟩,⟨y,hy⟩,e,b,hb⟩ := u
  obtain ⟨_,⟨z,hz⟩,_,t,ht⟩ := v
  have q := home hx hy hz
  apply hp.block (y:=y) (z:=z)
  · intro a
    have he := e a
    rw [←q,tile_i,actual h] at he
    omega
  · refine ⟨b,fun a => ?_⟩
    have he := hb a
    rw [←q,tile_j jk,tile_i,actual h] at he
    have hn : half L c j k l a b z ≤ 1 := (hp.top z).bit a b
    omega
  refine ⟨t,fun a => ?_⟩
  have he := ht a
  rw [←q,tile_k jl kl,tile_i,actual h] at he
  have hn : half L c j k l a y t ≤ 1 := (hp.top t).bit a y
  omega

end Ternary.Auk
