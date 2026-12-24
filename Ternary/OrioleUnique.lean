import Ternary.OrioleWalk

/-! Isomorphism of every normal component with a single twisted cycle. -/
namespace Ternary.Oriole
open Lower Chart FiberPair Junco Tilia
set_option maxHeartbeats 5200000
set_option maxRecDepth 4096

variable {I J K : Ax} {L M : Fam} {i j k a : Nat} {x y z : W}

open Cycle

theorem regroup (J : Ax) (s t : Nat → W) :
    (J.flatMap fun j => [s j,t j]).Perm (J.map s ++ J.map t) := by
  induction J with
  | nil => rfl
  | cons j J ih =>
    simp only [List.flatMap_cons,List.cons_append,List.nil_append,List.map_cons]
    refine List.Perm.cons _ ?_
    exact (ih.cons _).trans List.perm_middle.symm

def IsCycle (I : Ax) (L : Fam) :=
  ∃ J : Ax, I.Perm J ∧ ∃ c : Alphabet, GoodColours J c ∧
    (L.map (write c J)).Perm (wide J.length)

theorem normal_cycle (h : Valid I L) (d : I.Nodup) (n : Normal I L) :
    IsCycle I L := by
  obtain ⟨z,s,t,g⟩ := pack h d n
  obtain ⟨a,ha,_⟩ := beyond d [] (by have := n.1;simp;omega)
  obtain ⟨u,v,s,t,p⟩ := orient g ha
  obtain ⟨J,r,k⟩ := p.sorted (p.ordering n.2.1 d h) d
  refine ⟨J,r,label u v,good_perm p.colours r,?_⟩
  have sub : J ⊆ I := fun _ hj => r.mem_iff.mpr hj
  have D := r.nodup_iff.mp d
  have b := p.emit false sub D k
  have w := p.emit true sub D k
  have o := ((p.all d n.2.1).trans (regroup I s t)).trans ((r.map s).append (r.map t))
  refine (o.map _).trans ?_
  rw [List.map_append,List.map_map,List.map_map]
  exact b.append w

theorem IsCycle.equivalent (r : IsCycle I L) : ∃ J : Ax, I.Perm J ∧
    ∃ c : Alphabet, GoodColours J c ∧ ∀ x, freq I L x = tally (wide J.length) (read c J x) := by
  obtain ⟨J,r,c,g,f⟩ := r
  refine ⟨J,r,c,g,?_⟩
  intro x
  rw [freq_perm r,←write_freq g]
  exact total_perm f (fun b => hit b (read c J x))

theorem maximal (h : Valid I L) (d : I.Nodup) (w : 9 ≤ I.length)
    (m : 2 * I.length ≤ L.length) : IsCycle I L := by
  apply normal_cycle h d
  have p : 0 < L.length := by omega
  have g : Live I L := by
    apply Classical.byContradiction;intro no
    obtain ⟨j,hj,_,r⟩ := dark h d no
    have x := (spectrum (r.rest h d hj) (d.erase j) p).size_upper
    rw [List.length_erase_of_mem hj] at x;omega
  by_cases ok : Complete I L
  · obtain ⟨a,ha,_⟩ := beyond d [] (by simp;omega)
    rcases (classify h d).2 a ha (by omega) (ok a ha) with z|z
    · exact z
    · have := z.1;omega
  obtain ⟨J,K,A,B,x,y,e⟩ := split_exists (transitive h d) g ok
  have q := (spectrum (e.valid d h) (e.nodup d).1 (by simp)).size_upper
  have r := (spectrum (e.flip.valid d h) (e.nodup d).2.1 (by simp)).size_upper
  have u := e.axes.length_eq;have v := e.words.length_eq
  have a := e.first; have b := e.second
  simp only [List.length_cons,List.length_append] at q r u v
  omega

end Ternary.Oriole
