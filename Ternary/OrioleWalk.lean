import Ternary.OrioleAlphabet

/-! Recover the two one-flip branches of the twisted walk. -/
namespace Ternary.Oriole
open Lower Chart FiberPair Junco Tilia
set_option maxHeartbeats 5200000
set_option maxRecDepth 4096

variable {I J K : Ax} {L M : Fam} {i j k a : Nat} {x y z : W}

open Cycle

variable {s t : Nat → W} {u v : W} {c : Alphabet}

def walk (s t : Nat → W) (b : Bool) := if b then t else s

theorem Frame.mark (p : Frame I L a z u v s t) (hi : i ∈ I) (b : Bool) :
    label u v i (walk s t b i i) = 2 := by
  have ⟨x,y,_⟩ := p.tri i hi
  cases b <;> simp [label,walk,(p.first hi).2,(p.second hi).2,x.symm,y.symm]

theorem Frame.col (p : Frame I L a z u v s t) (hi : i ∈ I) (hj : j ∈ I)
    (ne : j ≠ i) (l : s i j = u j) (r : s j i = v i) (b : Bool) :
    label u v j (walk s t b i j) = digit b ∧
    label u v i (walk s t b j i) = digit (!b) := by
  have f := (p.tri i hi).2.2
  have g := (p.tri j hj).2.2
  have x := ((p.offdiag hi hj ne).resolve_right (fun e => g (l.symm.trans e.1))).2
  have y := ((p.offdiag hj hi ne.symm).resolve_left (fun e => f (e.1.symm.trans r))).2
  cases b <;> simp [label,walk,digit,x,y,l,r,f.symm,g.symm]

theorem flat {b : Bool} (e : ∀ j ∈ J, c j (x j) = digit b) :
    [write c J x] = solid (stay (!b)) J.length := by
  induction J with
  | nil => rfl
  | cons j K ih =>
    have u := ih (fun i hi => e i (List.mem_cons_of_mem _ hi))
    change _ = solid (stay (!b)) (K.length+1)
    rw [solid,←u,write,e j List.mem_cons_self]
    simp [stay];rfl

theorem Frame.emit (p : Frame I L a z u v s t) (b : Bool) (sub : J ⊆ I)
    (nd : J.Nodup) (ord : Ordered J s u v) :
    (J.map fun i => write (label u v) J (walk s t b i)).Perm
      (Cycle.single true b J.length) := by
  induction J with
  | nil => exact .refl _
  | cons i J ih =>
    obtain ⟨no,d⟩ := List.nodup_cons.mp nd
    obtain ⟨g,h⟩ := List.pairwise_cons.mp ord
    have r : J ⊆ I := fun _ hj => sub (List.mem_cons_of_mem _ hj)
    have hi : i ∈ I := sub List.mem_cons_self
    have a (j) (hj : j ∈ J) := p.col hi (r hj) (by intro e;subst j;contradiction)
      (g j hj).1 (g j hj).2 b
    have base := flat (x:=walk s t b i) (c:=label u v) (J:=J) (b:=b)
      (fun j hj => (a j hj).1)
    have w := (ih r d h).map (fun k => ((stay b,k) : Box (J.length+1)))
    rw [List.map_map] at w
    change List.Perm _ (Cycle.single true b (J.length+1))
    rw [List.map_cons,Cycle.single,ite_eq_left rfl]
    apply List.Perm.trans _ List.perm_append_comm
    rw [←base]
    have one : write (label u v) (i::J) (walk s t b i) =
        ((.omitOne 2,write (label u v) J (walk s t b i)) : Box (J.length+1)) := by
      rw [write,p.mark hi b]
    rw [one]
    refine List.Perm.cons _ ?_
    refine List.Perm.trans (List.Perm.of_eq ?_) w
    apply List.map_congr_left
    intro j hj
    simp [write,stay,(a j hj).2]; rfl

end Ternary.Oriole
