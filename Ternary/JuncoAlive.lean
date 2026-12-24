import Ternary.JuncoEdge

/-! An edge survives every non-killing cut at an unrelated column. -/
namespace Ternary.Junco
open Lower Chart FiberPair
set_option maxHeartbeats 5200000
set_option maxRecDepth 4096

variable {I J : Ax} {L M : Fam} {i j k l : Nat} {a b c : Z} {x y : W}

theorem alive (h : Valid I L) (d : I.Nodup) (hi : i ∈ I)
    (hx : x ∈ L) (hy : y ∈ L) (ne : x i ≠ y i) : Alive L i := by
  obtain ⟨w,u,v⟩ := common (I.erase i) x y
  have p := inside (L:=part L i (x i)) (mem_part.mpr ⟨hx,rfl⟩) (I.erase i) w
  have q := inside (L:=part L i (y i)) (mem_part.mpr ⟨hy,rfl⟩) (I.erase i) w
  rw [u] at p;rw [v] at q
  have hp := size_cap h d hi w
  dsimp only at hp
  have g : ∀ t : Z, 1 ≤ freq (I.erase i) (part L i t) w := by
    have dig (v : Z) : v=0 ∨ v=1 ∨ v=2 := by revert v;decide
    intro t
    rcases dig (x i) with e|e|e <;> rcases dig (y i) with f|f|f <;>
      rw [e] at p ne <;> rw [f] at q ne <;>
      rcases dig t with rfl|rfl|rfl <;> first | exact False.elim (ne rfl) | omega
  intro t
  have e : part L i t ≠ [] := by
    intro z;have a := g t;rw [z] at a;exact Nat.not_succ_le_zero _ a
  obtain ⟨w,hw⟩ := List.exists_mem_of_ne_nil _ e
  exact ⟨w,mem_part.mp hw⟩

theorem alive_of_avoid (h : Valid I L) (d : I.Nodup) (hi : i ∈ I)
    (g : ∀ u : Z, ∃ w ∈ L, w i ≠ u) : Alive L i := by
  obtain ⟨x,hx,_⟩ := g 0
  obtain ⟨y,hy,e⟩ := g (x i)
  exact alive h d hi hy hx e

theorem Edge.aliveCut (e : Edge L i j) (h : Valid I L) (d : I.Nodup)
    (hi : i ∈ I) (hj : j ∈ I) (ij : i ≠ j) (v : Z) :
    Alive (cut L j v) i := by
  refine alive_of_avoid (h.slice d hj v) (d.erase _) (erase_in ij hi) fun u => ?_
  obtain ⟨x,hx,a,b⟩ := e u v
  exact ⟨x,mem_cut.mpr ⟨hx,b⟩,a⟩

theorem Edge.varies (e : Edge L i j) (h : Valid I L) (d : I.Nodup)
    (hi : i ∈ I) (hj : j ∈ I) (ij : i ≠ j) (u v : Z) :
    ∃ w ∈ L, w i = u ∧ w j ≠ v := by
  obtain ⟨x,hx,a⟩ := e.aliveCut h d hi hj ij v u
  obtain ⟨hx,b⟩ := mem_cut.mp hx
  exact ⟨x,hx,a,b⟩

theorem Edge.wide (e : Edge L i j) (h : Valid I L) (d : I.Nodup)
    (hi : i ∈ I) (hj : j ∈ I) (ij : i ≠ j) (u : Z) :
    2 ≤ size L i u := by
  obtain ⟨x,hx,a,_⟩ := e.varies h d hi hj ij u 0
  obtain ⟨y,hy,b,t⟩ := e.varies h d hi hj ij u (x j)
  have p := (mem_part (i:=i) (a:=u)).mpr ⟨hx,a⟩
  have q := (mem_part (i:=i) (a:=u)).mpr ⟨hy,b⟩
  unfold size
  cases w : part L i u with
  | nil => rw [w] at p; contradiction
  | cons z l =>
    rw [w] at p q
    cases l with
    | nil => rw [List.mem_singleton.mp p,List.mem_singleton.mp q] at t;contradiction
    | cons => simp

theorem Edge.save (e : Edge L i j) (h : Valid I L) (d : I.Nodup)
    (hi : i ∈ I) (hj : j ∈ I) (ij : i ≠ j)
    (p : Cross L i k a b) (g : c ≠ b) : Edge (cut L k c) i j := by
  intro u v
  obtain ⟨s,f,r⟩ := third a u
  obtain ⟨x,hx,y,z⟩ := e.varies h d hi hj ij s v
  exact ⟨x,mem_cut.mpr ⟨hx,by rw [p.only hx (y ▸ f)];exact g.symm⟩,
    by rw [y];exact r,z⟩

end Ternary.Junco
