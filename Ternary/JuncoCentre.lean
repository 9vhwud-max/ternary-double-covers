import Ternary.JuncoPair

/-! The small colours have disjoint pairs; dropping one exposes another normal profile. -/
namespace Ternary.Junco
open Lower Chart FiberPair
set_option maxHeartbeats 5200000
set_option maxRecDepth 4096

variable {I J : Ax} {L M : Fam} {i j k l : Nat} {a b c : Z} {x y : W}

def Centres (I : Ax) (L : Fam) (z : W) := ∀ i ∈ I, size L i (z i) = 2

theorem Normal.centres (p : Normal I L) : ∃ z, Centres I L z := by
  have aux (i : Nat) : ∃ a, i ∈ I → size L i a = 2 := by
    by_cases hi : i ∈ I
    · obtain ⟨a,u,_⟩ := p.2.2 i hi;exact ⟨a,fun _ => u⟩
    · exact ⟨0,fun e => (hi e).elim⟩
  exact ⟨fun i => Classical.choose (aux i),fun i => Classical.choose_spec (aux i)⟩

theorem Normal.survives (s : Normal I L) (h : Valid I L) (d : I.Nodup)
    (n : 4 ≤ I.length) (g : Children I L) (hi : i ∈ I) (hk : k ∈ I)
    (ki : k ≠ i) (p : size L i a = 2) (q : size L k b = 2) :
    PairAt (I.erase k) (cut L k b) i a ∧ Normal (I.erase k) (cut L k b) := by
  have pair := ((Shape.complete (.inl s)) i hi).pair h d hi p
  obtain ⟨v,r,_⟩ := pair.retain hk ki
  have u := erase_in ki.symm hi
  have len := List.length_erase_of_mem hk
  have st := r.star (h.slice d hk v) (d.erase _) (by omega) u
  have t := ((g k hk v).2 i u (by omega) st).normal u r.size_eq
  have z : v = b := by
    apply Classical.byContradiction;intro eq
    have := s.unique n hk q eq
    have := len_cut L k v;have := t.2.1;have := s.2.1;omega
  subst v
  exact ⟨r,t⟩

variable {z : W}

theorem Centres.inherit (P : Centres I L z) (s : Normal I L) (h : Valid I L)
    (d : I.Nodup) (n : 4 ≤ I.length) (g : Children I L) (hk : k ∈ I) :
    Normal (I.erase k) (cut L k (z k)) ∧ Centres (I.erase k) (cut L k (z k)) z := by
  obtain ⟨j,hj,e⟩ := beyond d [k] (by simp;omega)
  have jk : j ≠ k := by simpa using e
  refine ⟨(s.survives h d n g hj hk jk.symm (P _ hj) (P _ hk)).2,?_⟩
  intro i hi
  have u := List.mem_of_mem_erase hi
  exact (s.survives h d n g u hk (erase_ne d hi).symm (P _ u) (P _ hk)).1.size_eq

theorem Centres.disjoint (P : Centres I L z) (s : Normal I L) (h : Valid I L)
    (d : I.Nodup) (n : 4 ≤ I.length) (g : Children I L) (hk : k ∈ I)
    (hi : i ∈ I) (ik : i ≠ k) (hx : x ∈ L) (xi : x i = z i) : x k ≠ z k := by
  have a := (P.inherit s h d n g hk).2 i (erase_in ik hi)
  have y := P i hi
  rw [size,part_cut] at a
  have v := len_cut (part L i (z i)) k (z k)
  unfold size at y v
  have eq : part (part L i (z i)) k (z k) = [] := List.length_eq_zero_iff.mp (by omega)
  intro xk
  have w : x ∈ part (part L i (z i)) k (z k) := mem_part.mpr ⟨mem_part.mpr ⟨hx,xi⟩,xk⟩
  rw [eq] at w;contradiction

theorem Centres.keep (P : Centres I L z) (s : Normal I L) (h : Valid I L)
    (d : I.Nodup) (n : 4 ≤ I.length) (g : Children I L) (hk : k ∈ I)
    (hi : i ∈ I) (ik : i ≠ k) (v : Z) (e : v ≠ z k) :
    size (cut L k v) i (z i) = 1 := by
  have pair := ((Shape.complete (.inl s)) i hi).pair h d hi (P i hi)
  obtain ⟨t,_,f⟩ := pair.retain hk ik.symm
  apply f
  intro w;subst t
  have eq := f (z k) e.symm
  have y := (P.inherit s h d n g hk).2 i (erase_in ik hi)
  omega

end Ternary.Junco
