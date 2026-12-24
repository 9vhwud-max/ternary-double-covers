import Ternary.JuncoSection

/-! The two column profiles; either profile alone forces a complete interaction graph. -/
namespace Ternary.Junco
open Lower Chart FiberPair
set_option maxHeartbeats 5200000
set_option maxRecDepth 4096

variable {I J : Ax} {L M : Fam} {i j k l : Nat} {a b c : Z} {x y : W}

def Normal (I : Ax) (L : Fam) :=
  3 ≤ I.length ∧ L.length = 2*I.length ∧
  ∀ i ∈ I, ∃ a, size L i a = 2 ∧ ∀ b, b ≠ a → size L i b + 1 = I.length

def Nine (I : Ax) (L : Fam) :=
  I.length = 4 ∧ L.length = 9 ∧ ∀ i ∈ I, ∀ a, size L i a = 3

def Shape (I : Ax) (L : Fam) := Normal I L ∨ Nine I L

def Main (I : Ax) (L : Fam) :=
  ∀ i ∈ I, 2 ≤ I.length → Star I L i → Shape I L

def Good (I : Ax) (L : Fam) := Closed I L ∧ Main I L

def Children (I : Ax) (L : Fam) :=
  ∀ j ∈ I, ∀ a, Good (I.erase j) (cut L j a)

theorem Cross.cards (p : Cross L i j a b) : L.length ≤ size L i a + size L j b := by
  have sub : (cut L i a).Sublist (part L j b) := by
    have e : part (cut L i a) j b = cut L i a := by
      apply List.filter_eq_self.mpr
      intro x hx
      obtain ⟨hl,v⟩ := mem_cut.mp hx
      exact beq_iff_eq.mpr (p.only hl v)
    rw [part_cut] at e
    exact e ▸ List.filter_sublist (p:=fun w : W => !(w i == a)) (l:=part L j b)
  have e := len_cut L i a
  have u : (cut L i a).length ≤ size L j b := sub.length_le
  omega

theorem Shape.small (s : Shape I L) (hi : i ∈ I) (v : Z) :
    2 ≤ size L i v ∧ 2 * size L i v < L.length := by
  rcases s with ⟨p,q,r⟩|⟨_,q,r⟩
  · obtain ⟨a,e,f⟩ := r i hi
    by_cases ne : v = a
    · subst v;omega
    · have := f v ne;omega
  · rw [q,r i hi];decide

theorem Shape.complete (s : Shape I L) : Complete I L := by
  intro i hi j hj _
  apply Classical.byContradiction;intro h
  obtain ⟨a,b,c⟩ := crossed h
  have := (s.small hi a).2
  have := (s.small hj b).2
  have := c.cards
  omega

theorem Shape.normal (s : Shape I L) (hi : i ∈ I) (u : size L i a = 2) :
    Normal I L := by
  rcases s with g|⟨_,_,e⟩
  · exact g
  · have := e i hi a;omega

theorem Normal.unique (s : Normal I L) (n : 4 ≤ I.length) (hi : i ∈ I)
    (u : size L i a = 2) {v : Z} (e : v ≠ a) : size L i v + 1 = I.length := by
  obtain ⟨t,_,f⟩ := s.2.2 i hi
  by_cases r : a = t
  · subst t;exact f v e
  · have := f a r;omega

theorem Children.closed (g : Children I L) :
    ∀ j ∈ I, ∀ a, Closed (I.erase j) (cut L j a) :=
  fun j hj a => (g j hj a).1

theorem finish (h : Valid I L) (d : I.Nodup) (g : Children I L) (m : Main I L) :
    Good I L :=
  ⟨extend_closed h d g.closed (fun i hi n st => (m i hi n st).complete),m⟩

theorem cap_three (h : Valid I L) (d : I.Nodup) (n : I.length = 3) :
    L.length ≤ 6 := by
  have := class3 h d n;unfold Good3 at this;omega

theorem shape_three (h : Valid I L) (d : I.Nodup) (n : I.length = 3)
    (m : L.length = 6) : Normal I L := by
  refine ⟨by omega,by omega,?_⟩
  intro i hi
  have g (a : Z) : 2 ≤ size L i a := by
    have := class2 (h.slice d hi a) (d.erase _) (by rw [List.length_erase_of_mem hi,n])
    have := len_cut L i a;unfold Good2 at *;omega
  have u (a : Z) : size L i a = 2 := by
    obtain ⟨b,c,hb,hc,bc⟩ := twoOthers a
    have e := len3 L i
    rw [sum_order hb.symm hc.symm bc] at e
    have := g a;have := g b;have := g c;omega
  exact ⟨0,u _,fun b _ => by rw [u,n]⟩

theorem shape_four (h : Valid I L) (d : I.Nodup) (n : I.length = 4)
    (m : 8 ≤ L.length) : Shape I L := by
  have c := class4 h d n
  have le : L.length ≤ 9 := by unfold Good4 at c;omega
  by_cases u : L.length = 9
  · exact .inr ⟨n,u,fun i hi => four9 h d n u hi⟩
  have e : L.length = 8 := by omega
  refine .inl ⟨by omega,by omega,?_⟩
  intro i hi
  have s := (four8 h d n e hi).2.1
  have q := len3 L i
  obtain ⟨a,b,c,ab,ac,bc,x,y⟩ := order3 (size L i)
  rw [sum_order ab ac bc] at q
  have := s a;have := s b;have := s c
  refine ⟨a,by omega,?_⟩
  intro t ta
  rcases (exhaust ab ac bc t).resolve_left ta with rfl|rfl <;> omega

end Ternary.Junco
