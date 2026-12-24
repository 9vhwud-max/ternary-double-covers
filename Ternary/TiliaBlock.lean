import Ternary.JuncoLines

/-! Cliques and their attachment colours. -/
namespace Ternary.Tilia
open Lower Chart FiberPair Junco
set_option maxHeartbeats 5200000
set_option maxRecDepth 4096

open scoped Classical
variable {I J K : Ax} {L M A B : Fam} {i j k l : Nat} {a b c : Z} {x y p q : W}

def Agree (I : Ax) (x y : W) := ∀ i ∈ I, x i = y i
def Live (I : Ax) (L : Fam) := ∀ i ∈ I, Alive L i

structure Block (I : Ax) (L : Fam) (J : Ax) : Prop where
  sub : J ⊆ I
  ne : ∃ i, i ∈ J
  complete : Complete J L
  separate : ∀ i ∈ J, ∀ k ∈ I, k ∉ J → ¬Edge L i k

def Anchor (L : Fam) (J : Ax) (k : Nat) (p : W) (c : Z) :=
  ∀ i ∈ J, Cross L i k (p i) c

theorem component (cl : Closed I L) (hi : i ∈ I) :
    ∃ J, Block I L J ∧ i ∈ J := by
  let J := I.filter fun k => decide (k = i ∨ Edge L i k)
  have mem {k} : k ∈ J ↔ k ∈ I ∧ (k = i ∨ Edge L i k) := by simp [J]
  have ji : i ∈ J := mem.mpr ⟨hi,.inl rfl⟩
  refine ⟨J,⟨fun k hk => (mem.mp hk).1,⟨i,ji⟩,?_,?_⟩,ji⟩
  · intro k hk l hl lk
    obtain ⟨pk,u⟩ := mem.mp hk
    obtain ⟨pl,v⟩ := mem.mp hl
    by_cases ki : k = i
    · subst k;exact v.resolve_left lk
    by_cases li : l = i
    · subst l;exact (u.resolve_left ki).symm
    exact cl hi pk pl (Ne.symm ki) (Ne.symm li) lk.symm (u.resolve_left ki) (v.resolve_left li)
  · intro k hk l pl no e
    apply no
    obtain ⟨pk,u⟩ := mem.mp hk
    have li : l ≠ i := by intro y;subst l;exact no ji
    have kl : k ≠ l := by intro y;subst l;exact no hk
    refine mem.mpr ⟨pl,.inr ?_⟩
    by_cases ki : k = i
    · subst k;exact e
    exact cl pk hi pl ki kl li.symm (u.resolve_left ki).symm e

theorem Block.anchor (g : Block I L J) (hk : k ∈ I) (no : k ∉ J) :
    ∃ p c, Anchor L J k p c := by
  obtain ⟨i,hi⟩ := g.ne
  obtain ⟨a,b,f⟩ := crossed (g.separate i hi k hk no)
  have aux (l) : ∃ v, l ∈ J → Cross L l k v b := by
    by_cases hl : l ∈ J
    · by_cases li : l = i
      · subst l;exact ⟨a,fun _ => f⟩
      obtain ⟨u,v,y⟩ := crossed (g.separate l hl k hk no)
      have eq := (g.complete i hi l hl li).center f y
      subst v;exact ⟨u,fun _ => y⟩
    · exact ⟨0,fun e => (hl e).elim⟩
  exact ⟨fun l => Classical.choose (aux l),b,fun l => Classical.choose_spec (aux l)⟩

theorem centre_eq (p : Alive L i) (g : Cross L i k a b) (f : Cross L i k c v) :
    b = v := by
  obtain ⟨u,x,y⟩ := third a c
  obtain ⟨w,hw,eq⟩ := p u
  exact (g.only hw (by rw [eq];exact x)).symm.trans
    (f.only hw (by rw [eq];exact y))

theorem Anchor.pinned (f : Anchor L J k p a) (hx : x ∈ L) (w : x k ≠ a) :
    Agree J x p :=
  fun i hi => (f i hi).symm.only hx w

theorem Anchor.other (f : Anchor L J k p a) (hx : x ∈ L) (w : ¬Agree J x p) :
    x k = a := Classical.byContradiction fun ne => w (f.pinned hx ne)

end Ternary.Tilia
