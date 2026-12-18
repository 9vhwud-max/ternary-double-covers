import Ternary.IsoDefs

/-! The equivalence relation is on lists of actual boxes. Occurrences
may be reordered; coordinates and letters may only be permuted. -/
namespace Ternary.Label
open S3

theorem identity_act (i : Fin 3) : act abc i = i := by revert i; decide

theorem identity_letter (a : Side) : letter abc a = a := by
  cases a <;> simp [letter, identity_act]

private theorem letter_comp (s t : S3) (a : Side) :
    letter (comp s t) a = letter s (letter t a) := by cases a <;> simp [letter,act_comp]

private theorem letter_inv (s : S3) (a : Side) :
    letter (inv s) (letter s a) = a := by cases a <;> simp [letter,inv_act]

theorem Move.side (m : Move) (b : Box 4) (i : Fin 4) :
    entry (m.box b) i = letter (m.u i) (entry b (m.p i)) := by
  rcases (show i=0 ∨ i=1 ∨ i=2 ∨ i=3 by omega) with rfl|rfl|rfl|rfl <;> rfl

private theorem ext4 (a b : Box 4) (h : ∀ i, entry a i = entry b i) : a=b := by
  rcases a with ⟨a,z,c,d,⟨⟩⟩
  rcases b with ⟨e,f,g,k,⟨⟩⟩
  have e0 := h 0
  have e1 := h 1
  have e2 := h 2
  have e3 := h 3
  simp [entry] at e0 e1 e2 e3
  rw [e0,e1,e2,e3]

def Move.identity : Move := ⟨id,id,fun _ => rfl,fun _ => rfl,fun _ => abc⟩

def Move.after (n m : Move) : Move where
  p i := m.p (n.p i)
  q i := n.q (m.q i)
  left i := by rw [m.left,n.left]
  right i := by rw [n.right,m.right]
  u i := comp (n.u i) (m.u (n.p i))

def Move.reverse (m : Move) : Move :=
  ⟨m.q,m.p,m.right,m.left,fun i => inv (m.u (m.q i))⟩

theorem Move.undo (m : Move) (b : Box 4) : m.reverse.box (m.box b) = b := by
  apply ext4; intro i
  rw [side,side]
  simp only [reverse,m.right,letter_inv]

theorem Move.do_after (n m : Move) : n.box ∘ m.box = (n.after m).box := by
  funext b; apply ext4; intro i
  simp only [Function.comp_apply,side,after,letter_comp]

theorem Move.do_id : Move.identity.box = id := by
  funext b; apply ext4; intro i
  rw [side]; exact identity_letter _

variable {A B C : List (Box 4)}

theorem Iso.of_perm (h : A.Perm B) : Iso A B :=
  ⟨Move.identity,by rw [Move.do_id,List.map_id]; exact h⟩

theorem Iso.refl (A : List (Box 4)) : Iso A A := Iso.of_perm (List.Perm.refl _)

theorem Iso.trans (h : Iso A B) (k : Iso B C) : Iso A C := by
  obtain ⟨m,hm⟩ := h
  obtain ⟨n,hn⟩ := k
  have e := (hm.map n.box).trans hn
  rw [List.map_map,Move.do_after] at e
  exact ⟨_,e⟩

theorem Iso.symm (h : Iso A B) : Iso B A := by
  obtain ⟨m,hm⟩ := h
  have e := hm.symm.map m.reverse.box
  rw [List.map_map,show m.reverse.box ∘ m.box = id by funext b; exact m.undo b,List.map_id] at e
  exact ⟨_,e⟩

theorem iso_equivalence : Equivalence Iso :=
  ⟨Iso.refl,fun h => h.symm,fun h k => h.trans k⟩

private def recolour (s t : S3) : Move :=
  { Move.identity with u := fun i => if i=2 then s else if i=3 then t else abc }

private theorem paint (s t : S3) (c : Colour) :
    (standard c).map (recolour s t).box = family (act s) (act t) c := by
  let ht (f g : Fin 3 → Fin 3) (u : Fin 3 × Fin 3) :=
    thin (u.1, diagonal f g u.2)
  let pts : List (Fin 3 × Fin 3) := [(0,0),(1,0),(2,0),(0,1),(1,1),(2,1),(0,2),(1,2),(2,2)]
  let a (f g : Fin 3 → Fin 3) (u : S3) := thick (c u, permuted f g u)
  let b (f g : Fin 3 → Fin 3) (u : S3) := full (c u, permuted f g u)
  let m := recolour s t
  change (pts.map (ht id id) ++ (perms.map (a id id) ++ perms.map (b id id))).map m.box =
    pts.map (ht (act s) (act t)) ++ (perms.map (a (act s) (act t)) ++ perms.map (b (act s) (act t)))
  have et : m.box ∘ ht id id = ht (act s) (act t) := by
    funext u
    change thin (act abc u.1, act abc u.2, act s u.2, act t u.2, ()) = _
    rw [identity_act,identity_act]; rfl
  have ea : m.box ∘ a id id = a (act s) (act t) := by
    funext u
    change thick (act abc (c u), act abc (act u 0), act s (act u 1), act t (act u 2), ()) = _
    rw [identity_act,identity_act]; rfl
  have eb : m.box ∘ b id id = b (act s) (act t) := by
    funext u
    change full (act abc (c u), act abc (act u 0), act s (act u 1), act t (act u 2), ()) = _
    rw [identity_act,identity_act]; rfl
  rw [List.map_append,List.map_append,List.map_map,List.map_map,List.map_map,et,ea,eb]

theorem standard_iso (f g : Fin 3 → Fin 3) (hf : ∀ i j, f i = f j → i = j)
    (hg : ∀ i j, g i = g j → i = j) (c : Colour) : Iso (standard c) (family f g c) := by
  obtain ⟨s,rfl⟩ := as_perm f hf
  obtain ⟨t,rfl⟩ := as_perm g hg
  exact ⟨recolour s t,by rw [paint]⟩

end Ternary.Label
