import Ternary.SpoonbillFormula

/-! A two-colour bound on all hit occurrences. -/
namespace Ternary.Spoonbill
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open scoped Classical
open Peafowl Razorbill
variable {α : Type} {S : Tile α → Prop} {D : Base α} {T : α → α → Bool} {J K : Mask α}
variable {a b c d e i j k l : α} {u v w : Tile α}

/-- A hit is coloured by the complement of the endpoint bit or the parity on its blank set. -/
def Assign (D : Base α) (T : α → α → Bool) (x w : Tile α) (t : Bool) : Prop :=
  w = endpt (!t) ∨ ∃ J, keep D T J = true ∧ J ≠ empty α ∧
    w = tileAt D T J ∧ orth D J (target x) = t

variable {x : Tile α}

theorem marked (m : w ∈ liftList D T) (x : Tile α) : ∃ t, Assign D T x w t := by
  rcases listed _ _ m with g|⟨J,k,f⟩
  · exact ⟨false,.inl g⟩
  by_cases e : J = empty α
  · rw [e,tile_empty] at f
    exact ⟨true,.inl f⟩
  · exact ⟨_,.inr ⟨J,k,e,f,rfl⟩⟩

theorem clash (h : Tournament T) {t : Bool} (k : keep D T J = true) (n : J ≠ empty α)
    (v : Meets (tileAt D T J) x) (e : orth D J (target x) = t)
    (u : Meets (endpt (!t)) x) : False := by
  have p := e.symm.trans (constant h k n v u)
  cases t <;> contradiction

theorem distinguish (h : Tournament T) (s : Safe T (Ink x)) {t : Bool}
    (a : Assign D T x u t) (b : Assign D T x v t) (p : Meets u x) (q : Meets v x) :
    u = v := by
  rcases a with rfl|⟨J,k,n,rfl,e⟩ <;> rcases b with rfl|⟨K,g,m,rfl,f⟩
  · rfl
  · exact False.elim (clash h g m q f p)
  · exact False.elim (clash h k n p e q)
  · rw [same h s k g n m p q (e.trans f.symm)]

theorem two_classes {β : Type} (A : List β) (p : β → Bool → Prop) (nd : A.Nodup)
    (all : ∀ a ∈ A, ∃ t, p a t)
    (inj : ∀ a ∈ A, ∀ b ∈ A, ∀ t, p a t → p b t → a = b) : A.length ≤ 2 := by
  match A with
  | [] | [_] | [_,_] => simp
  | a::b::c::L =>
    obtain ⟨x,u⟩ := all a (by simp)
    obtain ⟨y,v⟩ := all b (by simp)
    obtain ⟨z,w⟩ := all c (by simp)
    have g : a = b ∨ a = c ∨ b = c := by
      by_cases s : y = x
      · subst y; exact .inl (inj _ (by simp) _ (by simp) _ u v)
      by_cases t : z = x
      · subst z; exact .inr (.inl (inj _ (by simp) _ (by simp) _ u w))
      have e : z = y := by cases x <;> cases y <;> cases z <;> simp_all
      subst z; exact .inr (.inr (inj _ (by simp) _ (by simp) _ v w))
    simp at nd
    rcases g with e|e|e <;> simp_all

theorem cap [Nonempty α] (D : Base α) (h : Tournament T) (s : Safe T (Ink x)) :
    (sectionAt (liftList D T) x).length ≤ 2 := by
  apply two_classes _ (Assign D T x) ((simple D T).filter _)
  · exact fun _ m => marked (mem_section.mp m).1 x
  · exact fun _ a _ b _ p q => distinguish h s p q (mem_section.mp a).2 (mem_section.mp b).2

end Ternary.Spoonbill
