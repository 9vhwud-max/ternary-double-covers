import Ternary.SpoonbillWall

/-! The two possible shapes and their internal parities. -/
namespace Ternary.Spoonbill
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open scoped Classical
open Peafowl Razorbill
variable {α : Type} {S : Tile α → Prop} {D : Base α} {T : α → α → Bool} {J K : Mask α}
variable {a b c d e i j k l : α} {u v w : Tile α}

/-- A retained nonempty set has only two possible shapes away from bows. -/
inductive Kind (T : α → α → Bool) (J : Mask α) : Bool → Prop where
  | one (a : α) (eq : J = dot a) : Kind T J false
  | three {a b c : α} (f : Round T J a b c) (all : ∀ i, J i = true → On a b c i) :
      Kind T J true

theorem Good.shape (q : Good D T J) (ne : J ≠ empty α) : ∃ t, Kind T J t := by
  let L := D.axes.filter J
  have mem (i : α) : i ∈ L ↔ J i = true := by simp [L,D.full i]
  by_cases v : ∃ a b c, Round T J a b c
  · obtain ⟨a,b,c,r⟩ := v
    exact ⟨true,.three r (q.only r)⟩
  have cl : Clear T L := fun a b c ha hb hc g =>
    v ⟨a,b,c,g,(mem a).mp ha,(mem b).mp hb,(mem c).mp hc⟩
  have nz : L ≠ [] := by
    intro e
    apply ne
    funext i
    have z := mem i
    simp [e] at z
    exact z
  obtain ⟨a,m,r⟩ := source q.table cl nz
  have ha := (mem a).mp m
  have y : ∀ j, J j = true → j = a := by
    apply whole q.table q.kept (fun i => i = a) ha rfl
    rintro _ j _ hj rfl n
    exact r j ((mem j).mpr hj) (Ne.symm n)
  refine ⟨false,.one a ?_⟩
  funext i
  by_cases e : i = a
  · subst i; simp [dot,ha]
  · have z : J i ≠ true := fun u => e (y i u)
    simp [dot,e,z]

theorem Round.record (f : Round T J a b c) (h : Tournament T)
    (p : ∀ i, J i = true → On a b c i) :
    J = plusMask (dot a) (plusMask (dot b) (dot c)) := by
  funext i
  by_cases x : i = a
  · subst i; simp [dot,plusMask,apart h f.ab,Ne.symm (apart h f.ca),f.left]
  by_cases y : i = b
  · subst i; simp [dot,plusMask,x,apart h f.bc,f.mid]
  by_cases z : i = c
  · subst i; simp [dot,plusMask,x,y,f.right]
  have g : J i ≠ true := fun u => (p i u).elim x (fun l => l.elim y z)
  simp [dot,plusMask,x,y,z,g]

theorem Round.flow_at (f : Round T J a b c) (h : Tournament T) (D : Base α)
    (p : ∀ i, J i = true → On a b c i) : flow D T J a = true := by
  rw [f.record h p,flow_plus,flow_plus,flow_dot,flow_dot,flow_dot,
    h.diag,h.turn f.ab,f.ca]; rfl

theorem Kind.inside {t : Bool} (g : Kind T J t) (h : Tournament T) (D : Base α)
    (hi : J i = true) : flow D T J i = t := by
  cases g with
  | one a p =>
    subst J
    have e : i = a := of_decide_eq_true hi
    rw [e,flow_dot,h.diag]
  | @three a b c f p =>
    have k : ∀ i, J i = true → On b c a i := by
      intro j y
      rcases p j y with u|u|u
      · exact .inr (.inr u)
      · exact .inl u
      · exact .inr (.inl u)
    have m : ∀ i, J i = true → On c a b i := by
      intro j y
      rcases p j y with u|u|u
      · exact .inr (.inl u)
      · exact .inr (.inr u)
      · exact .inl u
    rcases p i hi with rfl|rfl|rfl
    · exact f.flow_at h D p
    · exact f.turn.flow_at h D k
    · exact f.turn.turn.flow_at h D m

end Ternary.Spoonbill
